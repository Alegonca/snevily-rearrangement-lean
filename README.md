# Snevily's rearrangement conjecture in Lean 4

A machine-checked proof, in Lean 4 with Mathlib, of Snevily's rearrangement conjecture:

> Let `1 ≤ k < n`. For every sequence `a₁, …, a_k` of elements of `ℤ/n` (repetitions allowed) there is a
> permutation `π` of `{1, …, k}` such that `1 + a_π(1), 2 + a_π(2), …, k + a_π(k)` are pairwise distinct in `ℤ/n`.

The Lean statement, in `Snevily/Main.lean`:

```lean
theorem snevily_rearrangement (n k : ℕ) (hk : k < n) (a : Fin k → ZMod n) :
    ∃ π : Equiv.Perm (Fin k),
      Function.Injective (fun i : Fin k => (((i : ℕ) + 1 : ℕ) : ZMod n) + a (π i))
```

## Credit and status

- **The mathematics is not ours.** The conjecture is due to H. Snevily (1999), in the form given by
  A. Kézdy and H. Snevily (2002). It was proved in December 2026 by **Yaoxiang Di and Xing Peng**,
  [arXiv:2612.26628](https://arxiv.org/abs/2612.26628), whose argument this formalization follows, and
  independently by J. Hou, C. Hu and H. Wang, [arXiv:2612.18393](https://arxiv.org/abs/2612.18393).
  The one outside ingredient is a lemma of A. Carter, E. Montoya and M. Staic,
  [arXiv:2506.23238](https://arxiv.org/abs/2506.23238) (Lemma 4.7), which is proved here from scratch.
- **The Lean proof was written by an AI agent** (Anthropic's Claude Fable 5.2) on 24 December 2026.
  **No human mathematician has reviewed it.** What is checked is exactly what Lean checks: the statement above
  follows from Mathlib's definitions. Whether that statement matches the conjecture is for the reader to judge;
  it is short.
- **Earlier Lean work.** We found no earlier complete Lean version of this theorem as of 24 December 2026
  (GitHub content search only). The project [rainwangphy/aftd](https://github.com/rainwangphy/aftd) contains a
  Lean proof of Lemma 2 of the Di–Peng paper; this repository does not use that code. A different statement,
  Snevily's conjecture on Latin transversals (Arsovski's theorem), has a Lean proof at
  [jpbald93/snevily-conjecture-lean](https://github.com/jpbald93/snevily-conjecture-lean).

## Contents

| File | Lines | Content |
|---|---|---|
| `Snevily/PrivateRidge.lean` | 221 | The Carter–Montoya–Staic private ridge lemma |
| `Snevily/Reflection.lean` | 203 | Realizations, the reflection lemma (paper Lemma 1), the insertion lemma (paper Lemma 2) |
| `Snevily/Main.lean` | 264 | The main argument and `snevily_rearrangement` |

Where the formal proof departs from the paper's presentation:

- The reflection lemma is proved by induction on the set of labels, moving one label at a time, instead of
  reversing a path in the reflection digraph.
- The insertion lemma is obtained from the reflection lemma by exchanging the roles of positions and outputs.
- The private ridge lemma is proved by taking, at the top weight level, the member that is smallest in binary
  (colexicographic) order and walking upward along a threshold.

## Verification

- Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lean-toolchain` and `lake-manifest.json`).
- No `sorry`. `#print axioms snevily_rearrangement` reports only `propext`, `Classical.choice`, `Quot.sound`.

To check it yourself:

```sh
lake exe cache get
lake build
```

## License

Apache 2.0, see `LICENSE`.
