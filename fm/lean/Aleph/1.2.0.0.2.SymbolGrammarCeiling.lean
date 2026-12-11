/-!
# Aleph.«1.2.0.0.2.SymbolGrammarCeiling»

AuthorityEffect: None.

Absorbed from `fm/lean/AnomalonCosmos/Expressivity.lean`.
Absorbed from `fm/lean/AnomalonCosmos/Family.lean`.
Absorbed from `fm/lean/AnomalonCosmos/GrammarCeiling.lean`.
Declarations keep their source statements and source names.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.

`GrammarCeiling.lean` states the same ceiling. This module uses the length-times-cap proof from `Family.lean` and the norm from `Expressivity.lean`. `Lib.lean` only imports those two and adds no declaration.
-/

namespace FiniteCosmology.SymbolCarrier

/-- `expressivityNorm h := Σ |h e|` — the rational ℓ¹ mass of the C¹
    defect cochain `h_n`. -/
def expressivityNorm (h : List Int) : Nat :=
  h.foldr (fun x acc => x.natAbs + acc) 0

/-- The empty problem has zero norm. -/
theorem expressivityNorm_nil : expressivityNorm [] = 0 := rfl

/-- The norm of a cons is the head plus the tail. -/
theorem expressivityNorm_cons (x : Int) (xs : List Int) :
    expressivityNorm (x :: xs) = x.natAbs + expressivityNorm xs := rfl

/-- The norm is non-negative (it lives in `Nat`). -/
theorem expressivityNorm_nonneg (h : List Int) : 0 ≤ expressivityNorm h := by
  exact Nat.zero_le _


/-- The grammar ceiling `S(n)` — the worst-case norm at level `n`. -/
def grammarCeiling (n : Nat) : Nat :=
  if n < 2 then 0 else n * (n - 1)

theorem grammarCeiling_zero : grammarCeiling 0 = 0 := rfl
theorem grammarCeiling_one  : grammarCeiling 1 = 0 := rfl
theorem grammarCeiling_two  : grammarCeiling 2 = 2 := rfl
theorem grammarCeiling_three : grammarCeiling 3 = 6 := rfl
theorem grammarCeiling_four  : grammarCeiling 4 = 12 := rfl
theorem grammarCeiling_eight : grammarCeiling 8 = 56 := rfl

/-- Length-times-cap bound: the norm of a list is at most `length * cap` when
    every entry is capped by `cap`. The induction step inflates the head's
    `natAbs ≤ cap` bound by `length` to absorb the tail. -/
theorem expressivityNorm_le_length_mul_cap
    (cap : Nat) :
    ∀ (h : List Int), (∀ x ∈ h, x.natAbs ≤ cap) →
      expressivityNorm h ≤ h.length * cap
  | [], _ => by
      simp [expressivityNorm]
  | x :: xs, hcap => by
      have hx : x.natAbs ≤ cap := hcap x (by simp)
      have htail : ∀ y ∈ xs, y.natAbs ≤ cap := fun y hy =>
        hcap y (by simp [hy])
      have ih := expressivityNorm_le_length_mul_cap cap xs htail
      have step :
          expressivityNorm (x :: xs) = x.natAbs + expressivityNorm xs := rfl
      have h_len : (x :: xs).length = xs.length + 1 := rfl
      have h_sum :
          cap + xs.length * cap = (xs.length + 1) * cap := by
        rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
      calc
        expressivityNorm (x :: xs)
            = x.natAbs + expressivityNorm xs := step
        _ ≤ cap + xs.length * cap := Nat.add_le_add hx ih
        _ = (xs.length + 1) * cap := h_sum
        _ = (x :: xs).length * cap := by rw [h_len]

/--
**Q1-B — the grammar-ceiling bound.**

Under the declared expressivity norm `‖·‖_n` and the level-`n` constraints
(at most `n` overlaps, each with `|discrepancy| ≤ n - 1`), the norm of the
defect cochain is bounded by the grammar ceiling `S(n) = n * (n - 1)`.

This is the packet's primary residual `Q¹-B`, proved here over the explicit
finite carrier `List Int`. The bound is stated on a chosen canonical
representative: the proof depends only on the list-level integer cap
(`|x| ≤ n - 1`) and the length bound (`≤ n`). It does NOT assert that the norm
descends to `Q¹_n`; the `ℓ¹` mass is invariant only under the kernel of `d⁰`
(the constant-potential action of S2), not under a general `δ ∈ im d⁰`. -/
theorem expressivity_norm_le_grammar_ceiling
    (n : Nat) (h : List Int)
    (hlen : h.length ≤ n)
    (hcap : ∀ x ∈ h, x.natAbs ≤ n - 1) :
    expressivityNorm h ≤ grammarCeiling n := by
  by_cases hn : n < 2
  · -- n ∈ {0, 1}: cap is 0 (n - 1 = 0 in Nat for n ≤ 1) so every entry vanishes
    -- and the ceiling is 0.
    have hcap_zero : ∀ x ∈ h, x.natAbs ≤ 0 := by
      intro x hx
      have := hcap x hx
      have hle : n - 1 ≤ 0 := by omega
      exact Nat.le_trans this hle
    have bound := expressivityNorm_le_length_mul_cap 0 h hcap_zero
    have h_mul_zero : h.length * 0 = 0 := Nat.mul_zero _
    have norm_zero : expressivityNorm h ≤ 0 := by
      rw [h_mul_zero] at bound
      exact bound
    have ceil_zero : grammarCeiling n = 0 := by
      unfold grammarCeiling
      simp [hn]
    omega
  · -- n ≥ 2: length * (n - 1) ≤ n * (n - 1) and norm ≤ length * (n - 1).
    have step := expressivityNorm_le_length_mul_cap (n - 1) h hcap
    have len_bound : h.length * (n - 1) ≤ n * (n - 1) :=
      Nat.mul_le_mul_right _ hlen
    have ceil_def : grammarCeiling n = n * (n - 1) := by
      unfold grammarCeiling
      simp [hn]
    have hcomp : expressivityNorm h ≤ n * (n - 1) := Nat.le_trans step len_bound
    rw [ceil_def]
    exact hcomp

end FiniteCosmology.SymbolCarrier

#print axioms FiniteCosmology.SymbolCarrier.expressivityNorm_nil
#print axioms FiniteCosmology.SymbolCarrier.expressivity_norm_le_grammar_ceiling
