import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
variable {k : Type} [Field k] [CharZero k] {O : ValuationSubring (Kb k)}

theorem exists_pow_fixes_of_finiteDimensional (L : IntermediateField k (Kb k)) [FiniteDimensional k L] (σ : AbsGaloisGroup₂ k) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ L, (σ ^ n) a = a := by
  have h : L.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h σ
  exact ⟨n, hn, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hm⟩

theorem exists_galois_pow_apply_eq_self (σ : AbsGaloisGroup₂ k) (a : Kb k) : ∃ n : ℕ, 0 < n ∧ (σ ^ n) a = a := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := k) a)
  obtain ⟨n, hn, h⟩ := exists_pow_fixes_of_finiteDimensional (IntermediateField.adjoin k {a}) σ
  exact ⟨n, hn, h a (IntermediateField.mem_adjoin_simple_self k a)⟩

theorem valuation_apply_le_iff_of_mem_decomposition {σ : AbsGaloisGroup₂ k} (hσ : σ ∈ Dec O) (a b : Kb k) :
    O.valuation (σ a) ≤ O.valuation (σ b) ↔ O.valuation a ≤ O.valuation b := by
  by_cases hb : b = 0
  · simp [hb]
  have h1 : 0 < O.valuation b := (Valuation.pos_iff _).2 hb
  have h2 : 0 < O.valuation (σ b) := (Valuation.pos_iff _).2 (by simpa using hb)
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff,
    O.valuation_le_one_iff]
  exact (hσ _).symm

theorem not_valuation_apply_lt_of_mem_decomposition {σ : AbsGaloisGroup₂ k} (hσ : σ ∈ Dec O) (a : Kb k) : ¬ O.valuation (σ a) < O.valuation a := by
  intro h
  have key : ∀ n : ℕ, O.valuation ((σ ^ (n + 1)) a) < O.valuation a := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      refine lt_trans ?_ h
      rw [pow_succ' σ (n + 1), AlgEquiv.mul_apply, ← not_le, valuation_apply_le_iff_of_mem_decomposition hσ, not_le]
      exact ih
  obtain ⟨n, hn, e⟩ := exists_galois_pow_apply_eq_self σ a
  have := key (n - 1)
  rw [Nat.sub_add_cancel hn, e] at this
  exact lt_irrefl _ this

theorem valuation_apply_eq_of_mem_decomposition {σ : AbsGaloisGroup₂ k} (hσ : σ ∈ Dec O) (a : Kb k) : O.valuation (σ a) = O.valuation a := by
  refine le_antisymm ?_ (not_lt.1 (not_valuation_apply_lt_of_mem_decomposition hσ a))
  have h := not_lt.1 (not_valuation_apply_lt_of_mem_decomposition ((Dec O).inv_mem hσ) (σ a))
  have e : σ⁻¹ (σ a) = a := σ.symm_apply_apply a
  rwa [e] at h

theorem valuationSubring_valuation_intCast_le_one (m : ℤ) : O.valuation (m : Kb k) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem valuation_intCast_eq_one_of_isCoprime {x y : ℤ} (h : IsCoprime x y) (hx : O.valuation (x : Kb k) < 1) : O.valuation (y : Kb k) = 1 := by
  refine le_antisymm (valuationSubring_valuation_intCast_le_one y) (not_lt.1 fun hy => ?_)
  obtain ⟨a, b, e⟩ := h
  have e1 : (a : Kb k) * x + b * y = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Kb k) e
  have h1 : ∀ c z : ℤ, O.valuation (z : Kb k) < 1 → O.valuation ((c : Kb k) * z) < 1 := fun c z hz => by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (valuationSubring_valuation_intCast_le_one c) zero_le hz
  have := Valuation.map_add_lt _ (h1 a x hx) (h1 b y hy)
  rw [e1, map_one] at this
  exact lt_irrefl _ this

theorem cop_nat {q m : ℕ} (h : q.Coprime m) (hq : (q : Kb k) ∈ O.nonunits) : O.valuation (m : Kb k) = 1 := by
  have := valuation_intCast_eq_one_of_isCoprime (O := O) (Nat.isCoprime_iff_coprime.2 h) (by simpa using O.mem_nonunits_iff.1 hq)
  simpa using this

theorem sum_range_ne_zero_of_valuation_sub_lt {m : ℕ} (hm : O.valuation (m : Kb k) = 1) {b : Kb k} (hb : b ≠ 0) (f : ℕ → Kb k)
    (hf : ∀ i, O.valuation (f i - b) < O.valuation b) : ∑ i ∈ Finset.range m, f i ≠ 0 := by
  intro h
  have h1 := Valuation.map_sum_lt O.valuation ((Valuation.ne_zero_iff _).2 hb)
    (s := Finset.range m) (f := fun i => f i - b) (fun i _ => hf i)
  rw [Finset.sum_sub_distrib, h, zero_sub, Valuation.map_neg] at h1
  simp [hm] at h1

end AbsoluteGrothendieck.ThricePuncturedLine
