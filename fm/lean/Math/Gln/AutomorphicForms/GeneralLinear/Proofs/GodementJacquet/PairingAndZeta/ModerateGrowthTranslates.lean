import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockZetaTerms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R]
def bL (hb : AllBlockMatrixIdentities) (i l : ℕ) : GL (Fin i) R →* GL (Fin (i + l)) R where
  toFun a := bl a 1
  map_one' := (hb R i l).mul.1
  map_mul' a a' := by
    have := (hb R i l).mul.2 a a' 1 1
    rwa [one_mul] at this
def bR (hb : AllBlockMatrixIdentities) (i l : ℕ) : GL (Fin l) R →* GL (Fin (i + l)) R where
  toFun d := bl 1 d
  map_one' := (hb R i l).mul.1
  map_mul' d d' := by
    have := (hb R i l).mul.2 1 1 d d'
    rwa [one_mul] at this
theorem blockDiag_eq_mul₂ (hb : AllBlockMatrixIdentities) {i l : ℕ} (a : GL (Fin i) R) (d : GL (Fin l) R) : bl a d = bl 1 d * bl a 1 := by
  have := (hb R i l).mul.2 1 a d 1
  rwa [one_mul, mul_one] at this
end

section
variable {K : Type} [NormedField K] {i l : ℕ}
theorem continuous_blockDiag_one_right : Continuous (fun a : GL (Fin i) K => bl a (1 : GL (Fin l) K)) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun a : GL (Fin i) K => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 (1 : GL (Fin l) K).val)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const
      continuous_const) _ _
  · show Continuous fun a : GL (Fin i) K => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.inv 0 0 (1 : GL (Fin l) K).inv)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks Units.continuous_coe_inv continuous_const continuous_const
      continuous_const) _ _
theorem continuous_blockDiag_one_left : Continuous (fun d : GL (Fin l) K => bl (1 : GL (Fin i) K) d) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun d : GL (Fin l) K => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) K).val 0 0 d.val)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
      Units.continuous_val) _ _
  · show Continuous fun d : GL (Fin l) K => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : GL (Fin i) K).inv 0 0 d.inv)
    exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
      Units.continuous_coe_inv) _ _
theorem entryBound_one₃ {n : ℕ} {D : ℝ} (h1 : 1 ≤ D) : HasEntriesBoundedBy D (1 : GL (Fin n) K) := by
  have e1 : ∀ x y : Fin n, ‖(1 : Matrix (Fin n) (Fin n) K) x y‖ ≤ D := by
    intro x y; rw [Matrix.one_apply]; split_ifs
    · simpa using h1
    · simp; linarith
  exact fun a b => ⟨e1 a b, e1 a b⟩
theorem norm_reindex_fromBlocks_le {D : ℝ} (h0 : 0 ≤ D) (A : Matrix (Fin i) (Fin i) K) (B : Matrix (Fin l) (Fin l) K) (hA : ∀ x y, ‖A x y‖ ≤ D)
    (hB : ∀ x y, ‖B x y‖ ≤ D) (p q : Fin (i + l)) : ‖reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B) p q‖ ≤ D := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p | p <;> rcases q with q | q <;> simp [h0, hA, hB]
theorem entryBound_blockDiag₂ {D : ℝ} (h1 : 1 ≤ D) (a : GL (Fin i) K) (d : GL (Fin l) K) (ha : HasEntriesBoundedBy D a) (hd : HasEntriesBoundedBy D d) : HasEntriesBoundedBy D (bl a d) := by
  intro p q
  have h0 : (0 : ℝ) ≤ D := by linarith
  exact ⟨norm_reindex_fromBlocks_le h0 _ _ (fun x y => (ha x y).1) (fun x y => (hd x y).1) p q, norm_reindex_fromBlocks_le h0 _ _ (fun x y => (ha x y).2) (fun x y => (hd x y).2) p q⟩
end

section
variable {k : Type} [Field k] [NumberField k] {n r : ℕ}
theorem hasModerateGrowthOfOrder_zero : HasModerateGrowthOfOrder r (0 : G k n → ℂ) := ⟨continuous_const, 0, fun g => by simp⟩
theorem hasModerateGrowthOfOrder_add {Φ Φ' : G k n → ℂ} (h : HasModerateGrowthOfOrder r Φ) (h' : HasModerateGrowthOfOrder r Φ') : HasModerateGrowthOfOrder r (Φ + Φ') := by
  obtain ⟨h1, C, hC⟩ := h
  obtain ⟨h2, C', hC'⟩ := h'
  refine ⟨h1.add h2, C + C', fun g => ?_⟩
  calc ‖(Φ + Φ') g‖ ≤ ‖Φ g‖ + ‖Φ' g‖ := norm_add_le _ _
    _ ≤ C * hh g ^ r + C' * hh g ^ r := add_le_add (hC g) (hC' g)
    _ = _ := by ring
theorem hasModerateGrowthOfOrder_smul {Φ : G k n → ℂ} (c : ℂ) (h : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r (c • Φ) := by
  obtain ⟨h1, C, hC⟩ := h
  refine ⟨h1.const_smul c, ‖c‖ * C, fun g => ?_⟩
  calc ‖(c • Φ) g‖ = ‖c‖ * ‖Φ g‖ := by simp
    _ ≤ ‖c‖ * (C * hh g ^ r) := mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
    _ = _ := by ring
theorem hasModerateGrowthOfOrder_sum {ι : Type} (t : Finset ι) (c : ι → ℂ) (F : ι → G k n → ℂ) (hF : ∀ q, HasModerateGrowthOfOrder r (F q)) : HasModerateGrowthOfOrder r (∑ q ∈ t, c q • F q) := by
  induction t using Finset.induction_on with
  | empty => simpa using hasModerateGrowthOfOrder_zero
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact hasModerateGrowthOfOrder_add (hasModerateGrowthOfOrder_smul _ (hF a)) ih
theorem hasModerateGrowthOfOrder_rightTranslate (ht : AdelicHeightRules k n) {Φ : G k n → ℂ} (y : G k n) (h : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r (fun g => Φ (g * y)) := by
  obtain ⟨h1, C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h2 := (norm_nonneg _).trans (hC 1)
    have h3 : 0 < hh (1 : G k n) ^ r := pow_pos (by linarith [(ht.one 1).1]) _
    exact nonneg_of_mul_nonneg_left h2 h3
  refine ⟨h1.comp (continuous_mul_const y), C * hh y ^ r, fun g => ?_⟩
  have hg : 0 ≤ hh (g * y) := by linarith [(ht.one (g * y)).1]
  calc ‖Φ (g * y)‖ ≤ C * hh (g * y) ^ r := hC _
    _ ≤ C * (hh g * hh y) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg ((ht.one g).2.2.2 y) _) hC0
    _ = _ := by ring
end

end GeneralLinearForms.GodementJacquet.BlockZetaTerms
