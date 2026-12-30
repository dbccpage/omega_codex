import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.SeriesAtPoint
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ProductOfFunction
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.RootNearRootOfUnity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section F
open IntermediateField
variable {l : ℕ} [Fact l.Prime]

theorem exists_finiteExtension_mem_of_isAlgebraic₂ (k : FinitePadicSubfield l) {w : ℂ_[l]} (hw : IsAlgebraic ℚ_[l] w) : ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧ w ∈ k'.1 := by
  have := k.2
  have : FiniteDimensional ℚ_[l] ℚ_[l]⟮w⟯ := IntermediateField.adjoin.finiteDimensional hw.isIntegral
  exact ⟨⟨k.1 ⊔ ℚ_[l]⟮w⟯, IntermediateField.finiteDimensional_sup _ _⟩, le_sup_left,
    (le_sup_right : ℚ_[l]⟮w⟯ ≤ k.1 ⊔ ℚ_[l]⟮w⟯) (IntermediateField.mem_adjoin_simple_self _ w)⟩

theorem isClosed_field_toSubring (k' : FinitePadicSubfield l) : IsClosed (k'.1.toSubalgebra.toSubring : Set ℂ_[l]) := by
  have := k'.2
  exact Submodule.closed_of_finiteDimensional k'.1.toSubalgebra.toSubmodule

theorem laurent_eval_mem_finiteExtension {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) (k' : FinitePadicSubfield l) {x : K}
    (hx : ∀ j n, L.co x j n ∈ k'.1) {w : ℂ_[l]} (hw : w ∈ k'.1) (hz : ‖w‖ < 1) (j : Fin (r + 1)) : L.ev x j w ∈ k'.1 :=
  (isClosed_field_toSubring k').mem_of_tendsto (hasSum_co_mul_pow_ev L x j hz)
    (Eventually.of_forall fun t => k'.1.sum_mem fun i _ => k'.1.mul_mem (hx j i) (k'.1.pow_mem hw i))

theorem norm_integerSubring_le_one₂ (k : FinitePadicSubfield l) (c : IntegerSubring₃ k) : ‖(c : ℂ_[l])‖ ≤ 1 := by
  have : IsUltrametricDist ℂ_[l] := inferInstance
  obtain ⟨c, hc⟩ := c
  simp only
  induction hc using Subring.closure_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | neg x _ hx => rwa [norm_neg]
  | mul x y _ _ hx hy => rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem norm_add_eq_one_of_norm_sub_lt_one (hl : l ≠ 2) {y₀ y₁ : ℂ_[l]} (h0 : ‖y₀‖ = 1) (hd : ‖y₁ - y₀‖ < 1) : ‖y₁ + y₀‖ = 1 := by
  have : IsUltrametricDist ℂ_[l] := inferInstance
  have h2 : ‖(2 : ℂ_[l]) * y₀‖ = 1 := by rw [norm_mul, RootNearRootOfUnity.norm_two hl, h0, one_mul]
  have e : (2 : ℂ_[l]) * y₀ = (y₁ + y₀) - (y₁ - y₀) := by ring
  have hle : ‖y₁ + y₀‖ ≤ 1 := by
    have : y₁ + y₀ = (2 : ℂ_[l]) * y₀ + (y₁ - y₀) := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2.le hd.le)
  refine le_antisymm hle ?_
  have h3 : ‖(2 : ℂ_[l]) * y₀‖ ≤ max ‖y₁ + y₀‖ ‖y₁ - y₀‖ := by
    rw [e, sub_eq_add_neg, ← norm_neg (y₁ - y₀)]; exact IsUltrametricDist.norm_add_le_max _ _
  rw [h2] at h3
  rcases le_max_iff.1 h3 with h | h
  · exact h
  · exact absurd h (not_le.2 hd)

end F
section U
variable {K : Type} [NormedCommRing K] (C : Ce K)

include C in
theorem principalUnit_mul_principalUnit {u v : K} (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  have : IsUltrametricDist K := C.um.1
  unfold U1 at *
  have e : u * v - 1 = (u - 1) * (v - 1) + ((u - 1) + (v - 1)) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · exact (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu hv.le)
  · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hu hv)

include C in
theorem principalUnit_finset_prod {ι : Type} (s : Finset ι) (u : ι → K) (h : ∀ i ∈ s, U1 (u i)) : U1 (∏ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => simp [U1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact principalUnit_mul_principalUnit C (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem class_mul_of_principalUnit {u v : K} (hu : U1 u) (hv : U1 v) : C.cl (u * v) = C.cl u + C.cl v := by
  have hu' := OneUnitPointFactor.u1unit C u hu
  have hv' := OneUnitPointFactor.u1unit C v hv
  unfold Ce.cl
  rw [dif_pos (hu'.mul hv'), dif_pos hu', dif_pos hv', ← QuotientAddGroup.mk_add]
  congr 1
  show Additive.ofMul _ = Additive.ofMul (hu'.unit * hv'.unit)
  congr 1
  ext; simp

theorem class_prod_of_principalUnit {ι : Type} (s : Finset ι) (u : ι → K) (h : ∀ i ∈ s, U1 (u i)) :
    C.cl (∏ i ∈ s, u i) = ∑ i ∈ s, C.cl (u i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold Ce.cl
    rw [dif_pos isUnit_one]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨by simp [U1], Or.inl (by simpa using C.A.one_mem)⟩)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, class_mul_of_principalUnit C (h a (Finset.mem_insert_self a s))
      (principalUnit_finset_prod C s u fun i hi => h i (Finset.mem_insert_of_mem hi)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end U
end PadicSections.G.LocalCurveModels.Q
