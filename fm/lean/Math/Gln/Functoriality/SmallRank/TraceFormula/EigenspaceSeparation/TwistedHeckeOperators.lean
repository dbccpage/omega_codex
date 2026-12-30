import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
section
open scoped Classical
open AutomorphicComparison (Rp)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.HeckeInvolutiveTwist
open UnitaryBaseChange.InertHeckeOperators
variable {G : Type} [Group G] (ρ : Rp G) {J : Subgroup G}

theorem hecke_add_of_finite {t : G} (hf : (dc J t).Finite) (y z : ρ.Y) : hk ρ J t (y + z) = hk ρ J t y + hk ρ J t z := by
  simp only [hk, finsum_mem_eq_finite_toFinset_sum _ hf, map_add, Finset.sum_add_distrib]

theorem hecke_smul_of_finite {t : G} (hf : (dc J t).Finite) (c : ℂ) (y : ρ.Y) : hk ρ J t (c • y) = c • hk ρ J t y := by
  simp only [hk, finsum_mem_eq_finite_toFinset_sum _ hf, map_smul, Finset.smul_sum]

theorem twist (θ : G →* G) (hθ : ∀ g, θ (θ g) = g) (hJ : ∀ j ∈ J, θ j ∈ J) (I : Module.End ℂ ρ.Y)
    (hI : ∀ g, I * ρ.π g = ρ.π (θ g) * I) {y : ρ.Y} (hy : y ∈ fx ρ J) :
    I y ∈ fx ρ J ∧ ∀ t, (dc J t).Finite → I (hk ρ J t y) = hk ρ J (θ t) (I y) := by
  have e : ∀ g y, I (ρ.π g y) = ρ.π (θ g) (I y) := fun g y => congrArg (fun F : Module.End ℂ ρ.Y => F y) (hI g)
  have hIy : I y ∈ fx ρ J := (mem_fixedVectors_iff₄ ρ).2 fun j hj => by
    have := e (θ j) y
    rw [hθ, (mem_fixedVectors_iff₄ ρ).1 hy _ (hJ j hj)] at this
    exact this.symm
  refine ⟨hIy, fun t fin => ?_⟩
  have := fin.to_subtype
  rw [map_heckeOperator₄ ρ ρ fin I y, hk_eq ρ (θ t) (fun c : dc J t => θ c.1.out) ?_ ?_ hIy, ← finsum_set_coe_eq_finsum_mem]
  · exact finsum_congr fun c => e _ y
  · intro a b hab
    simp only [QuotientGroup.eq] at hab
    rw [← map_inv, ← map_mul] at hab
    have := hJ _ hab
    rw [hθ] at this
    apply Subtype.ext
    rw [← a.1.out_eq, ← b.1.out_eq]
    exact QuotientGroup.eq.2 this
  · ext c; constructor
    · rintro ⟨⟨c, u, hu, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * t)
      refine ⟨θ u, hJ u hu, ?_⟩
      simp only [hk, map_mul]
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hJ _ (inv_mem k.2)
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨_, θ u, hJ u hu, rfl⟩, ?_⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (θ u * t)
      simp only [hk, map_mul, hθ]
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hJ _ k.2

theorem finiteDimensional_fixed_of_admissible [TopologicalSpace G] (ha : SymplecticTransfer.Admis ρ.π) (ho : IsOpen (J : Set G)) : FiniteDimensional ℂ (fx ρ J) := by
  obtain ⟨W, hW, h⟩ := ha.2 J ho
  exact Submodule.finiteDimensional_of_le (fun y hy => h y fun j hj => (mem_fixedVectors_iff₄ ρ).1 hy j hj)

end UnitaryBaseChange.HeckeInvolutiveTwist
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ContractingHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem SG_mul_SG_mul (X : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) : OddFormMatrix n (SemilocalCompletion v) * (OddFormMatrix n (SemilocalCompletion v) * X) = X := by
  rw [← Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self, Matrix.one_mul]
theorem m1 {g : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)} (h : OddFormMatrix n (SemilocalCompletion v) * gᴴ * OddFormMatrix n (SemilocalCompletion v) * g = 1) :
    g * OddFormMatrix n (SemilocalCompletion v) * gᴴ = OddFormMatrix n (SemilocalCompletion v) := by
  have h' : g * (OddFormMatrix n (SemilocalCompletion v) * gᴴ * OddFormMatrix n (SemilocalCompletion v)) = 1 := mul_eq_one_comm.1 h
  calc g * OddFormMatrix n (SemilocalCompletion v) * gᴴ = g * (OddFormMatrix n (SemilocalCompletion v) * gᴴ * OddFormMatrix n (SemilocalCompletion v)) * OddFormMatrix n (SemilocalCompletion v) := by
        simp only [Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self, Matrix.mul_one]
    _ = OddFormMatrix n (SemilocalCompletion v) := by rw [h', Matrix.one_mul]
theorem m2 {g : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)} (h : g * OddFormMatrix n (SemilocalCompletion v) * gᴴ = OddFormMatrix n (SemilocalCompletion v)) :
    OddFormMatrix n (SemilocalCompletion v) * gᴴ * OddFormMatrix n (SemilocalCompletion v) * g = 1 :=
  mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.oddFormMatrix_mul_self])
theorem star_val (g : LocalInvolutionMatrixUnits n v) : star g * g = 1 ↔
    OddFormMatrix n (SemilocalCompletion v) * g.val.mᴴ * OddFormMatrix n (SemilocalCompletion v) * g.val.m = 1 := by
  rw [Units.ext_iff]; rfl
theorem mem_unitarySubgroup_iff_mem_range (g : LocalInvolutionMatrixUnits n v) : g ∈ UnitarySubgroupOfUnits _ ↔ g ∈ (inG (n := n) (v := v)).range := by
  constructor
  · intro h
    exact ⟨⟨g, m1 ((star_val g).1 h)⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    exact (star_val _).2 (m2 x.2)
theorem sub_one_le {g : LocalInvolutionMatrixUnits n v} (hg : g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v) (a b : OddUnitaryIndex n) :
    ‖g.val.m a b - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b‖ ≤ 1 := by
  have h1 := (UnitaryLift.mem_KA'.1 hg).1 a b
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
theorem integralLevelSubgroup_eq : IntegralLevelSubgroup n v = UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun g hg => hg.1
  · intro g hg
    refine Subgroup.subset_closure ⟨hg, fun a b => ?_⟩
    have h1 := (UnitaryLift.mem_KA'.1 hg).1 a b
    change ‖g.val.m a b - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ 0
    rw [pow_zero]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
theorem UJ_KH_eq_KG : UnitaryLevelPullback (IntegralLevelSubgroup n v) = UnitaryLift.OddUnitaryIntegralPoints n v := by
  ext g; rw [integralLevelSubgroup_eq]; exact Iff.rfl
section ns
variable (hv : ¬ Split v)
include hv
theorem toGeneralLinear_bijective : Function.Bijective (toH (n := n) (chosenPlaceAbove₂ v)) := by
  have : ⇑(toH (n := n) (chosenPlaceAbove₂ v)) = (Units.mapEquiv (reindexAlgEquiv (Fv E (chosenPlaceAbove₂ v).1) (Fv E (chosenPlaceAbove₂ v).1)
      (ixE n)).toMulEquiv) ∘ (UnitaryLift.nonsplitGLEquiv (OddUnitaryIndex n) hv (chosenPlaceAbove₂ v)) := rfl
  rw [this]; exact (Units.mapEquiv _).bijective.comp (UnitaryLift.nonsplitGLEquiv _ hv _).bijective
omit hv in
theorem toGeneralLinear_val_apply (g : LocalInvolutionMatrixUnits n v) (i j) :
    (toH (chosenPlaceAbove₂ v) g).val i j = evO (chosenPlaceAbove₂ v) (g.val.m ((ixE n).symm i) ((ixE n).symm j)) := rfl
omit hv in
theorem toGeneralLinear_inv_apply (g : LocalInvolutionMatrixUnits n v) (i j) :
    ((toH (chosenPlaceAbove₂ v) g)⁻¹).val i j = evO (chosenPlaceAbove₂ v) ((g⁻¹).val.m ((ixE n).symm i) ((ixE n).symm j)) := by
  rw [← map_inv]; rfl
theorem mem_integral_iff_toGeneralLinear_mem (g : LocalInvolutionMatrixUnits n v) : g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ↔ toH (chosenPlaceAbove₂ v) g ∈ SymplecticTransfer.IntegralGLSubgroup _ _ := by
  refine UnitaryLift.mem_KA'.trans ?_
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  simp only [SymplecticTransfer.IsIntegralMatrix₃, toGeneralLinear_val_apply, toGeneralLinear_inv_apply, ← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i j => h1 _ _, fun i j => h2 _ _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b => by simpa using h1 (ixE n a) (ixE n b), fun a b => by
      have := h2 (ixE n a) (ixE n b); simp only [Equiv.symm_apply_apply] at this; exact this⟩
theorem KH_eq_comap_integralGL : IntegralLevelSubgroup n v = (SymplecticTransfer.IntegralGLSubgroup _ _).comap (toH (chosenPlaceAbove₂ v)) := by
  ext g; rw [integralLevelSubgroup_eq]; exact mem_integral_iff_toGeneralLinear_mem hv g
theorem iwahori_eq_comap_toGeneralLinear : IwH n v = (AutomorphicRepresentationsGL.Iw _ _).comap (toH (chosenPlaceAbove₂ v)) := by
  have hq : UnitaryLift.residueCardAbove v = SymplecticTransfer.qv (chosenPlaceAbove₂ v).1 := rfl
  have key : ∀ g : LocalInvolutionMatrixUnits n v, (g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ∧ ∀ a b, ‖(g.val.m - 1) a b‖ ≤
      (UnitaryLift.residueCardAbove v)⁻¹ ^ (if ixE n b < ixE n a then 1 else 0)) ↔ toH (chosenPlaceAbove₂ v) g ∈ AutomorphicRepresentationsGL.Iw _ _ := by
    intro g
    rw [SimpleTraceFormula.Iw.mem_I, SimpleTraceFormula.Iw.IsIwahoriElement₂, ← mem_integral_iff_toGeneralLinear_mem hv]
    refine and_congr_right fun hK => ?_
    constructor
    · intro h i j hij
      have := h ((ixE n).symm i) ((ixE n).symm j)
      rw [if_pos (by simpa using hij), pow_one] at this
      have hne : (ixE n).symm i ≠ (ixE n).symm j := fun e => (ne_of_gt hij) ((ixE n).symm.injective e)
      change ‖g.val.m _ _ - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) _ _‖ ≤ _ at this
      rw [Matrix.one_apply_ne hne, sub_zero, UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), hq] at this
      rw [toGeneralLinear_val_apply]; exact (SymplecticTransfer.norm_lt_one_iff _).2 this
    · intro h a b
      change ‖g.val.m a b - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b‖ ≤ _
      split_ifs with hab
      · have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
        rw [Matrix.one_apply_ne hne, sub_zero, pow_one, UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), hq]
        have := h (ixE n a) (ixE n b) hab
        rw [toGeneralLinear_val_apply] at this; simpa using (SymplecticTransfer.norm_lt_one_iff _).1 this
      · rw [pow_zero]; exact sub_one_le hK a b
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun g hg => (key g).1 hg
  · intro g hg; exact Subgroup.subset_closure ((key g).2 hg)
end ns
end UnitaryBaseChange.ContractingHeckeOperators
end
end
