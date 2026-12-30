import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.OpenSubgroupHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.WeightOneCocycles

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def abModPowKernel₂AtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  mul_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨M.V.mul_mem hv hw, fun i => ?_⟩
    rw [hadd v hv w hw]; exact dvd_add (hv' i) (hw' i)
  one_mem' := by
    refine ⟨M.V.one_mem, fun i => ?_⟩
    have h := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h
    have : M.ab 1 i = 0 := by linear_combination -h
    rw [this]; exact dvd_zero _
  inv_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨M.V.inv_mem hv, fun i => ?_⟩
    have h1 := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h1
    have h := congrFun (hadd v hv v⁻¹ (M.V.inv_mem hv)) i
    rw [mul_inv_cancel, Pi.add_apply] at h
    have : M.ab v⁻¹ i = -M.ab v i := by linear_combination -h - h1
    rw [this]; exact dvd_neg.mpr (hv' i)

theorem isOpen_abModPowKernel₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (hVo : IsOpen (M.V : Set X.F)) (hc : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F)) (k : ℕ) :
    IsOpen ((abModPowKernel₂AtEveryPrime M hadd k : Subgroup X.F) : Set X.F) := by
  have : ((abModPowKernel₂AtEveryPrime M hadd k : Subgroup X.F) : Set X.F) =
      ⋂ i, ((M.V : Set X.F) ∩ (fun y => M.ab y i) ⁻¹' {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a}) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hv'⟩ i; exact ⟨hv, hv' i⟩
    · intro h
      exact ⟨(h ⟨0, by omega⟩).1, fun i => (h i).2⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hc i).isOpen_inter_preimage hVo (isOpen_setOf_pow_dvd₃ k)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gHom_ab_comp_cocycle_atEveryPrime (hR : GaussFieldAbelConverse.RestrictionStatement) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) :
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  have hcont : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F) := fun i => (hP.2.2.1 i).1
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  have hcc1 : cc 1 = 1 := by
    have h := hcoc 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h
    exact mul_eq_left.mp h.symm
  refine ⟨{x0}, fun s hs => ?_, fun σ τ hσ hτ => ?_, fun k => ?_⟩
  · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
  · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_singleton_self _)
    have hτx : τ.1 x0 = x0 := hτ x0 (Finset.mem_singleton_self _)
    have h := hcoc ⟨σ.1, hlift σ hσx⟩ ⟨τ.1, hlift τ hτx⟩ 1 (by rw [hres1 σ hσx]; simp)
    have e : (σ * τ).1 = ((⟨σ.1, hlift σ hσx⟩ : isometricAutFixing A.H) * ⟨τ.1, hlift τ hτx⟩).1 := rfl
    show M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1)
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV ⟨σ.1, hlift σ hσx⟩) _ (hV ⟨τ.1, hlift τ hτx⟩)
  · obtain ⟨T', hT'alg, hT'⟩ := hfac (abModPowKernel₂AtEveryPrime M hadd k) (isOpen_abModPowKernel₂_atEveryPrime M hadd hVo hcont k)
    refine ⟨insert x0 T', fun s hs => ?_, fun σ hσ => ?_⟩
    · rcases Finset.mem_insert.mp hs with hs | hs
      · subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
      · obtain ⟨q, hq0, hq, hqs⟩ := hT'alg s hs
        exact isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, hq0, fun n => A.H_le (hq n), hqs⟩
    · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_insert_self _ _)
      have h := hT' ⟨σ.1, hlift σ hσx⟩ 1 fun s hs => by
        rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
      simp only [OneMemClass.coe_one, hcc1] at h
      have hm : cc σ.1 ∈ abModPowKernel₂AtEveryPrime M hadd k := by
        have h2 := QuotientGroup.eq.mp h
        rw [mul_one] at h2
        exact (Subgroup.inv_mem_iff _).mp h2
      exact hm.2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end
