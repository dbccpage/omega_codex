import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.ContinuousHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.OpenSubgroup

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gHom_ab_comp_of_factorsThroughFiniteQuotient₂_atEveryPrime (hR : GaussFieldAbelConverse.RestrictionStatement) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) :
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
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
  · obtain ⟨T', hT'alg, hT'⟩ := hfac (abKernelModPowAtEveryPrime M hadd k) (isOpen_abKernelModPow_atEveryPrime M hadd hVo hcont k)
    refine ⟨insert x0 T', fun s hs => ?_, fun σ hσ => ?_⟩
    · rcases Finset.mem_insert.mp hs with hs | hs
      · subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
      · obtain ⟨q, hq0, hq, hqs⟩ := hT'alg s hs
        exact isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, hq0, fun n => A.H_le (hq n), hqs⟩
    · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_insert_self _ _)
      have h := hT' ⟨σ.1, hlift σ hσx⟩ 1 fun s hs => by
        rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
      simp only [OneMemClass.coe_one, hcc1] at h
      have hm : cc σ.1 ∈ abKernelModPowAtEveryPrime M hadd k := by
        have h2 := QuotientGroup.eq.mp h
        rw [mul_one] at h2
        exact (Subgroup.inv_mem_iff _).mp h2
      exact hm.2

end

end AbsoluteGrothendieck.W71.Pn
