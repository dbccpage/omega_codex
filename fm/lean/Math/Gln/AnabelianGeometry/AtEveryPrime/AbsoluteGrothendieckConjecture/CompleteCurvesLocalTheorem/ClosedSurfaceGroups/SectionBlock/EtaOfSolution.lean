import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.EtaOfSolution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.OpenSubgroupHomomorphism

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eta_solution_eq_neg_eta_ab_comp_atEveryPrime (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPointAtEveryPrime p) (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC)
    (hx : ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) :
    z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) := by
  classical
  have hG := gHom_ab_comp_cocycle_atEveryPrime hR X M z L x0 F hL A res cc hres hV hcoc hfac
  obtain ⟨-, hβc, hβl, -⟩ := hCL1 X M z
  obtain ⟨-, hlin2, hneg, -⟩ := AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβl
  obtain ⟨cβ, hcβ, hcβ'⟩ := hβc
  have hinj : ∀ a a' : M.B, z.β a = z.β a' → a = a' := by
    intro a a' h
    have h1 : z.β (a - a') = 0 := by rw [sub_eq_add_neg, hlin2, hneg, h, add_neg_cancel]
    have h2 := hcβ' (a - a')
    rw [h1, norm_zero] at h2
    have h3 : ‖a - a'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨-, -, -, hπc, -⟩ := hH κ hG
  obtain ⟨hGπ, hπ⟩ := hπc M.h (-LinearMap.id)
  obtain ⟨-, hgerm, -⟩ := hH _ hGπ
  have hEv : z.G.HoldsOnOpenGaussSubgroup (fun δ => z.P x δ = (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (κ σ)) δ) := by
    refine ⟨{x0}, fun s hs => ?_, fun δ hδ => ?_⟩
    · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
    · have hδx : δ.1 x0 = x0 := hδ x0 (Finset.mem_singleton_self _)
      have h := hx ⟨δ.1, hlift δ hδx⟩
      rw [hres1 δ hδx] at h
      simp only [OneMemClass.coe_one, chi, map_one, Units.val_one, one_mul] at h
      have hex : ∃ a, z.β a = δ.1 x - x := ⟨-κ δ, by rw [hneg, ← h]⟩
      have hs := Classical.epsilon_spec hex
      apply hinj
      change z.β (z.G.PP z.β x δ) = _
      rw [show z.G.PP z.β x δ = Classical.epsilon fun a => z.β a = δ.1 x - x from rfl, hs]
      simp only [LinearMap.neg_apply, LinearMap.id_apply]
      rw [hneg, ← h]
  obtain ⟨-, hhy⟩ := hgerm (z.P x) hEv
  unfold PtAtEveryPrime.eta
  rw [hhy]
  funext i k
  rw [hπ i k]
  simp [Pi.single_apply]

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

theorem sectionBlock_beta_mem_FF₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β a ∈ z.G.FF :=
  Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (theta_apply_mem_gaussField_FF z.G j) (solution_io_mem_FF z.G _)

theorem beta_cocycle_eq_coboundary_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (κ : z.G.De → M.B) (u : Fin M.h → z.G.CC)
    (σ : z.G.De)
    (hE : ∀ i, z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = σ.1 (u i) - u i)
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy κ i k) = 0) :
    z.β (κ σ) = σ.1 (∑ j, z.G.θ j * z.G.frm (z.c j) u) - ∑ j, z.G.θ j * z.G.frm (z.c j) u := by
  have hfix : ∀ a ∈ z.G.FF, σ.1 a = a := σ.2.2
  simp only [map_sum, map_mul, GF.frm, hfix _ (theta_apply_mem_gaussField_FF z.G _), hfix _ (solution_io_mem_FF z.G _)]
  have e1 : ∀ i, σ.1 (u i) = z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i :=
    fun i => by rw [hE i]; ring
  simp only [e1]
  have key : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) *
      ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = 0 := by
    have : ∀ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) =
        ∑ k, z.G.θ k * z.G.zp (z.G.κ k σ) * (z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.hy κ i k) := by
      intro j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have := h0 k
    simp only [GF.frm] at this
    rw [this, mul_zero]
  have hβ : z.β (κ σ) = ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) := by
    unfold PtAtEveryPrime.β form
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  rw [hβ]
  have hR : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * (z.G.zp (κ σ i) -
        ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * u i =
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hR, key, sub_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end
