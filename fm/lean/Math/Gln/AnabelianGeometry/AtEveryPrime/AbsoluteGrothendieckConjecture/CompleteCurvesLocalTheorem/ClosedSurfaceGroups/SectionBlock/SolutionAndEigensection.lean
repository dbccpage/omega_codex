import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.SolutionAndEigensection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.BasisMultiplicityAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.SectionBlock.FiniteQuotientAverage

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def twistedCoboundarySolutionExists₃AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∃ x : z.G.CC, ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))

def kernelEigensectionExists₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    (∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V) →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1)) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 →
    (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∀ x : z.G.CC, (∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) → z.Cl x

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary_atEveryPrime solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_of_solution_of_eigensection_atEveryPrime (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPointAtEveryPrime p) (hX : twistedCoboundarySolutionExists₃AtEveryPrime p)
    (hCl : kernelEigensectionExists₂AtEveryPrime p) : SectionGivesBlock₂AtEveryPrime p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac
  refine ⟨gHom_ab_comp_cocycle_atEveryPrime hR X M z L x0 F hL A res cc hres hV hcoc hfac, fun hne hzero => ?_⟩
  obtain ⟨x, hx⟩ := hX X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hzero
  exact ⟨x, hCl X M z L x0 F hL A res cc hio hres hU hV hcoc hfac hne hzero x hx,
    eta_solution_eq_neg_eta_ab_comp_atEveryPrime hR hHy hCL1 X M z L x0 F hL A res cc hres hV hcoc hfac x hx, hx⟩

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

theorem twistedCoboundarySolutionExists_of_eta₂_atEveryPrime (hHy : EtaExistsUnique p) : twistedCoboundarySolutionExists₃AtEveryPrime p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac h0
  obtain ⟨x, hx⟩ := exists_coboundary_eq_neg_beta_ab_atEveryPrime hHy X M z L x0 F hL A res cc hres hV hcoc hfac h0
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := exists_pair_foxDerivationMatrix₂_atEveryPrime M
  obtain ⟨-, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hone := (hall res hres).2.1
  have hσio : ∀ (σ : isometricAutFixing A.H) (a : ℂ_[p]),
      σ.1 (z.G.io a) = z.G.io (((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := fun σ a => hio ▸ hres σ a
  have hσθ : ∀ (σ : isometricAutFixing A.H) (j : Fin (M.d + 1)), σ.1 (z.G.θ j) = z.G.θ j := by
    intro σ j
    refine σ.2.2 _ ?_
    rw [A.H_eq]
    refine Subfield.subset_closure (Or.inl ?_)
    rw [A.H0_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))
  have hσχ : ∀ (σ : isometricAutFixing A.H) (u : padicAbsGaloisGroup p), σ.1 (z.G.io (chi p u)) = z.G.io (chi p u) := by
    intro σ u
    rw [hσio]
    exact congrArg z.G.io (padicAbsGalois_smul_algebraMap _ _)
  have hχ : ∀ σ τ : isometricAutFixing A.H, z.G.io (chi p ((res (σ * τ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * z.G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    intro σ τ
    simp only [chi, map_mul, Subgroup.coe_mul, Units.val_mul]
  have hβ : ∀ σ τ : isometricAutFixing A.H, z.β (M.ab (cc (σ * τ).1)) = z.β (M.ab (cc σ.1)) +
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 (z.β (M.ab (cc τ.1))) := by
    intro σ τ
    let u : X.H0 := ⟨res σ, hU.2.1 (res σ).2⟩
    have hu : X.ρ u (cc τ.1) ∈ M.V := (hU.2.2.1 u (res σ).2 _).2 (hV τ)
    rw [hcoc σ τ u rfl, show M.ab (cc σ.1 * X.ρ u (cc τ.1)) = M.ab (cc σ.1) + M.ab (X.ρ u (cc τ.1)) from
      funext fun i => (hP.2.2.1 i).2 _ (hV σ) _ hu, sectionBlock_beta_add₂_atEveryPrime]
    congr 1
    unfold PtAtEveryPrime.β
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU.2.2.2 u (res σ).2 _ (hV τ) j, map_mul, map_mul, hσθ, hσio]
    ring
  obtain ⟨y, hy⟩ := weight_one_cocycle_is_coboundary_atEveryPrime (AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W71.Ch.two_le_prime_of_context_atEveryPrime X) z.G hL A res hres
    (fun σ => z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1)))
    (fun σ τ => by
      rw [hχ, hβ, map_add, map_sub, map_mul, hσχ, show (σ * τ).1 x = σ.1 (τ.1 x) from rfl]
      ring)
    (fun σ hσ => by
      have h := hx ⟨σ.1, σ.2.1, (hone σ).1 hσ⟩
      rw [hσ, OneMemClass.coe_one, io_chi_one, one_mul]
      linear_combination h)
    (norm_twisted_coboundary_add_beta_lt_atEveryPrime X M z L x0 F hL A res cc hres hcoc hfac x)
  refine ⟨x - y, fun σ => ?_⟩
  rw [map_sub]
  linear_combination hy σ

theorem point_of_kernelEigensectionExists_atEveryPrime (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPointAtEveryPrime p) (hCl : kernelEigensectionExists₂AtEveryPrime p) : SectionGivesBlock₂AtEveryPrime p :=
  point_of_solution_of_eigensection_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ hHy hCL1 (twistedCoboundarySolutionExists_of_eta₂_atEveryPrime hHy) hCl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.SectionBlock

end
