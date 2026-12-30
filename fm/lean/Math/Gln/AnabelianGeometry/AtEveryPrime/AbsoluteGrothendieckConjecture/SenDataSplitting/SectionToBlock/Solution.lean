import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.Solution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.WeightOneCocycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.TwistedCocycleSmall
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.SolutionAverage

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistedCoboundarySolutionExists_of_etaExistsUnique₂_atEveryPrime (hHy : EtaExistsUnique p) : twistedCoboundarySolutionExists₄AtEveryPrime p := by
  intro X M z L x0 F hL A res cc hio hres hU hV hcoc hfac h0
  obtain ⟨x, hx⟩ := exists_coboundary_eq_neg_beta_ab₂_atEveryPrime hHy X M z L x0 F hL A res cc hres hV hcoc hfac h0
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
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
      funext fun i => (hP.2.2.1 i).2 _ (hV σ) _ hu, point_beta_add₆_atEveryPrime]
    congr 1
    unfold PtAtEveryPrime.β
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hU.2.2.2 u (res σ).2 _ (hV τ) j, map_mul, map_mul, hσθ, hσio]
    ring
  obtain ⟨y, hy⟩ := weight_one_cocycle_is_coboundary_atEveryPrime (AbsoluteGrothendieck.W71.Ch.two_le_prime_of_ctx_atEveryPrime X) z.G hL A res hres
    (fun σ => z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x + z.β (M.ab (cc σ.1)))
    (fun σ τ => by
      rw [hχ, hβ, map_add, map_sub, map_mul, hσχ, show (σ * τ).1 x = σ.1 (τ.1 x) from rfl]
      ring)
    (fun σ hσ => by
      have h := hx ⟨σ.1, σ.2.1, (hone σ).1 hσ⟩
      rw [hσ, OneMemClass.coe_one, io_chi_one, one_mul]
      linear_combination h)
    (twisted_cocycle_norm_lt_near_one_atEveryPrime X M z L x0 F hL A res cc hres hcoc hfac x)
  refine ⟨x - y, fun σ => ?_⟩
  rw [map_sub]
  linear_combination hy σ

theorem section_gives_block_of_eigensectionInKernelExists_atEveryPrime (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPointAtEveryPrime p) (hCl : eigensectionInKernelExists₂AtEveryPrime p) : GenusZeroSectionGivesBlockAtEveryPrime p :=
  section_gives_block_of_solution_and_eigensection_atEveryPrime GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ hHy hCL1 (twistedCoboundarySolutionExists_of_etaExistsUnique₂_atEveryPrime hHy) hCl

end

end AbsoluteGrothendieck.W71.Pn
