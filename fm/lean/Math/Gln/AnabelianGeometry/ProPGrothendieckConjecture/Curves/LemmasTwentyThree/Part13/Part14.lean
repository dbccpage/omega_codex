import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
theorem d0_of (ku : A.P.OrdinaryKummerFormExists) (b0 : A.P.B0) (a0 : A.P.A0) (lu : K.SmoothLayersFormModPower) (rc : ClassesWithTwoPoles₂) (bf : CuspidalFrameLemma) (p0 : P0) (ds : A.P.OrdinaryDiscs) (ri : PassageToBoundary) : D0 := by
  rintro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk _ rfl
  obtain ⟨iv, -, gd, pk⟩ := bf p Y T v D x fl na cv xm dx ζ γ r S V z mk
  obtain ⟨W, pt, z0, h⟩ := d0_pt ku bf p0 p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk
  obtain ⟨y, hy, e⟩ : ∃ y ∈ W, y = x ∨ y = x⁻¹ := (W.mem_or_inv_mem x).elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨x0, k⟩ := A.P.both_charts_of_level_good_reduction s0_holds p Y T v D x fl na cv xm dx ⊤ mk.2.2.2.1
  obtain ⟨A, s, hA, dk⟩ := exists_discRing_eq_localRing ((k y e).2 W pt hy) (chartLocalRing_eq_Lr x0 xm hy e) ((ds p Y T v D x fl na cv xm dx ⊤ mk.2.2.2.1).2 W pt)
  obtain ⟨un, τ, m, a, b, c, d, κ, g, u, w, o⟩ := h s dk.2.1 (B.disc_parameter_eq_one_and_ne_algebraMap dk).1
  have K : d0K T v D ⟨W, A⟩ s x t := ⟨fl, na, cv, xm, dx, iv, gd, pk, re.2.1.1, tk, dk, hA⟩
  exact ⟨⟨W, A⟩, s, dk, d0_sz hA, z0, fun N n i σ j => (congrArg _ hA).trans ((image_localRing_eq_localRing p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W pt z0 N n i σ j).trans hA.symm),
    ⟨τ, m, a, b, c, d, κ, g, u, w, by simpa using o⟩, holdsNearBoundary_inertia_subset K, lead_logDeriv_parameter_of_firstCusp_residue K z mk.2.2.2.2.2.1 mk.2.2.2.2.2.2.1 z0 re un rc b0 a0 lu ri⟩
end ProPGrothendieck.CurveTowers.W
