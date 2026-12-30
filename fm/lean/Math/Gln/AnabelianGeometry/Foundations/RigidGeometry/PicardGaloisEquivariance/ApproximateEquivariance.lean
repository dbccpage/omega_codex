import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.TwistAdditive
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.AgreementModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Hd
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type}
  [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem cl_coeffTwist_eq_of_cl_eq (hN1 : N1) (hι : C.ι = (IntegerSubring₃ k).subtype) (σ : Au l) (hσ : IsIsometryFixingField k σ) (u v : K) (hu : IsUnit u) (hv : IsUnit v)
    (h : C.toCe.cl u = C.toCe.cl v) : C.toCe.cl (CoeffTwist C.toLr σ u) = C.toCe.cl (CoeffTwist C.toLr σ v) := by
  have hN := hN1 K C.toCe
  have htwm := coeffTwist_mul C.toLr σ hσ.1
  have htw1 := coeffTwist_one C.toLr σ hσ.1
  have htwu : ∀ w : K, IsUnit w → IsUnit (CoeffTwist C.toLr σ w) := fun w hw => by
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    exact isUnit_iff_exists_inv.2 ⟨CoeffTwist C.toLr σ w', by rw [← htwm, hw', htw1]⟩
  have hU : ∀ w : K, U1 w → U1 (CoeffTwist C.toLr σ w) := fun w hw => by
    unfold U1 at *
    have e : CoeffTwist C.toLr σ w - 1 = CoeffTwist C.toLr σ (w - 1) := by
      rw [coeffTwist_sub C.toLr σ hσ.1, htw1]
    rw [e, norm_coeffTwist C.toLr σ hσ.1]
    exact hw
  obtain ⟨a, ha, b', hb, hua, hub, huv⟩ := ((hN.2.1 u v hu hv).2).1 h
  refine ((hN.2.1 _ _ (htwu u hu) (htwu v hv)).2).2 ⟨_, coeffTwist_mem_A C hι σ hσ a ha, _, coeffTwist_mem_B C σ hσ b' hb,
    hU a hua, hU b' hub, ?_⟩
  rw [huv, htwm, htwm]

theorem at_galois_sub_io_push_mem_G_max (hN1 : N1) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (X : ModelInDiscsAtInfinity M τ C) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (z : C.toCe.Z l) (n : ℕ) (x : Pic Ω F) (hx : x ∈ M.SameDiscClasses) (ρ' : ℝ) (hρ' : 0 ≤ ρ')
    (h : C.toCe.at z n - X.io ⟨x, hx⟩ ∈ C.toCe.G ρ') :
    ∃ h' : Pic.push (τ σ) x ∈ M.SameDiscClasses, C.toCe.at (V.g σ z) n - X.io ⟨_, h'⟩ ∈ C.toCe.G (max ρ ρ') := by
  have hN := hN1 K C.toCe
  have hι : C.ι = (IntegerSubring₃ k).subtype := V.md.1
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) P.ul.2.2.1
  have hunit : ∀ w : K, U1 w → IsUnit w := fun w hw => by
    obtain ⟨v, -, hv, -⟩ := hN.1 w hw
    exact isUnit_iff_exists_inv.2 ⟨v, hv⟩
  have hU1 : ∀ w : K, ‖w‖ < 1 → U1 (1 + w) := fun w hw => by
    unfold U1; rwa [add_sub_cancel_left]
  obtain ⟨z0, hz0h, hz0, -, e0⟩ := ((hN.2.2 1 zero_le_one).1 _).1 (z.1 n).2
  obtain ⟨z1, hz1h, hz1, -, e1⟩ := ((hN.2.2 1 zero_le_one).1 _).1 (cover_inclusion_mem_filtration_one X ⟨x, hx⟩)
  obtain ⟨u1, hu1, hUu1, he1, hp, hq⟩ := exists_unit_io_push_eq_cl_coeffTwist hN1 X σ hσ x hx
  have hcc := cl_coeffTwist_eq_of_cl_eq hN1 hι σ hσ u1 (1 + z1) hUu1 (hunit _ (hU1 z1 hz1)) (he1.symm.trans e1)
  have htw : ∀ w, CoeffTwist C.toLr σ (1 + w) = 1 + CoeffTwist C.toLr σ w := fun w => by
    rw [coeffTwist_add C σ hσ, coeffTwist_one C.toLr σ hσ.1]
  have h' : C.toCe.cl (1 + z0) - C.toCe.cl (1 + z1) ∈ C.toCe.G ρ' := by
    rw [← e0, ← e1]; exact h
  have hd : ‖z0 - z1‖ ≤ ρ' := ((hN.2.2 ρ' hρ').2 z0 z1 hz0h hz1h hz0 hz1).1 h'
  have hd' : C.toCe.cl (1 + CoeffTwist C.toLr σ z0) - C.toCe.cl (1 + CoeffTwist C.toLr σ z1) ∈ C.toCe.G ρ' :=
    ((hN.2.2 ρ' hρ').2 _ _ (h_coeffTwist_eq_self C σ hσ z0 hz0h) (h_coeffTwist_eq_self C σ hσ z1 hz1h)
      (by rw [norm_coeffTwist C.toLr σ hσ.1]; exact hz0) (by rw [norm_coeffTwist C.toLr σ hσ.1]; exact hz1)).2
      (by rw [← coeffTwist_sub C.toLr σ hσ.1, norm_coeffTwist C.toLr σ hσ.1]; exact hd)
  have hL := (V.md.2.2.2.2 σ hσ) z n (1 + z0) (CoeffTwist C.toLr σ (1 + z0)) (hU1 z0 hz0) e0
    (fun j i => by rw [co_coeffTwist C.toLr σ hσ.1]; simp [hρ0])
  have hL' : C.toCe.at (V.g σ z) n - C.toCe.cl (1 + CoeffTwist C.toLr σ z0) ∈ C.toCe.G ρ := by
    have := hL; rwa [htw] at this
  refine ⟨hp, ?_⟩
  rw [hq, hcc, htw, ← sub_add_sub_cancel _ (C.toCe.cl (1 + CoeffTwist C.toLr σ z0))]
  exact add_mem (ringClassFiltration_mono C.toCe (le_max_left _ _) hL') (ringClassFiltration_mono C.toCe (le_max_right _ _) hd')
end Hd
end PadicSections.G.LocalCurveModels
