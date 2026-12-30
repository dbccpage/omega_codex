import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.ActionOnSystems
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5Dc
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem substitution_pointClass_eq_sub (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (ζ : S.K ≃+* S.K)
    (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ) (ht : s.σ M.t = M.t) (hz' : IsIsometricSubstitutionExtension₂ S X s σ ζ)
    (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) :
    ∃ (j1 : Fin (r + 1)) (z1 z0 : Ω), ‖b.j z1‖ < 1 ∧ ‖b.j z0‖ < 1 ∧ HPlace.push s (X.Q j z) = X.Q j1 z1 ∧
      HPlace.push s (X.Q j 0) = X.Q j1 z0 ∧
      S.C.toCe.cl (ζ (S.C.pt j (b.j z))) = S.C.toCe.cl (S.C.pt j1 (b.j z1)) - S.C.toCe.cl (S.C.pt j1 (b.j z0)) := by
  obtain ⟨π, U, hU0, h01, hle, hf⟩ := hz'.2.2.2.2.2.1
  have hU : SemilinearSubstitutionData (C := S.C) ζ.toRingHom π U σ.toRingHom := ⟨hU0, h01, hle, hf⟩
  have h00 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact one_pos
  obtain ⟨z1, hz1, hP1, he1⟩ := substDisc_push X s g σ hs hg hσ ht ζ.toRingHom hz'.1 π U hU j z hz
  obtain ⟨z0, hz0, hP0, he0⟩ := substDisc_push X s g σ hs hg hσ ht ζ.toRingHom hz'.1 π U hU j 0 h00
  have hpi := substPlace_pi X s g σ hs hg hσ ht ζ.toRingHom hz'.1 π U hU j
  refine ⟨_, z1, z0, hz1, hz0, hP1, hP0, ?_⟩
  refine class_substitution_pt_eq_sub S.C ζ.toRingHom π U σ.toRingHom hU.2.2.2 hpi (hU.2.2.1 _) (hU.1 _) (hU.2.1 _).1 (hU.2.1 _).2
    hz1 hz0 hz ?_ ?_
  · rw [he1]; exact (hg z).symm
  · rw [he0, map_zero, map_zero]

end U5Dc
end PadicSections.G.LocalCurveModels
