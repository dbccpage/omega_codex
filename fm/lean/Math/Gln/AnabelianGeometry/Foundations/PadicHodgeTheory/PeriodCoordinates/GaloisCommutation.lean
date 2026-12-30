import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.TwistCommutes
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section Z
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem principal_unit_map_of_norm_le (S : Sv P r) (φ : S.K →+* S.K) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (u : S.K) (hu : U1 u) : U1 (φ u) := by
  unfold U1 at *
  have e : φ u - 1 = φ (u - 1) := by rw [map_sub, map_one]
  rw [e]; exact lt_of_le_of_lt (hφ _) hu

theorem commutes_galois_action_on_system (hN1 : N1) (hN2 : N2) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (ζ : S.K ≃+* S.K) (s : Module.End ℚ_[l] S.Z)
    (hZt : AutomorphismActsOnCover S ζ s) (h : Au l) (hh : IsIsometryFixingField k h) (Y : ℕ → Pic Ω F) (hyp354 : ∀ n, Y n ∈ M.SameDiscClasses) (z : S.Z) (hz : X.PicardSequenceMapsTo Y z) :
    s (S.V.g h z) = S.V.g h (s z) := by
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg _)) P.ul.2.2.1
  have hζn : ∀ x, ‖ζ x‖ ≤ ‖x‖ := fun x => (hZt.1 x).1
  have hga := In_push_comp hN1 hN2 S X h hh Y z hz
  refine system_eq_of_sub_mem_filtration hN2 Fact.out S.C.toCe (norm_prime_cover_lt_one S.C) _ _ ρ hρ1 fun n => ?_
  obtain ⟨u, hug, hu, he, hp, hq⟩ := exists_unit_class_push_eq_twist hN1 X h hh (Y n) (hyp354 n)
  obtain ⟨h0, e0⟩ := hz n
  obtain ⟨h1, e1⟩ := hga n
  have hzn : S.at z n = S.C.toCe.cl (u : S.K) := e0.trans he
  have hgn : S.at (S.V.g h z) n = S.C.toCe.cl (CoeffTwist S.C.toLr h (u : S.K)) := e1.trans hq
  have hU1t : U1 (CoeffTwist S.C.toLr h (u : S.K)) := by
    unfold U1 at *
    rw [show CoeffTwist S.C.toLr h (u : S.K) - 1 = CoeffTwist S.C.toLr h ((u : S.K) - 1) by
      rw [coeffTwist_sub S.C.toLr h hh.1, coeffTwist_one S.C.toLr h hh.1], norm_coeffTwist S.C.toLr h hh.1]
    exact hu
  have e2 : S.at (s (S.V.g h z)) n = S.C.toCe.cl (ζ (CoeffTwist S.C.toLr h (u : S.K))) :=
    hZt.2.2.2.2 _ n _ hU1t hgn
  have e3 : S.at (s z) n = S.C.toCe.cl (ζ (u : S.K)) := hZt.2.2.2.2 _ n _ hu hzn
  have hL := (S.V.md.2.2.2.2 h hh) (s z) n (ζ (u : S.K)) (CoeffTwist S.C.toLr h (ζ (u : S.K)))
    (principal_unit_map_of_norm_le S ζ.toRingHom hζn _ hu) e3 (fun j i => by rw [co_coeffTwist S.C.toLr h hh.1]; simp [hρ0])
  rw [map_twist_comm_of_mem_discPointUnitGroup S ζ hZt.2.2.1 hZt.2.2.2.1 h hh u hug] at e2
  have := (S.C.toCe.G ρ).neg_mem hL
  rw [neg_sub] at this
  show S.at (s (S.V.g h z)) n - S.at (S.V.g h (s z)) n ∈ _
  rw [e2]
  exact this
end Z
end PadicSections.G.LocalCurveModels
