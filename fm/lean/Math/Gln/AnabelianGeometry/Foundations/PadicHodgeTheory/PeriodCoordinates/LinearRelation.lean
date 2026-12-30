import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.GaloisCommutation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section W
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem sum_period_coordinates_sub_eq_zero (hKz : PeriodRangeStatement) (hN1 : N1) (hN2 : N2) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (ζ : S.K ≃+* S.K)
    (s : Module.End ℚ_[l] S.Z) (V : Submodule ℚ_[l] S.Z) (hZt : AutomorphismActsOnCover S ζ s) (hTz : ∀ z, S.at z 0 = 0 → s z - z ∈ V)
    {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (hc : ∀ v ∈ V, ∑ i, P.al (c i) * S.V.lg (p i) v = 0)
    (Y : ℕ → Pic Ω F) (hyp354 : ∀ n, Y n ∈ M.SameDiscClasses) (z : S.Z) (hz : X.PicardSequenceMapsTo Y z) :
    ∑ i, P.al (c i) * S.V.lg (p i) (s z - z) = 0 := by
  obtain ⟨k'', hk''⟩ := picClassFixedByOpenSubgroup_holds l r k Ω κ F b M τ S.D S.K S.C X (Y 0) (hyp354 0)
  have hsub : ∀ v w : S.Z, ∑ i, P.al (c i) * S.V.lg (p i) (v - w) =
      ∑ i, P.al (c i) * S.V.lg (p i) v - ∑ i, P.al (c i) * S.V.lg (p i) w := fun v w => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_sub, mul_sub]
  have hg : ∀ σ, IsIsometryFixingField k σ → ∀ v, ∑ i, P.al (c i) * S.V.lg (p i) (S.V.g σ v) =
      P.ac σ (∑ i, P.al (c i) * S.V.lg (p i) v) := fun σ hσ v => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, (P.ga σ hσ).2.2.1, ((S.V.pe (p i)).1 v).2.2 σ hσ]
  have hit : ∀ (v : S.Z) (n : ℕ), P.Φ^[n] (∑ i, P.al (c i) * S.V.lg (p i) v) =
      ∑ i, P.al (c i) * P.Φ^[n] (S.V.lg (p i) v) := by
    intro v n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, (P.cs (c i)).2.1, Function.iterate_succ_apply']
  refine hKz l f k ρ R P _ ?_ ⟨k'', fun h hh => ?_⟩ ?_
  · refine (P.Φ.range).sum_mem fun i _ => (P.Φ.range).mul_mem ⟨P.al (c i), (P.cs (c i)).2.1⟩
      ((S.V.pe (p i)).1 _).1
  · obtain ⟨hGh, hfix⟩ := hk'' h hh
    have hga := In_push_comp hN1 hN2 S X h hGh Y z hz
    obtain ⟨h1, e1⟩ := hga 0
    obtain ⟨h0, e0⟩ := hz 0
    have hTz0 : S.at (S.V.g h z - z) 0 = 0 := by
      show S.at (S.V.g h z) 0 - S.at z 0 = 0
      rw [e1, e0, sub_eq_zero]
      congr 1
      exact Subtype.ext hfix
    have hV := hTz _ hTz0
    have hcomm := commutes_galois_action_on_system hN1 hN2 S X ζ s hZt h hGh Y hyp354 z hz
    have key : S.V.g h (s z - z) - (s z - z) = s (S.V.g h z - z) - (S.V.g h z - z) := by
      rw [map_sub, map_sub, hcomm]; abel
    have h2 := hc _ (key ▸ hV)
    rw [hsub, hg h hGh] at h2
    exact sub_eq_zero.1 h2
  · simp only [hit]
    have := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ =>
      (((S.V.pe (p i)).2 (s z - z)).2.2).const_mul (P.al (c i))
    simpa using this
end W
end PadicSections.G.LocalCurveModels
