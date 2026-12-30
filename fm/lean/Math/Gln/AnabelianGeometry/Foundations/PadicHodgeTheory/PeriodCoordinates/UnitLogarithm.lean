import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.PolarCombination
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ResidueFormula.LogarithmBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section T
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem map_ringInverse_eq_of_fixed {K : Type} [NormedCommRing K] (φ : K →+* K) (a : K) (ha : φ a = a) :
    φ (Ring.inverse a) = Ring.inverse a := by
  by_cases hu : IsUnit a
  · obtain ⟨v, rfl⟩ := hu
    rw [Ring.inverse_unit]
    have e1 : φ (↑v⁻¹ : K) * ↑v = 1 := by
      conv_lhs => rw [← ha]
      rw [← map_mul, Units.inv_mul, map_one]
    calc φ (↑v⁻¹ : K) = φ (↑v⁻¹ : K) * (↑v * ↑v⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ↑v⁻¹ := by rw [← mul_assoc, e1, one_mul]
  · rw [Ring.inverse_non_unit a hu, map_zero]

theorem log_map_eq_map_log (hN3 : N3) (S : Sv P r) (hQl : S.C.toCe.IsScaledPrimeInvertible l) (φ : S.K →+* S.K) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (u : S.K) (hu : U1 u) (hu' : U1 (φ u)) : lo l (φ u) = φ (lo l u) := by
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x => by simpa using hφ x
  have h1 := ((hN3 l S.K S.C.toCe hQl).1 u hu).2.1
  have h2 := ((hN3 l S.K S.C.toCe hQl).1 (φ u) hu').2.1
  have h3 := h1.map φ hc
  have e : (⇑φ ∘ fun n : ℕ => -(Ring.inverse ((n + 1 : ℕ) : S.K) * (1 - u) ^ (n + 1))) =
      fun n : ℕ => -(Ring.inverse ((n + 1 : ℕ) : S.K) * (1 - φ u) ^ (n + 1)) := by
    funext n
    simp only [Function.comp, map_neg, map_mul, map_pow, map_sub, map_one]
    rw [map_ringInverse_eq_of_fixed φ _ (map_natCast φ _)]
  rw [e] at h3
  exact h2.unique h3

theorem polarCombination_log_eq_zero (hN1 : N1) (hN3 : N3) (hL3 : L3) (S : Sv P r) (ζ : S.K ≃+* S.K) (s : Module.End ℚ_[l] S.Z)
    (hZt : AutomorphismActsOnCover S ζ s) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (z : S.Z) (u : S.K) (hu : U1 u)
    (hzu : S.at z 0 = S.C.toCe.cl u) (hW : ∑ i, P.al (c i) * S.V.lg (p i) (s z - z) = 0) :
    PolarCombination S ζ p c (lo l u) = 0 := by
  have hQl := bundledCover_splitting_padic_condition hL3 S
  have hζn : ∀ x, ‖ζ x‖ ≤ ‖x‖ := fun x => (hZt.1 x).1
  have hU1ζ : U1 (ζ u) := by
    unfold U1 at *
    rw [show ζ u - 1 = ζ (u - 1) by rw [map_sub, map_one]]
    exact lt_of_le_of_lt (hζn _) hu
  have hs0 : S.at (s z) 0 = S.C.toCe.cl (ζ u) := hZt.2.2.2.2 z 0 u hu hzu
  have hG : ∀ v : S.K, U1 v → S.C.toCe.cl v ∈ S.C.toCe.G 1 := fun v hv =>
    AddSubgroup.subset_closure ⟨v, ⟨hv, hv.le⟩, rfl⟩
  have hL := S.V.md.2.2.1
  have hlo : lo l (ζ u) = ζ (lo l u) := log_map_eq_map_log hN3 S hQl ζ.toRingHom hζn u hu hU1ζ
  have hLd : S.V.L (S.at (s z - z) 0) = S.C.h (ζ (lo l u) - lo l u) := by
    show S.V.L (S.at (s z) 0 - S.at z 0) = _
    rw [hs0, hzu, sub_eq_add_neg, classLog_add S.C.toCe hN1 hN3 hQl _ hL _ _ (hG _ hU1ζ) (neg_mem (hG _ hu)),
      classLog_neg S.C.toCe hN1 hN3 hQl _ hL _ (hG _ hu), hL _ hU1ζ, hL _ hu,
      hlo, map_sub, sub_eq_add_neg]
  have hθ := congrArg P.θ hW
  rw [map_sum, map_zero] at hθ
  unfold PolarCombination
  rw [← hθ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, (P.cs (c i)).1, ((S.V.pe (p i)).2 _).2.1, hLd]
end T
end PadicSections.G.LocalCurveModels
