import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Monomials
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Lemmas
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Cm
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  (S : Sv P r)

theorem map_twist_comm_of_mem_discPointUnitGroup (ζ : S.K ≃+* S.K) (hζc : ∀ s, ζ (S.C.c s) = S.C.c s) (hζR : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ x))
    (σ : Au l) (hσ : IsIsometryFixingField k σ) (u : S.K ˣ) (hu : u ∈ DiscPointUnitGroup S.C) :
    ζ (CoeffTwist S.C.toLr σ (u : S.K)) = CoeffTwist S.C.toLr σ (ζ (u : S.K)) := by
  have htw1 := coeffTwist_one S.C.toLr σ hσ.1
  have htwm := coeffTwist_mul S.C.toLr σ hσ.1
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨j, y, -, hy⟩ := hu
    rw [hy]
    erw [coeffTwist_pt S.C.toLr σ hσ.1]
    rw [pt_eq_one_sub_mul_discMonomial, pt_eq_one_sub_mul_discMonomial, map_sub, map_sub, map_one, map_mul, map_mul, hζc, hζc, coeffTwist_sub S.C.toLr σ hσ.1,
      htw1, htwm, twist_constant S σ hσ, twist_eq_self_of_rational S σ hσ _ (hζR _ (discMonomial_rational S j (-1)))]
  | one => rw [Units.val_one, htw1, map_one, htw1]
  | mul u v _ _ hu hv => rw [Units.val_mul, htwm, map_mul, map_mul, hu, hv, ← htwm, ← map_mul]
  | inv u _ hu =>
    have e1 : ζ (CoeffTwist S.C.toLr σ (↑u⁻¹ : S.K)) * ζ (CoeffTwist S.C.toLr σ (u : S.K)) = 1 := by
      rw [← map_mul, ← htwm, Units.inv_mul, htw1, map_one]
    have e2 : CoeffTwist S.C.toLr σ (ζ (u : S.K)) * CoeffTwist S.C.toLr σ (ζ (↑u⁻¹ : S.K)) = 1 := by
      rw [← htwm, ← map_mul, Units.mul_inv, map_one, htw1]
    rw [hu] at e1
    calc ζ (CoeffTwist S.C.toLr σ (↑u⁻¹ : S.K))
        = ζ (CoeffTwist S.C.toLr σ (↑u⁻¹ : S.K)) * (CoeffTwist S.C.toLr σ (ζ (u : S.K)) *
            CoeffTwist S.C.toLr σ (ζ (↑u⁻¹ : S.K))) := by rw [e2, mul_one]
      _ = CoeffTwist S.C.toLr σ (ζ (↑u⁻¹ : S.K)) := by rw [← mul_assoc, e1, one_mul]
end Cm
end PadicSections.G.LocalCurveModels
