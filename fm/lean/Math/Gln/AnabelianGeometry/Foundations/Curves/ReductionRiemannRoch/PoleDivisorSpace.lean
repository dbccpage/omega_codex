import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.PlacesAndIntegrality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.V Classical Polynomial

namespace PoleDivisorRiemannRochSpace

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem adj_le (V : ValuationSubring F) (hc : ∀ c, algebraMap κ F c ∈ V) {s : F} (hs : s ∈ V) :
    ∀ a ∈ Algebra.adjoin κ {s}, a ∈ V := by
  let S : Subalgebra κ F := { V.toSubring.toSubsemiring with algebraMap_mem' := hc }
  have h := Algebra.adjoin_le (R := κ) (S := S) (s := {s}) (Set.singleton_subset_iff.2 hs)
  exact fun a ha => h ha

theorem mem_of_int (V : ValuationSubring F) (hc : ∀ c, algebraMap κ F c ∈ V) {s f : F}
    (hs : s ∈ V) (hf : IsIntegral (Algebra.adjoin κ {s}) f) : f ∈ V := by
  have hA := adj_le V hc hs
  obtain ⟨p, hm, hp⟩ := hf
  let φ : Algebra.adjoin κ {s} →+* V.valuation.integer :=
    { toFun := fun a => ⟨a, (V.valuation_le_one_iff _).2 (hA a a.2)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hI : IsIntegral V.valuation.integer f := by
    refine ⟨p.map φ, hm.map φ, ?_⟩
    rw [eval₂_map]
    exact hp
  have := (Valuation.integer.integers V.valuation).isIntegral_iff_v_le_one.1 hI
  exact (V.valuation_le_one_iff f).1 this

theorem mem_integralFunctionsBoundedPole_iff (hunif : ∀ V : HPlace κ F, ∃ u, IsUnif V u) {t : F} (ht0 : t ≠ 0)
    {D : HDiv κ F} (hD : IsDivOf κ F t D) (N : ℕ) (f : F) :
    f ∈ integralFunctionsBoundedPole (κ := κ) t N ↔ InL ((N : ℤ) • DivisorPolePart₂ D) f := by
  have hEV : ∀ V, ((N : ℤ) • DivisorPolePart₂ D) V = (N : ℤ) * max (-(D V)) 0 := by
    intro V
    simp [DivisorPolePart₂, Finsupp.mapRange_apply]
  constructor
  · rintro ⟨hA, hA'⟩ V u hu
    have h2 : V.1.valuation t = V.1.valuation u ^ D V := hD V u hu
    by_cases htV : t ∈ V.1
    · have hDn : 0 ≤ D V := by
        have := (valuation_uniformizer_zpow_le_iff₃ V hu (D V) 0).1 (by
          show V.1.valuation u ^ D V ≤ V.1.valuation u ^ (0 : ℤ)
          rw [zpow_zero, ← h2]; exact (V.1.valuation_le_one_iff t).2 htV)
        exact this
      rw [hEV, max_eq_right (by omega), mul_zero, neg_zero, zpow_zero]
      exact (V.1.valuation_le_one_iff f).2 (mem_of_int V.1 V.2.1 htV hA)
    · have hti : t⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem t).resolve_left htV
      have hg := mem_of_int V.1 V.2.1 hti hA'
      have hDneg : D V < 0 := by
        by_contra hc
        apply htV
        rw [← V.1.valuation_le_one_iff, h2]
        have := (valuation_uniformizer_zpow_le_iff₃ V hu (D V) 0).2 (by omega)
        rwa [zpow_zero] at this
      rw [hEV, max_eq_left (by omega)]
      have e : f = (f * t⁻¹ ^ N) * t ^ N := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, mul_one]
      calc V.1.valuation f = V.1.valuation (f * t⁻¹ ^ N) * V.1.valuation t ^ N := by
            conv_lhs => rw [e]
            rw [map_mul, map_pow]
        _ ≤ 1 * V.1.valuation t ^ N :=
            mul_le_mul' ((V.1.valuation_le_one_iff _).2 hg) le_rfl
        _ = V.1.valuation u ^ (-((N : ℤ) * -(D V))) := by
            rw [one_mul, h2, ← zpow_natCast, ← zpow_mul]; ring_nf
  · intro hyL
    refine ⟨grdNineDInt_holds κ F t f (fun V hVc hzV => ?_),
      grdNineDInt_holds κ F t⁻¹ _ (fun V hVc hzV => ?_)⟩
    · by_cases hV : V = ⊤
      · rw [hV]; exact ValuationSubring.mem_top _
      let Vp : HPlace κ F := ⟨V, hVc, hV⟩
      obtain ⟨u, hu⟩ := hunif Vp
      have h1 := hyL Vp u hu
      have h2 := hD Vp u hu
      have hDn : 0 ≤ D Vp := by
        have := (valuation_uniformizer_zpow_le_iff₃ Vp hu (D Vp) 0).1 (by
          show V.valuation u ^ D Vp ≤ V.valuation u ^ (0 : ℤ)
          rw [zpow_zero, ← h2]; exact (V.valuation_le_one_iff t).2 hzV)
        exact this
      rw [hEV, max_eq_right (by omega), mul_zero, neg_zero, zpow_zero] at h1
      exact (V.valuation_le_one_iff f).1 h1
    · by_cases hV : V = ⊤
      · rw [hV]; exact ValuationSubring.mem_top _
      let Vp : HPlace κ F := ⟨V, hVc, hV⟩
      obtain ⟨u, hu⟩ := hunif Vp
      have h1 := hyL Vp u hu
      have h2 : V.valuation t = V.valuation u ^ D Vp := hD Vp u hu
      have hvt0 : V.valuation u ≠ 0 := (zero_lt_valuation_of_isUnif Vp hu).ne'
      have hDn : D Vp ≤ 0 := by
        have h3 : V.valuation u ^ (-(D Vp)) ≤ V.valuation u ^ (0 : ℤ) := by
          rw [zpow_zero, zpow_neg, ← h2, ← map_inv₀]
          exact (V.valuation_le_one_iff _).2 hzV
        have := (valuation_uniformizer_zpow_le_iff₃ Vp hu (-(D Vp)) 0).1 h3
        omega
      rw [hEV, max_eq_left (by omega)] at h1
      rw [← V.valuation_le_one_iff, map_mul, map_pow, map_inv₀, h2]
      have e1 : ((V.valuation u ^ D Vp)⁻¹) ^ N = V.valuation u ^ (-((N : ℤ) * D Vp)) := by
        rw [← zpow_neg, ← zpow_natCast, ← zpow_mul]; ring_nf
      rw [e1]
      calc V.valuation f * V.valuation u ^ (-((N : ℤ) * D Vp))
          ≤ V.valuation u ^ (-((N : ℤ) * -(D Vp))) * V.valuation u ^ (-((N : ℤ) * D Vp)) :=
            mul_le_mul' h1 le_rfl
        _ = 1 := by rw [← zpow_add₀ hvt0]; ring_nf; exact zpow_zero _

end PoleDivisorRiemannRochSpace

end G
end PadicSections
