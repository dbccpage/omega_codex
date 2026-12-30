import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.PairingSurjective

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace LocalFunctionalDuality

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_weilDifferentialLocalForm_ne_zero {g : ℤ} {K0 : HDiv ka K} {om : (HPlace ka K → K) →ₗ[ka] ka}
    (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K g K0 om) (pi : HPlace ka K → Kˣ) (hpi : ∀ V, IsUnif V (pi V : K))
    (V : HPlace ka K) : ∃ y ∈ V.1, FunctionFieldLFunctionRoots.weilDifferentialLocalForm om pi K0 V y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hk := hW.2.2.2.2.2.1
  have hkill : ∀ η ∈ PadicSections.K.RrA (K0 + Finsupp.single V 1), om η = 0 := by
    intro η hη
    set p : K := (pi V : K) with hp
    have hp0 : p ≠ 0 := Units.ne_zero _
    have hv0 : V.1.valuation p ≠ 0 := by simpa using hp0
    set y : K := p ^ (K0 V + 1) * η V with hy
    have hyV : y ∈ V.1 := by
      rw [← ValuationSubring.valuation_le_one_iff]
      have h1 := hη V p (hpi V)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
      rw [hy, map_mul, map_zpow₀]
      calc V.1.valuation p ^ (K0 V + 1) * V.1.valuation (η V)
          ≤ V.1.valuation p ^ (K0 V + 1) * V.1.valuation p ^ (-(K0 V + 1)) := by gcongr
        _ = 1 := by rw [← zpow_add₀ hv0]; simp
    have hsplit : η = Function.update η V 0 + Function.update (0 : HPlace ka K → K) V (p ^ (-(K0 V) - 1) * y) := by
      funext W
      by_cases hWV : W = V
      · subst hWV
        simp only [Pi.add_apply, Function.update_self, zero_add, hy]
        rw [← mul_assoc, ← zpow_add₀ hp0]
        simp
      · simp [hWV]
    have hu : Function.update η V 0 ∈ PadicSections.K.RrA K0 := by
      intro W t ht
      by_cases hWV : W = V
      · subst hWV; simp
      · have h1 := hη W t ht
        simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hWV), add_zero] at h1
        rw [Function.update_of_ne hWV]
        exact h1
    rw [hsplit, map_add, (hk K0).2 le_rfl _ hu, zero_add]
    exact hc y hyV
  have hle := (hk _).1 hkill
  have := Finsupp.le_def.1 hle V
  simp at this

theorem repartitionDuality_holds : FunctionFieldLFunctionRoots.RepartitionDuality := by
  intro ka K _ _ _ _ hF g K0 om hW
  exact ⟨fun D φ => DualityPairing.surj hF hW D φ, fun pi hpi V => exists_weilDifferentialLocalForm_ne_zero hW pi hpi V⟩

end LocalFunctionalDuality
end G
end PadicSections
