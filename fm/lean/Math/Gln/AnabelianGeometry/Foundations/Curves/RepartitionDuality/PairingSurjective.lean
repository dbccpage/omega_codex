import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionDuality.PairingNondegenerate
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Place

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace DualityPairing

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def pairing (om : (HPlace ka K → K) →ₗ[ka] ka) (L : Submodule ka K) :
    ((PadicSections.K.RepartitionSpace ka K).restrictScalars ka) →ₗ[ka] Module.Dual ka L :=
  LinearMap.mk₂ ka (fun ξ a => om ((a : K) • (ξ : HPlace ka K → K)))
    (fun ξ1 ξ2 a => by simp [smul_add])
    (fun c ξ a => by simp [smul_comm (a : K) c])
    (fun ξ a1 a2 => by simp [add_smul])
    (fun c ξ a => by simp [smul_assoc])

theorem surj (hF : IsFunField ka K) {g : ℤ} {K0 : HDiv ka K} {om : (HPlace ka K → K) →ₗ[ka] ka}
    (hW : FunctionFieldLFunctionRoots.WeilDifferentialData ka K g K0 om) (D : HDiv ka K)
    (φ : Module.Dual ka (LSp (K0 - D))) :
    ∃ ξ ∈ PadicSections.K.RepartitionSpace ka K, ∀ a : LSp (K0 - D), om ((a : K) • ξ) = φ a := by
  haveI : FiniteDimensional ka (LSp (K0 - D)) := (hW.1.1 (K0 - D)).1
  obtain ⟨V⟩ := funFieldHasPlace_holds ka K hF
  have hinj : Function.Injective (pairing om (LSp (K0 - D))).dualMap := by
    rw [injective_iff_map_eq_zero]
    intro F hF0
    set a := (Module.evalEquiv ka (LSp (K0 - D))).symm F with ha
    have hFa : F = Module.evalEquiv ka (LSp (K0 - D)) a := by rw [ha, LinearEquiv.apply_symm_apply]
    have hz : ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K, om ((a : K) • ξ) = 0 := by
      intro ξ hξ
      have := LinearMap.congr_fun hF0 ⟨ξ, hξ⟩
      rw [hFa] at this
      simpa [pairing] using this
    have ha0 : (a : K) = 0 := by
      by_contra hne
      obtain ⟨ξ, hξ, hne2⟩ := DualityNonvanishing.pair_ne hW V hne
      exact hne2 (hz ξ hξ)
    have : a = 0 := Subtype.ext ha0
    rw [hFa, this, map_zero]
  rw [LinearMap.dualMap_injective_iff] at hinj
  obtain ⟨ξ, hξ⟩ := hinj φ
  refine ⟨ξ, ξ.2, fun a => ?_⟩
  have := LinearMap.congr_fun hξ a
  simpa [pairing] using this

end DualityPairing
end G
end PadicSections
