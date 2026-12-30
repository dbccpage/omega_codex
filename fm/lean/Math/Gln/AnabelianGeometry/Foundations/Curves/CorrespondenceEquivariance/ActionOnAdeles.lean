import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.FormsUnderAutomorphism

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

noncomputable def AdeleTransport {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (ξ : C.CurvePlace₂ →₀ C.F) : C.CurvePlace₂ →₀ C.F :=
  Finsupp.mapRange (fun x => γ⁻¹ x) (map_zero γ⁻¹) (Finsupp.mapDomain (B.HPlace.push (ka γ⁻¹)) ξ)

theorem adeleTransport_apply {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (ξ : C.CurvePlace₂ →₀ C.F) (W : C.CurvePlace₂) :
    AdeleTransport γ ξ (B.HPlace.push (ka γ⁻¹) W) = γ⁻¹ (ξ W) := by
  simp only [AdeleTransport, Finsupp.mapRange_apply]
  rw [Finsupp.mapDomain_apply_of_injective (B.HPlace.push_injective _)]

theorem adeleTransport_apply' {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (ξ : C.CurvePlace₂ →₀ C.F) (V : C.CurvePlace₂) :
    AdeleTransport γ ξ V = γ⁻¹ (ξ (B.HPlace.push (ka γ) V)) := by
  conv_lhs => rw [← place_push_inv_push γ V]
  exact adeleTransport_apply γ ξ _

theorem adeleTransport_supp {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (ξ : C.CurvePlace₂ →₀ C.F) :
    (AdeleTransport γ ξ).support = ξ.support.image (B.HPlace.push (ka γ⁻¹)) := by
  simp only [AdeleTransport]
  rw [Finsupp.support_mapRange_of_injective (map_zero γ⁻¹) _ (γ⁻¹).injective,
    Finsupp.mapDomain_support_of_injective (B.HPlace.push_injective _)]

theorem adelePairing_sh_eq_adeleTransport {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F)
    (hrs : ∀ (V : C.CurvePlace₂) (x : C.F), Δ.rs (B.HPlace.push (ka γ) V) (Δ.sh γ x) = Δ.rs V x)
    (ξ : C.CurvePlace₂ →₀ C.F) (x : C.F) : Δ.pr ξ (Δ.sh γ x) = Δ.pr (AdeleTransport γ ξ) x := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [adeleTransport_supp, Finset.sum_image (fun a _ b _ hab => B.HPlace.push_injective _ hab)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [adeleTransport_apply]
  dsimp only
  rw [← hrs (B.HPlace.push (ka γ⁻¹) W) (γ⁻¹ (ξ W) * x), place_push_push_inv]
  congr 1
  simp [CoordinateDerivation₂.sh, AlgEquiv.aut_inv, mul_assoc]

theorem isDivOf_push_automorphism {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) {f : C.F} {D : C.Dv}
    (hD : B.IsDivOf Ω C.F f D) : B.IsDivOf Ω C.F (γ f) (B.HDiv.push (ka γ) D) := by
  intro W t ht
  obtain ⟨V0, rfl⟩ : ∃ V0, B.HPlace.push (ka γ) V0 = W := ⟨_, B.HPlace.push_inv (ka γ) W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀]
  have := hD V0 _ (B.IsUnif.of_push (ka γ) V0 ht)
  simpa [ka] using this

end PadicSections.G.Mv
