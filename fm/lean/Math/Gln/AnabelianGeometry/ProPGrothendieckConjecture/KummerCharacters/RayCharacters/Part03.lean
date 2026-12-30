import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.FrobeniusValuesUniqueness

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

theorem HE_of_HA : TotallyComplexRayCharacters → FourthKummerCharacterStatement := by
  intro hA p hp Ω _ inst _ _ U
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨K, _, _, _, hG, hC, hU, hc⟩ := ap_fld Ω U U.isOpen
  have := ap_cl Ω K
  let r : (Ω ≃ₐ[K] Ω) →* U := MonoidHom.mk' (fun g => ⟨g.restrictScalars ℚ, hU _ g.commutes⟩) fun _ _ => rfl
  have hr : Continuous r := hc.subtype_mk _
  let π : U → (K ≃ₐ[ℚ] K) := fun g => AlgEquiv.restrictNormalHom K g.1
  refine Set.Finite.of_finite_image (f := fun φ => (φ.toMonoidHom.comp r, fun c => φ (Function.invFun π c))) ?_ ?_
  · refine ((hA p K Ω).prod Set.finite_univ).subset ?_
    rintro _ ⟨φ, h, rfl⟩
    exact ⟨⟨(isOpen_discrete {1}).preimage (φ.continuous.comp hr), fun q q1 q2 g hg => h q q1 q2 (r g) hg⟩, trivial⟩
  · intro φ _ ψ _ e
    refine ContinuousMonoidHom.ext fun g => ?_
    set s := Function.invFun π (π g) with hs
    have h1 : π s = π g := Function.invFun_eq ⟨g, rfl⟩
    have h2 : ∀ x, (s⁻¹ * g).1 (algebraMap K Ω x) = algebraMap K Ω x := fun x => by
      have h3 : (s⁻¹ * g).1.restrictNormal K = 1 := by
        change AlgEquiv.restrictNormalHom K (s.1⁻¹ * g.1) = 1
        rw [map_mul, map_inv, inv_mul_eq_one]; exact h1
      rw [← AlgEquiv.restrictNormal_commutes, h3]; rfl
    let t : Ω ≃ₐ[K] Ω := { (s⁻¹ * g).1.toRingEquiv with commutes' := h2 }
    have h4 : φ (s⁻¹ * g) = ψ (s⁻¹ * g) := DFunLike.congr_fun (congrArg Prod.fst e) t
    have h5 : φ s = ψ s := congrFun (congrArg Prod.snd e) (π g)
    rw [← mul_inv_cancel_left s g, map_mul φ s, map_mul ψ s, h4, h5]
end ProPGrothendieck.KummerCharacters₂.E
