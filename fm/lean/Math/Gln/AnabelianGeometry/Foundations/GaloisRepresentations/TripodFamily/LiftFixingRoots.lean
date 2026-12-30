import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.KummerRoots
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.TowerLifts

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

theorem coefficientGaloisAction_C {K : Type} [Field K] (g : HE.GK K) (c : HE.Cl K) :
    coefficientGaloisAction g (RatFunc.C c) = RatFunc.C (g c) := by
  have h := tT_C g.toRingEquiv c
  rw [RatFunc.algebraMap_eq_C] at h
  exact h

theorem exists_lift_fixing_roots {K : Type} [Field K] (l : ℕ) [Fact l.Prime] (S : Fin 4 → HPlace (HE.Cl K) (Lr K))
    (hC : IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 S) (y : HE.Cl K) (N : ℕ) (hN : (N : HE.Cl K) ≠ 0)
    (α β : R1T l S) (hα : α ^ N = R1z l)
    (hβ : β ^ N = algebraMap (Lr K) (R1T l S) ((RatFunc.X - 1) / (RatFunc.X - RatFunc.C y)))
    (hd : ∀ ζ ξ : HE.Cl K, ζ ^ N = 1 → ξ ^ N = 1 →
      ∃ d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S), d α = R1c l ζ * α ∧ d β = R1c l ξ * β)
    (g : HE.GK K) (hgy : g y = y) (hS : ∀ i, (S i).1.comap (coefficientGaloisAction g).symm.toRingHom = (S i).1) :
    ∃ e : R1T l S ≃+* R1T l S, (∀ x : Lr K, e (algebraMap (Lr K) (R1T l S) x) =
      algebraMap (Lr K) (R1T l S) (coefficientGaloisAction g x)) ∧ e α = α ∧ e β = β := by
  obtain ⟨φ, hφ⟩ := exists_lift_coefficientGaloisAction l S hC g hS
  have hN0 : N ≠ 0 := fun h => hN (by simp [h])
  have hz : coefficientGaloisAction g RatFunc.X = RatFunc.X := tT_X _
  have hw : coefficientGaloisAction g ((RatFunc.X - 1) / (RatFunc.X - RatFunc.C y)) = (RatFunc.X - 1) / (RatFunc.X - RatFunc.C y) := by
    rw [map_div₀, map_sub, map_sub, map_one, hz, coefficientGaloisAction_C, hgy]
  have hR : ∀ c c' : HE.Cl K, R1c (S := S) l c * R1c l c' = R1c l (c * c') := by
    intro c c'; simp only [R1c, map_mul]
  have hR1 : R1c (S := S) l 1 = 1 := by simp [R1c]
  have hRd : ∀ (d : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range S)) (c : HE.Cl K), d (R1c l c) = R1c l c :=
    fun d c => d.commutes _
  have key : ∀ (u : R1T l S) (f : Lr K), u ^ N = algebraMap (Lr K) (R1T l S) f → f ≠ 0 → coefficientGaloisAction g f = f →
      ∃ ζ : HE.Cl K, ζ ^ N = 1 ∧ ζ ≠ 0 ∧ φ u = R1c l ζ * u := by
    intro u f hu hf0 hgf
    have hf' : algebraMap (Lr K) (R1T l S) f ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap (Lr K) (R1T l S)).injective]; exact hf0
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [zero_pow hN0] at hu; exact hf' hu.symm
    have h1 : (φ u * u⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← map_pow, hu, hφ, hgf, mul_inv_cancel₀ hf']
    obtain ⟨ζ, hζN, hζ⟩ := exists_constant_rootOfUnity_eq l N hN _ h1
    refine ⟨ζ, hζN, fun h => ?_, ?_⟩
    · rw [h, zero_pow hN0] at hζN; exact zero_ne_one hζN
    · rw [← hζ, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  have hX0 : (RatFunc.X : Lr K) ≠ 0 := RatFunc.X_ne_zero
  have hW0 : ((RatFunc.X - 1) / (RatFunc.X - RatFunc.C y) : Lr K) ≠ 0 := by
    refine div_ne_zero ?_ ?_
    · exact sub_ne_zero.2 (fun h => by
        have := congrArg RatFunc.intDegree h; simp at this)
    · exact sub_ne_zero.2 (fun h => by
        have := congrArg RatFunc.intDegree h; simp at this)
  obtain ⟨ζ, hζN, hζ0, hζ⟩ := key α RatFunc.X hα hX0 hz
  obtain ⟨ξ, hξN, hξ0, hξ⟩ := key β _ hβ hW0 hw
  obtain ⟨d, hdα, hdβ⟩ := hd ζ⁻¹ ξ⁻¹ (by rw [inv_pow, hζN, inv_one]) (by rw [inv_pow, hξN, inv_one])
  refine ⟨φ.trans d.toRingEquiv, fun x => ?_, ?_, ?_⟩
  · show d (φ _) = _
    rw [hφ]; exact d.commutes _
  · show d (φ α) = α
    rw [hζ, map_mul, hRd, hdα, ← mul_assoc, hR, mul_inv_cancel₀ hζ0, hR1, one_mul]
  · show d (φ β) = β
    rw [hξ, map_mul, hRd, hdβ, ← mul_assoc, hR, mul_inv_cancel₀ hξ0, hR1, one_mul]

end AffineCurveCorrespondences
end G
end PadicSections
