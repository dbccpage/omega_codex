import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.ConstantsSubfield
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.BivariateReadings

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem separable_map_of_separable_map_of_injective {k A B : Type} [Field k] [Field A] [Field B] (φ : k[X] →+* A) (ψ : k[X] →+* B)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (P : (k[X])[X])
    (h : (P.map φ).Separable) : (P.map ψ).Separable := by
  let LX : RatFunc k →+* A := IsFractionRing.lift (K := RatFunc k) hφ
  let LT : RatFunc k →+* B := IsFractionRing.lift (K := RatFunc k) hψ
  have hLX : LX.comp (algebraMap k[X] (RatFunc k)) = φ :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hφ a
  have hLT : LT.comp (algebraMap k[X] (RatFunc k)) = ψ :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hψ a
  have h1 : ((P.map (algebraMap k[X] (RatFunc k))).map LX).Separable := by
    rw [Polynomial.map_map, hLX]; exact h
  have h2 := (separable_map LT).2 ((separable_map LX).1 h1)
  rw [Polynomial.map_map, hLT] at h2
  exact h2

theorem rc1Sep_holds : SeparableSpecializationTransfer := by
  classical
  intro p _ K _ D hOm e1 he1 t htk P₀ hmon hco hsep
  have hcoef : ∀ n, ∃ h : (algebraicConstantsSubfield p D)[X], h.map (algebraicConstantsSubfield p D).subtype = P₀.coeff n := fun n =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hco n i⟩, rfl⟩)
  choose Pc hPc using hcoef
  have hT : ∀ P₁ : ((algebraicConstantsSubfield p D)[X])[X], (∀ n, P₁.coeff n = Pc n) →
      evalCoeffsAt P₀ t = P₁.map (eval₂RingHom (algebraicConstantsSubfield p D).subtype t) := by
    intro P₁ hP₁
    ext n
    rw [evalCoeffsAt, coeff_map, coeff_map, hP₁, coe_evalRingHom, ← hPc, eval_map, coe_eval₂RingHom]
  have hX : ∀ P₁ : ((algebraicConstantsSubfield p D)[X])[X], (∀ n, P₁.coeff n = Pc n) →
      bivariateTransport e1 P₀ = P₁.map (eval₂RingHom (constantsRingHom p D e1 he1) (HE.cX p)) := by
    intro P₁ hP₁
    ext n
    rw [bivariateTransport, coeff_sum_support_monomial P₀ (fun h => (HE.cMapE1 p D e1 h).eval (HE.cX p))
      (by simp [HE.cMapE1]) n, coeff_map, hP₁, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
    simp only [HE.cMapE1, eval_finsetSum, eval_monomial]
    rw [← hPc, support_map_of_injective _ (algebraicConstantsSubfield p D).subtype.injective]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map]
    rfl
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ((algebraicConstantsSubfield p D)[X])[X], ∀ n, P₁.coeff n = Pc n := by
    refine ⟨∑ n ∈ P₀.support, monomial n (Pc n), fun n => ?_⟩
    rw [finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : P₀.coeff n = 0 := notMem_support_iff.1 h
      apply (Polynomial.map_injective _ (algebraicConstantsSubfield p D).subtype.injective)
      rw [hPc, h0, Polynomial.map_zero]
  rw [hT P₁ hP₁]
  exact separable_map_of_separable_map_of_injective _ _ (eval2RingHom_constantsRingHom_injective p D e1 he1) (eval2RingHom_constantsSubfield_injective p D t htk) P₁ (hX P₁ hP₁ ▸ hsep)

end G
end PadicSections

end
