import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.DivisorPushforward

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem valuation_eq_of_isUnif₂ {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {V : B.HPlace Ω F}
    {t t' : F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') : V.1.valuation t' = V.1.valuation t :=
  le_antisymm (ht.2 _ ht'.1) (ht'.2 _ ht.1)

theorem mem_sub_point_iff_laurentCoeff_eq_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) {Z : C.Dv} {f : C.F}
    (hf : f ∈ B.LSp Z) : f ∈ B.LSp (Z - C.pnt V) ↔ C.cf V t (Z V) f = 0 := by
  have h3 := (laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.2.1
  rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅] at hf ⊢
  have hfV : V.1.valuation f ≤ V.1.valuation t ^ (-(Z V)) := hf V t ht
  constructor
  · intro h
    have h' := h V t ht
    simp only [Cv.pnt, Finsupp.sub_apply, Finsupp.single_eq_same] at h'
    exact (h3 f (Z V - 1)).1 h' (Z V) (by omega)
  · intro h0 W t' ht'
    by_cases hW : W = V
    · subst hW
      have hall : ∀ j, Z W - 1 < j → C.cf W t j f = 0 := by
        intro j hj
        rcases eq_or_lt_of_le (show Z W ≤ j by omega) with e | e
        · rw [← e]; exact h0
        · exact (h3 f (Z W)).1 hfV j e
      have h1 := (h3 f (Z W - 1)).2 hall
      simp only [Cv.pnt, Finsupp.sub_apply, Finsupp.single_eq_same]
      rw [valuation_eq_of_isUnif₂ ht ht']
      exact h1
    · have h1 := hf W t' ht'
      have e : (Z - C.pnt V) W = Z W := by
        simp [Cv.pnt, Finsupp.single_apply, Ne.symm hW]
      rw [e]; exact h1

theorem reduction_place_eq_self_of_rational (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) : ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → ∀ V : C.CurvePlace₂, C.IsRationalPointOver (k0 K k Ω) V → rp V = V := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hOv hRj V hV
  obtain ⟨-, -, -, h4, -, h6, -, h8, -⟩ := hRj
  have hG := (hGn p K k Ω hp hU C hC).2.1
  have hP := (hPv p K k Ω hp hU C hC (k0 K k Ω) V).1 hV
  refine (hG V (rp V) fun f hf0 hfr => ?_).symm
  have hfL : f ∈ C.FunctionSubfieldOver (k0 K k Ω) := mem_functionsOver_of_mem_baseForm C _ hf0
  obtain ⟨hfV, -⟩ := h6 V f hfL hfr
  refine ⟨hfV, ?_⟩
  obtain ⟨hu, hrd⟩ := h4 f hfL
  have h8' := (h8 ⟨f, hu⟩ (rp V) (fun x hx => (h6 x f hfL (by rw [hx]; exact hfr)).1)).2 V rfl
  rw [hrd] at h8'
  have hk := hOv _ (hP f hf0 hfV)
  exact specializesTo_unique s hk h8'

end PadicSections.G.ThetaVarieties
