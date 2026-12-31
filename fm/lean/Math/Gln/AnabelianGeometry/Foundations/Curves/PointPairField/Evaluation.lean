import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.Defs

noncomputable section

open Classical

namespace PadicSections.G.EvaluationAtPoint

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) {k Fk : Type} [Field k]
  [Field Fk] [Algebra k Fk] [Algebra k Ω]

def ev (j : Fk →+* C.F) (V : C.CurvePlace₂) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (hj : ∀ c : k, j (algebraMap k Fk c) = algebraMap Ω C.F (algebraMap k Ω c))
    (hV : ∀ f, j f ∈ V.1) : Fk →ₐ[k] Ω where
  toFun f := C.vl V (j f)
  map_one' := by simp only [map_one]; exact C.placeValue_one_eq_one hF hΩ V
  map_mul' f g := by simp only [map_mul]; exact C.placeValue_mul₃ hF hΩ V (hV f) (hV g)
  map_zero' := by simp only [map_zero]; exact C.placeValue_zero hF hΩ V
  map_add' f g := by simp only [map_add]; exact C.placeValue_add₂ hF hΩ V (hV f) (hV g)
  commutes' c := by simp only [hj]; exact C.placeValue_algebraMap₂ hF hΩ V _

theorem ev_apply (j : Fk →+* C.F) (V : C.CurvePlace₂) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (hj : ∀ c : k, j (algebraMap k Fk c) = algebraMap Ω C.F (algebraMap k Ω c))
    (hV : ∀ f, j f ∈ V.1) (f : Fk) : ev C j V hF hΩ hj hV f = C.vl V (j f) := rfl

theorem mem_of_not_pt {L0 : IntermediateField K Ω} {g : ℕ} (j : Fk →+* C.F) (e : HPlace k Fk → C.CurvePlace₂)
    (hL : CarriesFunctionFieldToCurve C L0 g j e) (Q : C.CurvePlace₂) (hQ : ¬ C.IsRationalPointOver L0 Q) (f : Fk) : j f ∈ Q.1 := by
  by_contra hf
  have hk : ∀ c : k, algebraMap k Fk c ∈ Q.1.comap j := by
    intro c
    rw [ValuationSubring.mem_comap, hL.1 c]
    exact Q.2.1 _
  have hne : Q.1.comap j ≠ ⊤ := by
    intro h
    apply hf
    have : f ∈ Q.1.comap j := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  have hv : Q = e ⟨Q.1.comap j, hk, hne⟩ := (hL.2.2.2.1 _ Q).2 rfl
  exact hQ ((hL.2.2.2.2.1 Q).2 ⟨_, hv.symm⟩)

end PadicSections.G.EvaluationAtPoint
