import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.ZeroDivisorConstant
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.ValuesAtPlace

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

open Classical in
noncomputable def PlaceValue (V : HPlace k F) (h : F) : k :=
  if hh : ∃ c : k, V.1.valuation (h - algebraMap k F c) < 1 then hh.choose else 0

theorem placeValue_eq {V : HPlace k F} {h : F} {c : k} (hc : V.1.valuation (h - algebraMap k F c) < 1) :
    PlaceValue V h = c := by
  have hh : ∃ c : k, V.1.valuation (h - algebraMap k F c) < 1 := ⟨c, hc⟩
  unfold PlaceValue
  rw [dif_pos hh]
  exact PadicSections.K.PlaceFunctionValue.uniq hh.choose_spec hc

theorem fontaineMazurCompatibleSystem₂_value [IsAlgClosed k] (hF : IsFunField k F) {V : HPlace k F} {h : F} (hm : h ∈ V.1) :
    V.1.valuation (h - algebraMap k F (PlaceValue V h)) < 1 := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_value_thm (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) (g := h) hm
  rw [placeValue_eq hc]; exact hc

theorem fontaineMazurCompatibleSystem₂_div [IsAlgClosed k] (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    ∃ D, IsDivOf k F f D := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF hf

theorem fontaineMazurCompatibleSystem₂_div_ord [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : D V = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f :=
  (PadicSections.K.ord_eq_of_isDivOf₂ hF hD V).symm

theorem fontaineMazurCompatibleSystem₂_div_uniq [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D D' : HDiv k F}
    (hD : IsDivOf k F f D) (hD' : IsDivOf k F f D') : D = D' :=
  Finsupp.ext fun V => by rw [fontaineMazurCompatibleSystem₂_div_ord hF hD, fontaineMazurCompatibleSystem₂_div_ord hF hD']

theorem fontaineMazurCompatibleSystem₂_places [IsAlgClosed k] (hF : IsFunField k F) : Infinite (HPlace k F) := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.infinite_places (k := k) (F := F)

theorem fontaineMazurCompatibleSystem₂_avoid [IsAlgClosed k] (hF : IsFunField k F) (S : Finset (HPlace k F)) :
    ∃ V, V ∉ S := by
  have := fontaineMazurCompatibleSystem₂_places hF
  exact Infinite.exists_notMem_finset S

theorem fontaineMazurCompatibleSystem₂_ne_zero [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) : f ≠ 0 := by
  rintro rfl
  obtain ⟨V, -⟩ := fontaineMazurCompatibleSystem₂_avoid hF ∅
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have h := hD V t ht
  rw [map_zero] at h
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm

theorem fontaineMazurCompatibleSystem₂_mem_iff [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : f ∈ V.1 ↔ 0 ≤ D V := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  rw [fontaineMazurCompatibleSystem₂_div_ord hF hD]
  exact AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) f

theorem fontaineMazurCompatibleSystem₂_lt_iff [IsAlgClosed k] (hF : IsFunField k F) {f : F} {D : HDiv k F}
    (hD : IsDivOf k F f D) (V : HPlace k F) : V.1.valuation f < 1 ↔ 1 ≤ D V := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  rw [fontaineMazurCompatibleSystem₂_div_ord hF hD]
  have h := AbsoluteGrothendieck.ClassGroupPTorsion.C.val_lt_one_iff (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) f
  rw [h, or_iff_right (fontaineMazurCompatibleSystem₂_ne_zero hF hD)]

theorem fontaineMazurCompatibleSystem₂_const [IsAlgClosed k] (hF : IsFunField k F) {x : F} (hx : IsDivOf k F x 0) :
    ∃ c : k, x = algebraMap k F c := PadicSections.K.RC0LowA_const hF hx

theorem fontaineMazurCompatibleSystem₂_zero [IsAlgClosed k] (hF : IsFunField k F) {h : F}
    (hn : h ∉ Set.range (algebraMap k F)) : ∃ V : HPlace k F, V.1.valuation h < 1 := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  have ht : Transcendental k h := fun ha => hn (hF.2.2 h ha)
  obtain ⟨V, hV⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_zero (k := k) (F := F) ht
  exact ⟨V, hV⟩

theorem fontaineMazurCompatibleSystem₂_interp [IsAlgClosed k] (hF : IsFunField k F) (S : Finset (HPlace k F))
    (c : HPlace k F → k) : ∃ f : F, ∀ V ∈ S, V.1.valuation (f - algebraMap k F (c V)) < 1 := by
  let _ := PadicSections.K.RatFuncAlgebra k F hF
  have _ := PadicSections.K.ratFuncAlgebra_finiteDimensional₂ k F hF
  have _ := PadicSections.K.ratFuncAlgebra_isScalarTower₂ k F hF
  obtain ⟨f, hf⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.approx (k := k) (F := F) S (fun V => algebraMap k F (c V))
    (fun _ => 1)
  refine ⟨f, fun V hV => ?_⟩
  obtain ⟨-, h2⟩ := hf V hV
  rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.val_lt_one_iff (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F)]
  exact Or.inr h2.ge

end G
end PadicSections
