import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FiniteOverRationalFunctions
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.NegativeDegree

namespace PadicSections
namespace K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem residuePlace_isUnif_of_isUnif (V : B.HPlace k F) {t : F} (ht : B.IsUnif V t) :
    AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) t := by
  refine ⟨?_, ht.1, ht.2⟩
  intro h0
  exact B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])

theorem isUnif_of_residuePlace_isUnif (V : B.HPlace k F) {t : F}
    (ht : AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) t) : B.IsUnif V t :=
  ⟨ht.2.1, ht.2.2⟩

theorem exists_isUnif_of_isFunField₄ [IsAlgClosed k] (h : B.IsFunField k F) (V : B.HPlace k F) :
    ∃ t, B.IsUnif V t := by
  let _ := RatFuncAlgebra k F h
  have _ := ratFuncAlgebra_finiteDimensional₂ k F h
  have _ := ratFuncAlgebra_isScalarTower₂ k F h
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F)
  exact ⟨t, isUnif_of_residuePlace_isUnif V ht⟩

theorem place_deg_eq_one_of_isAlgClosed₄ [IsAlgClosed k] (h : B.IsFunField k F) (V : B.HPlace k F) : V.deg = 1 := by
  let _ := RatFuncAlgebra k F h
  have _ := ratFuncAlgebra_finiteDimensional₂ k F h
  have _ := ratFuncAlgebra_isScalarTower₂ k F h
  unfold B.HPlace.deg
  set p := (V.max).comap V.ring.subtype
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  refine (finrank_eq_one_iff_of_nonzero' (Submodule.Quotient.mk (p := p) (⟨1, h1⟩ : V.ring)) ?_).2 ?_
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    show ¬ V.1.valuation (1 : F) < 1
    simp
  · intro w
    obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective p w
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_value_thm (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) (g := g) hg
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    show V.1.valuation (c • (1 : F) - g) < 1
    rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap]
    exact hc

theorem exists_isDivOf_of_ne_zero₃ [IsAlgClosed k] (h : B.IsFunField k F) {f : F} (hf : f ≠ 0) :
    ∃ D, B.IsDivOf k F f D := by
  let _ := RatFuncAlgebra k F h
  have _ := ratFuncAlgebra_finiteDimensional₂ k F h
  have _ := ratFuncAlgebra_isScalarTower₂ k F h
  exact ⟨AbsoluteGrothendieck.ClassGroupPTorsion.C.dv k f, fun V t ht =>
    AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_spec (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) (residuePlace_isUnif_of_isUnif V ht) hf⟩

theorem ord_eq_of_isDivOf₂ [IsAlgClosed k] (h : B.IsFunField k F) {f : F} {D : B.HDiv k F}
    (hD : B.IsDivOf k F f D) (V : B.HPlace k F) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f = D V := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₄ h V
  have hex : ∃ n : ℤ, ∃ t : F, AbsoluteGrothendieck.ResiduesAndForms.C.Res.IsUnif (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k F) t ∧
      V.1.valuation f = V.1.valuation t ^ n := ⟨D V, t, residuePlace_isUnif_of_isUnif V ht, hD V t ht⟩
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  rw [dif_pos hex]
  obtain ⟨t', ht', he⟩ := hex.choose_spec
  have ht'' := isUnif_of_residuePlace_isUnif V ht'
  have e3 := (hD V t' ht'').symm.trans he
  exact (zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht'')) ht''.1.ne e3).symm

theorem divisor_deg_eq_riemannRoch_deg [IsAlgClosed k] (h : B.IsFunField k F) (D : B.HDiv k F) :
    B.HDiv.deg D = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by
  unfold B.HDiv.deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [place_deg_eq_one_of_isAlgClosed₄ h V]
  simp

theorem poleDegreeEqFieldDegree_holds : PadicSections.O.PoleDegreeEqFieldDegree.{0} := by
  intro k F _ _ _ _ h f hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf isAlgebraic_zero
  refine ⟨exists_isDivOf_of_ne_zero₃ h hf0, fun D hD => ?_⟩
  let _ := RatFuncAlgebra k F h
  have _ := ratFuncAlgebra_finiteDimensional₂ k F h
  have _ := ratFuncAlgebra_isScalarTower₂ k F h
  obtain ⟨h1, h2⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.finrank_eq_deg_poleDivisor₂ (k := k) hf
  refine ⟨h1, ?_⟩
  rw [h2, divisor_deg_eq_riemannRoch_deg h]
  congr 1
  ext V
  rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.poleDivisor_apply₅, ord_eq_of_isDivOf₂ h hD V]
  simp only [O.DivisorPolePart₂]
  exact max_comm _ _

end K
end PadicSections
