import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.AdeleDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Statement

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
def PlacesDiscreteOfDegreeOne : Prop :=
  (∀ V : B.HPlace k F, ∃ t, B.IsUnif V t) ∧ (∀ f : F, f ≠ 0 → ∃ D, B.IsDivOf k F f D) ∧
    ∀ V : B.HPlace k F, V.deg = 1

theorem placesDiscreteOfDegreeOne_of_isFunField (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed k] (h : B.IsFunField k F) :
    PlacesDiscreteOfDegreeOne k F := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := hB k F h
  exact ⟨h1, h2, h3⟩

private theorem valuation_uniformizer_pos₆ (V : B.HPlace k F) {t : F} (ht : B.IsUnif V t) :
    0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

private theorem isUnif_place_of_isUnif (V : B.HPlace k F) {t : F} (ht : B.IsUnif V t) :
    IsUnif (V : Place k F) t := by
  refine ⟨?_, ht.1, ht.2⟩
  intro h0
  exact B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])

private theorem of_w3 (V : B.HPlace k F) {t : F} (ht : IsUnif (V : Place k F) t) :
    B.IsUnif V t :=
  ⟨ht.2.1, ht.2.2⟩

theorem ord_eq_divisor_apply (hd : PlacesDiscreteOfDegreeOne k F) {f : F} {D : B.HDiv k F} (hD : B.IsDivOf k F f D)
    (V : B.HPlace k F) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f = D V := by
  obtain ⟨t, ht⟩ := hd.1 V
  have hex : ∃ n : ℤ, ∃ t : F, IsUnif (V : Place k F) t ∧ V.1.valuation f = V.1.valuation t ^ n :=
    ⟨D V, t, isUnif_place_of_isUnif V ht, hD V t ht⟩
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  rw [dif_pos hex]
  obtain ⟨t', ht', he⟩ := hex.choose_spec
  have ht'' := of_w3 V ht'
  have e2 := hD V t' ht''
  have e3 := e2.symm.trans he
  exact (zpow_right_injective₀ (valuation_uniformizer_pos₆ V ht'') ht''.1.ne e3).symm

theorem divisor_deg_eq_riemannRoch_deg₂ (hd : PlacesDiscreteOfDegreeOne k F) (D : B.HDiv k F) : B.HDiv.deg D = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by
  unfold B.HDiv.deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hd.2.2 V]
  simp

theorem inL_iff_mem_riemannRochSpace (hd : PlacesDiscreteOfDegreeOne k F) (D : B.HDiv k F) (f : F) :
    B.InL D f ↔ f ∈ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D := by
  by_cases hf : f = 0
  · subst hf
    refine ⟨fun _ => Or.inl rfl, fun _ V t _ => ?_⟩
    rw [map_zero]
    exact zero_le
  · obtain ⟨D0, hD0⟩ := hd.2.1 f hf
    have key : ∀ (V : B.HPlace k F) (t : F), B.IsUnif V t →
        (V.1.valuation f ≤ V.1.valuation t ^ (-(D V)) ↔ -D V ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f) := by
      intro V t ht
      rw [hD0 V t ht, ord_eq_divisor_apply hd hD0 V]
      exact zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos₆ V ht) ht.1
    constructor
    · intro h
      refine Or.inr fun V => ?_
      obtain ⟨t, ht⟩ := hd.1 V
      exact (key V t ht).1 (h V t ht)
    · rintro (h | h)
      · exact absurd h hf
      · intro V t ht
        exact (key V t ht).2 (h V)

theorem riemannRochSpace_eq_span (hd : PlacesDiscreteOfDegreeOne k F) (D : B.HDiv k F) :
    B.LSp D = Submodule.span k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D) := by
  unfold B.LSp
  congr 1
  ext f
  exact inL_iff_mem_riemannRochSpace hd D f

theorem finrank_riemannRochSpace_eq_dm (hd : PlacesDiscreteOfDegreeOne k F) (D : B.HDiv k F) :
    Module.finrank k (B.LSp D) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D) := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm
  rw [riemannRochSpace_eq_span hd D]

theorem riemannRoch_genus_of_isGenus (hd : PlacesDiscreteOfDegreeOne k F) {g : ℤ} (hg : B.IsGenus k F g) :
    AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus k F g := by
  refine ⟨fun D => ?_, ?_⟩
  · have := (hg.1 D).2
    rw [divisor_deg_eq_riemannRoch_deg₂ hd D, finrank_riemannRochSpace_eq_dm hd D] at this
    exact this
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨D, ?_⟩
    rw [divisor_deg_eq_riemannRoch_deg₂ hd D, finrank_riemannRochSpace_eq_dm hd D] at hD
    exact hD

end K
end PadicSections
