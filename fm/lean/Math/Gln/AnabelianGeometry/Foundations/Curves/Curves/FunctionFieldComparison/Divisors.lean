import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.AdeleDefs

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_types_eq : B.HPlace k F = Place k F := rfl

theorem divisor_types_eq : B.HDiv k F = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F := rfl

variable (k F) in
def HasDiscreteRationalPlaces : Prop :=
  (∀ V : B.HPlace k F, ∃ t, B.IsUnif V t) ∧ (∀ f : F, f ≠ 0 → ∃ D, B.IsDivOf k F f D) ∧
    ∀ V : B.HPlace k F, V.deg = 1

theorem hasDiscreteRationalPlaces_of_isAlgClosed (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed k] (h : B.IsFunField k F) :
    HasDiscreteRationalPlaces k F := by
  obtain ⟨-, h1, h2, -, -, h3, -⟩ := hB k F h
  exact ⟨h1, h2, h3⟩

private theorem uniformizer_valuation_pos₂ (V : B.HPlace k F) {t : F} (ht : B.IsUnif V t) :
    0 < V.1.valuation t :=
  zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)

private theorem uniformizer_valuation_unique (V : B.HPlace k F) {t t' : F} (ht : B.IsUnif V t)
    (ht' : B.IsUnif V t') : V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

private theorem isUnif_toPlace (V : B.HPlace k F) {t : F} (ht : B.IsUnif V t) :
    IsUnif (V : Place k F) t := by
  refine ⟨?_, ht.1, ht.2⟩
  intro h0
  exact B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])

private theorem isUnif_ofPlace (V : B.HPlace k F) {t : F} (ht : IsUnif (V : Place k F) t) :
    B.IsUnif V t :=
  ⟨ht.2.1, ht.2.2⟩

theorem ord_eq_of_isDivOf (hd : HasDiscreteRationalPlaces k F) {f : F} {D : B.HDiv k F} (hD : B.IsDivOf k F f D)
    (V : B.HPlace k F) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f = D V := by
  obtain ⟨t, ht⟩ := hd.1 V
  have hex : ∃ n : ℤ, ∃ t : F, IsUnif (V : Place k F) t ∧ V.1.valuation f = V.1.valuation t ^ n :=
    ⟨D V, t, isUnif_toPlace V ht, hD V t ht⟩
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord
  rw [dif_pos hex]
  obtain ⟨t', ht', he⟩ := hex.choose_spec
  have ht'' := isUnif_ofPlace V ht'
  have e2 := hD V t' ht''
  have e3 := e2.symm.trans he
  exact (zpow_right_injective₀ (uniformizer_valuation_pos₂ V ht'') ht''.1.ne e3).symm

theorem deg_eq_deg_of_rationalPlaces (hd : HasDiscreteRationalPlaces k F) (D : B.HDiv k F) : B.HDiv.deg D = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg D := by
  unfold B.HDiv.deg AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hd.2.2 V]
  simp

theorem isDivOf_iff_eq_ord (hd : HasDiscreteRationalPlaces k F) {f : F} (hf : f ≠ 0) (D : B.HDiv k F) :
    B.IsDivOf k F f D ↔ ∀ V : B.HPlace k F, D V = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f := by
  obtain ⟨D0, hD0⟩ := hd.2.1 f hf
  constructor
  · intro hD V
    exact (ord_eq_of_isDivOf hd hD V).symm
  · intro hD V t ht
    rw [hD V, ord_eq_of_isDivOf hd hD0 V]
    exact hD0 V t ht

theorem riemannRochSpace_mem_comparison (hd : HasDiscreteRationalPlaces k F) (D : B.HDiv k F) (f : F) :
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
      rw [hD0 V t ht, ord_eq_of_isDivOf hd hD0 V]
      exact zpow_le_zpow_iff_right_of_lt_one₀ (uniformizer_valuation_pos₂ V ht) ht.1
    constructor
    · intro h
      refine Or.inr fun V => ?_
      obtain ⟨t, ht⟩ := hd.1 V
      exact (key V t ht).1 (h V t ht)
    · rintro (h | h)
      · exact absurd h hf
      · intro V t ht
        exact (key V t ht).2 (h V)

theorem riemannRochSpace_eq_span₂ (hd : HasDiscreteRationalPlaces k F) (D : B.HDiv k F) :
    B.LSp D = Submodule.span k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D) := by
  unfold B.LSp
  congr 1
  ext f
  exact riemannRochSpace_mem_comparison hd D f

theorem riemannRochSpace_finrank_comparison (hd : HasDiscreteRationalPlaces k F) (D : B.HDiv k F) :
    Module.finrank k (B.LSp D) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL D) := by
  unfold AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm
  rw [riemannRochSpace_eq_span₂ hd D]

theorem isGenus_comparison (hd : HasDiscreteRationalPlaces k F) {g : ℤ} (hg : B.IsGenus k F g) : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus k F g := by
  refine ⟨fun D => ?_, ?_⟩
  · have := (hg.1 D).2
    rw [deg_eq_deg_of_rationalPlaces hd D, riemannRochSpace_finrank_comparison hd D] at this
    exact this
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨D, ?_⟩
    rw [deg_eq_deg_of_rationalPlaces hd D, riemannRochSpace_finrank_comparison hd D] at hD
    exact hD

end FunctionFieldComparison
end K
end PadicSections
