import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.Repartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.ComapValuationSubring
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceOrder.Uniformizer
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Divisors.DegreeSum

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open ProPGrothendieck.FW AlgebraicCurve WithZero

variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem fn_ess (h : Fn κ F) : Algebra.EssFiniteType κ F := IntermediateField.fg_top_iff.1 h.1

theorem fn_transcendental (h : Fn κ F) : ∃ x : F, Transcendental κ x :=
  (trdeg_ne_zero_iff.1 (h.2 ▸ one_ne_zero)).transcendental

theorem fn_finite (h : Fn κ F) {x : F} (hx : Transcendental κ x) : FiniteDimensional (IntermediateField.adjoin κ {x}) F := by
  have := fn_ess h
  have hb := ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 hx).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h.2])
  have ha := hb.isAlgebraic_field
  rw [Set.range_const] at ha
  have : Algebra.EssFiniteType (IntermediateField.adjoin κ {x}) F := .of_comp κ _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem fn_curve [IsAlgClosed κ] (h : Fn κ F) : IsCurveOver κ F :=
  have ⟨x, hx⟩ := fn_transcendental h
  have := fn_finite h hx
  isCurveOver_of_isAlgClosed_of_transcendental x hx

theorem exists_pole {x : F} (hx : Transcendental κ x) : ∃ V : Pl κ F, x ∉ V.1 := by
  have : IsIntegrallyClosedIn (integralClosure κ F).toSubring F := inferInstanceAs (IsIntegrallyClosedIn (integralClosure κ F) F)
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := x) (R := (integralClosure κ F).toSubring)
    fun h => hx (IsIntegral.isAlgebraic h)
  exact ⟨⟨V, fun c => hV ((integralClosure κ F).algebraMap_mem c), fun e => hxV (e ▸ ValuationSubring.mem_top x)⟩, hxV⟩

theorem valuation_const (V : Pl κ F) {c : κ} (hc : c ≠ 0) : V.1.valuation (algebraMap κ F c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using hc))] at h2
  exact le_antisymm h1 h2

def ofPlace (v : Place κ F) : Pl κ F := ⟨v.toValuationSubring, v.algebraMap_mem', v.ne_top'⟩

theorem ofPlace_bijective [CharZero κ] (h : Fn κ F) : Function.Bijective (ofPlace : Place κ F → Pl κ F) := by
  refine ⟨fun v w e => Place.ext (congrArg Subtype.val e), fun V => ?_⟩
  obtain ⟨x, hx⟩ := fn_transcendental h
  have := fn_finite h hx
  have : CharZero (IntermediateField.adjoin κ {x}) := charZero_of_injective_algebraMap (algebraMap κ _).injective
  obtain ⟨v, hv⟩ := Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable (K := κ) x (RingHom.id F) V.1 V.2.1
    (by_contra fun hn => V.2.2 (top_unique fun y _ => by_contra fun hy => hn ⟨y, hy⟩))
  exact ⟨v, Subtype.ext hv⟩

theorem ofPlace_equiv (v : Place κ F) : (ofPlace v).1.valuation.IsEquiv v.adicValuation :=
  v.isEquiv_adicValuation_of_valuationSubring_eq v.toValuationSubring.valuationSubring_valuation

theorem ofPlace_le_iff (v : Place κ F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (ofPlace v).1.valuation f ≤ (ofPlace v).1.valuation g ↔ v.ord g ≤ v.ord f := by
  rw [ofPlace_equiv v f g, v.adicValuation_eq_exp_neg_ord hf, v.adicValuation_eq_exp_neg_ord hg, exp_le_exp, neg_le_neg_iff]

theorem ofPlace_lt_one_iff (v : Place κ F) {f : F} (hf : f ≠ 0) : (ofPlace v).1.valuation f < 1 ↔ 0 < v.ord f := by
  rw [(ofPlace_equiv v).lt_one_iff_lt_one, v.adicValuation_eq_exp_neg_ord hf, ← exp_zero, exp_lt_exp, neg_lt_zero]

theorem ne_zero_of_ord (v : Place κ F) {t : F} (ht : v.ord t = 1) : t ≠ 0 := fun e => by
  rw [e, v.ord_zero] at ht; exact zero_ne_one ht

theorem uniformizer_ofPlace_iff_ord_eq_one (v : Place κ F) (t : F) : Un (ofPlace v) t ↔ v.ord t = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := v.exists_ord_eq_one
    have s0 := ne_zero_of_ord v hs
    have h3 := h2 s ((ofPlace_lt_one_iff v s0).2 (by omega))
    have t0 : t ≠ 0 := by rintro rfl; exact s0 (by simpa using h3)
    rw [ofPlace_le_iff v s0 t0] at h3
    rw [ofPlace_lt_one_iff v t0] at h1
    omega
  · intro ht
    have t0 := ne_zero_of_ord v ht
    refine ⟨(ofPlace_lt_one_iff v t0).2 (by omega), fun a ha => ?_⟩
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    rw [ofPlace_lt_one_iff v a0] at ha
    rw [ofPlace_le_iff v a0 t0]; omega

theorem ofPlace_eq_zpow (v : Place κ F) {f t : F} (hf : f ≠ 0) (ht : v.ord t = 1) (n : ℤ) :
    (ofPlace v).1.valuation f = (ofPlace v).1.valuation t ^ n ↔ n = v.ord f := by
  rw [← map_zpow₀, (ofPlace_equiv v).eq_iff, map_zpow₀, v.adicValuation_eq_exp_neg_ord hf,
    v.adicValuation_eq_exp_neg_ord (ne_zero_of_ord v ht), ht, ← exp_zsmul, exp_inj, smul_eq_mul]
  omega

variable [CharZero κ]

def place (h : Fn κ F) : Pl κ F ≃ Place κ F := (Equiv.ofBijective _ (ofPlace_bijective h)).symm

theorem ofPlace_place (h : Fn κ F) (V : Pl κ F) : ofPlace (place h V) = V := (place h).symm_apply_apply V
theorem place_ofPlace (h : Fn κ F) (v : Place κ F) : place h (ofPlace v) = v := (place h).apply_symm_apply v
theorem place_ring (h : Fn κ F) (V : Pl κ F) : (place h V).toValuationSubring = V.1 := congrArg Subtype.val (ofPlace_place h V)

theorem uniformizer_iff_ord_eq_one (h : Fn κ F) (V : Pl κ F) (t : F) : Un V t ↔ (place h V).ord t = 1 := by
  rw [← uniformizer_ofPlace_iff_ord_eq_one, ofPlace_place]

theorem lt_one_iff (h : Fn κ F) (V : Pl κ F) {f : F} (hf : f ≠ 0) : V.1.valuation f < 1 ↔ 0 < (place h V).ord f := by
  obtain ⟨v, rfl⟩ := (ofPlace_bijective h).2 V
  rw [place_ofPlace, ofPlace_lt_one_iff v hf]

theorem isDiv_iff (h : Fn κ F) (f : F) (D : Div κ F) : IsDiv f D ↔ f ≠ 0 ∧ ∀ V, D V = (place h V).ord f := by
  refine and_congr_right fun hf => forall_congr' fun V => ?_
  obtain ⟨v, rfl⟩ := (ofPlace_bijective h).2 V
  rw [place_ofPlace]
  obtain ⟨s, hs⟩ := v.exists_ord_eq_one
  exact ⟨fun H => (ofPlace_eq_zpow v hf hs _).1 (H s ((uniformizer_ofPlace_iff_ord_eq_one v s).2 hs)),
    fun H t ht => (ofPlace_eq_zpow v hf ((uniformizer_ofPlace_iff_ord_eq_one v t).1 ht) _).2 H⟩

def divisorEquiv (h : Fn κ F) : Div κ F ≃+ Divisor κ F := Finsupp.domCongr (place h)

theorem divisorEquiv_apply (h : Fn κ F) (D : Div κ F) (V : Pl κ F) : divisorEquiv h D (place h V) = D V :=
  congrArg D ((place h).symm_apply_apply V)

theorem degree_divisorEquiv [IsAlgClosed κ] (h : Fn κ F) (D : Div κ F) : Divisor.degree (divisorEquiv h D) = deg D := by
  have := fn_curve h
  rw [Divisor.degree_eq_sum]
  simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  exact Finsupp.sum_equivMapDomain (place h) D fun _ n => n

end SectionsAndComplements.Jac
