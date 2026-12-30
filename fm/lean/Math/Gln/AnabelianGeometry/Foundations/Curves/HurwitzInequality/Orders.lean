import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_pos {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_le_iff₄ {V : HPlace k F} {t : F} (ht : IsUnif V t) (a b : ℤ) :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos ht) ht.1

theorem isDivOf_unique₅ (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D D' : HDiv k F}
    (h : IsDivOf k F f D) (h' : IsDivOf k F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  exact zpow_right_injective₀ (valuation_uniformizer_pos ht) (ne_of_lt ht.1)
    ((h V t ht).symm.trans (h' V t ht))

open Classical in
def OrderAtPlace (V : HPlace k F) (f : F) : ℤ :=
  if h : ∃ D : HDiv k F, IsDivOf k F f D then h.choose V else 0

theorem orderAtPlace_eq (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} {D : HDiv k F}
    (h : IsDivOf k F f D) (V : HPlace k F) : OrderAtPlace V f = D V := by
  have hex : ∃ D : HDiv k F, IsDivOf k F f D := ⟨D, h⟩
  unfold OrderAtPlace
  rw [dif_pos hex, isDivOf_unique₅ hu hex.choose_spec h]

theorem valuation_eq_zpow_orderAtPlace (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} (hf : f ≠ 0) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) : V.1.valuation f = V.1.valuation t ^ OrderAtPlace V f := by
  obtain ⟨D, hD⟩ := hd f hf
  rw [orderAtPlace_eq hu hD, hD V t ht]

theorem valuation_le_zpow_iff_le_orderAtPlace (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} (hf : f ≠ 0) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (n : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ n ↔ n ≤ OrderAtPlace V f := by
  rw [valuation_eq_zpow_orderAtPlace hd hu hf ht, valuation_unif_zpow_le_iff₄ ht]

theorem mem_place_iff_orderAtPlace_nonneg (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} (hf : f ≠ 0) (V : HPlace k F) :
    f ∈ V.1 ↔ 0 ≤ OrderAtPlace V f := by
  obtain ⟨t, ht⟩ := hu V
  rw [← valuation_le_zpow_iff_le_orderAtPlace hd hu hf ht 0, zpow_zero, V.1.valuation_le_one_iff]

theorem orderAtPlace_mul (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (V : HPlace k F) :
    OrderAtPlace V (f * g) = OrderAtPlace V f + OrderAtPlace V g := by
  obtain ⟨D, hD⟩ := hd f hf
  obtain ⟨D', hD'⟩ := hd g hg
  have h : IsDivOf k F (f * g) (D + D') := fun W t ht => by
    rw [map_mul, hD W t ht, hD' W t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero W ht)]
  rw [orderAtPlace_eq hu h, orderAtPlace_eq hu hD, orderAtPlace_eq hu hD',
    Finsupp.add_apply]

theorem orderAtPlace_one (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) (V : HPlace k F) :
    OrderAtPlace V (1 : F) = 0 := by
  have h : IsDivOf k F (1 : F) 0 := fun W t _ => by simp
  rw [orderAtPlace_eq hu h]; rfl

theorem orderAtPlace_pow (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} (hf : f ≠ 0) (V : HPlace k F) (n : ℕ) :
    OrderAtPlace V (f ^ n) = n * OrderAtPlace V f := by
  induction n with
  | zero => simp [orderAtPlace_one hu]
  | succ n ih =>
    rw [pow_succ, orderAtPlace_mul hd hu (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem orderAtPlace_inv (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {f : F} (hf : f ≠ 0) (V : HPlace k F) :
    OrderAtPlace V f⁻¹ = - OrderAtPlace V f := by
  have := orderAtPlace_mul hd hu hf (inv_ne_zero hf) V
  rw [mul_inv_cancel₀ hf, orderAtPlace_one hu] at this
  omega

theorem orderAtPlace_algebraMap (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t) {c : k} (hc : c ≠ 0)
    (V : HPlace k F) : OrderAtPlace V (algebraMap k F c) = 0 := by
  have h : IsDivOf k F (algebraMap k F c) 0 := fun W t _ => by
    have h1 : W.1.valuation (algebraMap k F c) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 c)
    have h2 : W.1.valuation (algebraMap k F c)⁻¹ ≤ 1 := by
      rw [← map_inv₀]; exact (W.1.valuation_le_one_iff _).2 (W.2.1 c⁻¹)
    rw [map_inv₀] at h2
    have hne : W.1.valuation (algebraMap k F c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
    have h3 : 1 ≤ W.1.valuation (algebraMap k F c) := by
      by_contra h4; push Not at h4
      exact absurd h2 (not_le.2 (one_lt_inv₀ (zero_lt_iff.2 hne) |>.2 h4))
    simp only [Finsupp.coe_zero, Pi.zero_apply, zpow_zero]; exact le_antisymm h1 h3
  rw [orderAtPlace_eq hu h]; rfl

section InL

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

theorem inRiemannRoch_iff_le_orderAtPlace (D : HDiv k F) {f : F} (hf : f ≠ 0) :
    InL D f ↔ ∀ V, -(D V) ≤ OrderAtPlace V f := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hu V
    exact (valuation_le_zpow_iff_le_orderAtPlace hd hu hf ht _).1 (h V t ht)
  · intro h V t ht
    exact (valuation_le_zpow_iff_le_orderAtPlace hd hu hf ht _).2 (h V)

end InL

theorem inRiemannRoch_zero (D : HDiv k F) : InL D (0 : F) := fun V t ht => by simp

theorem inRiemannRoch_add {D : HDiv k F} {f g : F} (hf : InL D f) (hg : InL D g) :
    InL D (f + g) :=
  fun V t ht => (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))

theorem placeOrd_inL_smul {D : HDiv k F} (c : k) {f : F} (hf : InL D f) : InL D (c • f) :=
  fun V t ht => by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hf V t ht)

theorem inRiemannRoch_mono {D D' : HDiv k F} (hle : D ≤ D') {f : F} (hf : InL D f) : InL D' f :=
  fun V t ht => (hf V t ht).trans ((valuation_unif_zpow_le_iff₄ ht _ _).2 (by have := hle V; omega))

def RiemannRochSubspace (D : HDiv k F) : Submodule k F where
  carrier := {f | InL D f}
  zero_mem' := inRiemannRoch_zero D
  add_mem' := inRiemannRoch_add
  smul_mem' := placeOrd_inL_smul

theorem riemannRochSpace_eq_riemannRochSubspace (D : HDiv k F) : LSp D = RiemannRochSubspace D := by
  unfold LSp
  exact Submodule.span_eq (RiemannRochSubspace D)

theorem mem_riemannRochSpace_iff₂ (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  rw [riemannRochSpace_eq_riemannRochSubspace]; rfl

theorem isGenus_unique₇ {g g' : ℤ} (h : IsGenus k F g) (h' : IsGenus k F g') : g = g' := by
  obtain ⟨D, hD⟩ := h.2
  obtain ⟨D', hD'⟩ := h'.2
  have a := (h.1 D').2
  have b := (h'.1 D).2
  omega

end G
end PadicSections
