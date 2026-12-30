import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace CompositePlace
variable {K E : Type} [Field K] [Field E] [Algebra K E] (V : ValuationSubring E) (hK : ∀ c : K, algebraMap K E c ∈ V)
include hK
theorem cle (c : K) : V.valuation (algebraMap K E c) ≤ 1 := (V.valuation_le_one_iff _).2 (hK c)
theorem cunit {c : K} (hc : c ≠ 0) : V.valuation (algebraMap K E c) = 1 := by
  refine le_antisymm (cle V hK c) ?_
  by_contra hlt; rw [not_le] at hlt
  have h1 : V.valuation (algebraMap K E c) * V.valuation (algebraMap K E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h2 := cle V hK c⁻¹
  have : V.valuation (algebraMap K E c) * V.valuation (algebraMap K E c⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h1] at this; exact lt_irrefl _ this
theorem val_uniq {x : E} {a b : K} (ha : V.valuation (x - algebraMap K E a) < 1) (hb : V.valuation (x - algebraMap K E b) < 1) : a = b := by
  by_contra hab
  have h1 := cunit V hK (sub_ne_zero.2 hab)
  have : algebraMap K E (a - b) = (x - algebraMap K E b) - (x - algebraMap K E a) := by rw [map_sub]; ring
  rw [this] at h1
  have := lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hb ha)
  rw [h1] at this; exact lt_irrefl _ this
omit hK in
theorem val_add {x y : E} {a b : E} (ha : V.valuation (x - a) < 1) (hb : V.valuation (y - b) < 1) : V.valuation ((x + y) - (a + b)) < 1 := by
  have : (x + y) - (a + b) = (x - a) + (y - b) := by ring
  rw [this]; exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ha hb)
omit hK in
theorem val_mul {x y : E} {a b : E} (haV : V.valuation a ≤ 1) (hbV : V.valuation b ≤ 1) (ha : V.valuation (x - a) < 1) (hb : V.valuation (y - b) < 1) :
    V.valuation (x * y - a * b) < 1 := by
  have hy : V.valuation y ≤ 1 := by
    have : y = (y - b) + b := by ring
    rw [this]; exact le_trans (V.valuation.map_add _ _) (max_le hb.le hbV)
  have e : x * y - a * b = (x - a) * y + a * (y - b) := by ring
  rw [e]
  refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) ha
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' haV) hb
end CompositePlace

namespace CompositePlace
open PadicSections.B
open ArtinSchreierPicard (Val)
theorem val_inv {K E : Type} [Field K] [Field E] [Algebra K E] (V : ValuationSubring E) (hK : ∀ c : K, algebraMap K E c ∈ V)
    {x : E} {a : K} (ha0 : a ≠ 0) (h : V.valuation (x - algebraMap K E a) < 1) : V.valuation (x⁻¹ - algebraMap K E a⁻¹) < 1 := by
  have hu := cunit V hK ha0
  have hx : V.valuation x = 1 := by
    have e : x = algebraMap K E a + (x - algebraMap K E a) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hu]; exact h), hu]
  have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hx; exact zero_ne_one hx
  have ha0' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha0
  have e : x⁻¹ - algebraMap K E a⁻¹ = -(x - algebraMap K E a) * x⁻¹ * (algebraMap K E a)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hx, hu, inv_one, mul_one, mul_one]; exact h
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem val_iff (R : HPlace K L) (f : L) (a : K) : Val R f a ↔ R.1.valuation (f - algebraMap K L a) < 1 := Iff.rfl
theorem val_const (R : HPlace K L) (a : K) : Val R (algebraMap K L a) a := by
  rw [val_iff, sub_self, map_zero]; exact zero_lt_one
def sub (U : ValuationSubring K) (R : HPlace K L)
    (hval : ∀ f ∈ R.1, ∃ a, Val R f a) :
    ValuationSubring F' where
  carrier := {z | ∃ a ∈ U, Val R (algebraMap F' L z) a}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_mem ha hb, ?_⟩
    rw [val_iff, map_mul, map_mul]
    exact val_mul R.1 (cle R.1 R.2.1 a) (cle R.1 R.2.1 b) hx hy
  one_mem' := ⟨1, U.one_mem, by rw [map_one, val_iff, map_one, sub_self, map_zero]; exact zero_lt_one⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [val_iff, map_add, map_add]; exact val_add R.1 hx hy
  zero_mem' := ⟨0, U.zero_mem, by rw [map_zero, val_iff, map_zero, sub_self, map_zero]; exact zero_lt_one⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    refine ⟨-a, neg_mem ha, ?_⟩
    rw [val_iff, map_neg, map_neg, show -algebraMap F' L x - -algebraMap K L a = -(algebraMap F' L x - algebraMap K L a) by ring,
      Valuation.map_neg]; exact hx
  mem_or_inv_mem' := by
    intro z
    show (∃ a ∈ U, Val R (algebraMap F' L z) a) ∨ (∃ a ∈ U, Val R (algebraMap F' L z⁻¹) a)
    by_cases hz : algebraMap F' L z ∈ R.1
    · obtain ⟨a, ha⟩ := hval _ hz
      by_cases haU : a ∈ U
      · exact Or.inl ⟨a, haU, ha⟩
      · have hi : a⁻¹ ∈ U := (U.mem_or_inv_mem a).resolve_left haU
        have ha0 : a ≠ 0 := fun h => haU (h ▸ U.zero_mem)
        refine Or.inr ⟨a⁻¹, hi, ?_⟩
        rw [val_iff, map_inv₀]; exact val_inv R.1 R.2.1 ha0 ha
    · refine Or.inr ⟨0, U.zero_mem, ?_⟩
      have h1 : 1 < R.1.valuation (algebraMap F' L z) := by
        rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hz
      rw [val_iff, map_zero, sub_zero, map_inv₀, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
end CompositePlace

namespace CompositePlace
open PadicSections.B
open ArtinSchreierPicard (Val)
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
variable (U : ValuationSubring K) (R : HPlace K L) (hval : ∀ f ∈ R.1, ∃ a, Val R f a)
theorem sub_mem_iff (z : F') : z ∈ sub U R hval ↔ ∃ a ∈ U, Val R (algebraMap F' L z) a := Iff.rfl
theorem sub_const (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (hU : ∀ c : k, algebraMap k K c ∈ U)
    (c : k) : algebraMap k F' c ∈ sub U R hval := ⟨_, hU c, by rw [hc]; exact val_const R _⟩
theorem sub_ne_top (hF : IsFunField k F') (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c))
    (hU : ∀ c : k, algebraMap k K c ∈ U) (hres : ∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1) : sub (F' := F') U R hval ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hxm : x ∈ sub U R hval := htop ▸ ValuationSubring.mem_top x
  obtain ⟨a, haU, hxa⟩ := hxm
  obtain ⟨c, hac⟩ := hres a haU
  set y := x - algebraMap k F' c with hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hx; rw [sub_eq_zero] at h0; rw [h0]; exact isAlgebraic_algebraMap c
  have hym : y⁻¹ ∈ sub U R hval := htop ▸ ValuationSubring.mem_top _
  obtain ⟨b, hbU, hyb⟩ := hym
  have hyv : Val R (algebraMap F' L y) (a - algebraMap k K c) := by
    rw [val_iff, hy, RingHom.map_sub (algebraMap F' L), hc, RingHom.map_sub (algebraMap K L), show algebraMap F' L x - algebraMap K L (algebraMap k K c) - (algebraMap K L a - algebraMap K L (algebraMap k K c))
      = algebraMap F' L x - algebraMap K L a by ring]; exact hxa
  have hm := val_mul R.1 (cle R.1 R.2.1 _) (cle R.1 R.2.1 b) hyv hyb
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one] at hm
  have h1 : (a - algebraMap k K c) * b = 1 :=
    val_uniq R.1 R.2.1 (x := (1 : L)) hm (by rw [map_one, sub_self, map_zero]; exact zero_lt_one)
  have : U.valuation ((a - algebraMap k K c) * b) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' ((U.valuation_le_one_iff b).2 hbU)) hac
  rw [h1, map_one] at this; exact lt_irrefl _ this
end CompositePlace

namespace CompositePlace
open PadicSections.B
open ArtinSchreierPicard (Val)
theorem lt_one_iff {E : Type} [Field E] (A : ValuationSubring E) {z : E} (hz : z ≠ 0) : A.valuation z < 1 ↔ z⁻¹ ∉ A := by
  rw [← A.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : A.valuation z ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hz
  constructor
  · intro h; exact one_lt_inv₀ (zero_lt_iff.2 h0) |>.2 h
  · intro h; exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 h
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem unit_clash (U : ValuationSubring K) (R : HPlace K L) {x y : L} {a b : K} (hbU : b ∈ U) (haU : U.valuation a < 1)
    (hx : Val R x a) (hy : Val R y b) (hxy : x * y = 1) : False := by
  have hm := val_mul R.1 (cle R.1 R.2.1 a) (cle R.1 R.2.1 b) hx hy
  rw [hxy, ← map_mul] at hm
  have h1 : a * b = 1 := val_uniq R.1 R.2.1 (x := (1 : L)) hm (by rw [map_one, sub_self, map_zero]; exact zero_lt_one)
  have : U.valuation (a * b) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' ((U.valuation_le_one_iff b).2 hbU)) haU
  rw [h1, map_one] at this; exact lt_irrefl _ this
theorem cm_max (U : ValuationSubring K) (R : HPlace K L) (P : HPlace k F') (h : IsCompositePlace U R P) (z : F') :
    P.1.valuation z < 1 ↔ ∃ a, Val R (algebraMap F' L z) a ∧ U.valuation a < 1 := by
  by_cases hz : z = 0
  · subst hz; refine ⟨fun _ => ⟨0, by rw [map_zero, val_iff, map_zero, sub_zero, map_zero]; exact zero_lt_one, by rw [map_zero]; exact zero_lt_one⟩,
      fun _ => by rw [map_zero]; exact zero_lt_one⟩
  have hz' : algebraMap F' L z ≠ 0 := (map_ne_zero _).2 hz
  rw [lt_one_iff P.1 hz]
  constructor
  · intro hn
    have hzP : z ∈ P.1 := by
      have := P.1.mem_or_inv_mem z; tauto
    obtain ⟨a, haU, ha⟩ := (h z).1 hzP
    refine ⟨a, ha, ?_⟩
    by_contra hge
    have hv1 : U.valuation a = 1 := le_antisymm ((U.valuation_le_one_iff a).2 haU) (not_lt.1 hge)
    have ha0 : a ≠ 0 := by intro h0; rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hai : a⁻¹ ∈ U := by rw [← U.valuation_le_one_iff, map_inv₀, hv1, inv_one]
    apply hn; refine (h _).2 ⟨a⁻¹, hai, ?_⟩
    rw [val_iff, map_inv₀]; exact val_inv R.1 R.2.1 ha0 ha
  · rintro ⟨a, ha, haU⟩ hzi
    obtain ⟨b, hbU, hb⟩ := (h _).1 hzi
    rw [map_inv₀] at hb
    exact unit_clash U R hbU haU ha hb (mul_inv_cancel₀ hz')
end CompositePlace

namespace CompositePlace
open PadicSections.B
open ArtinSchreierPicard (Val)
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
theorem existsUnique_isCompositePlace [IsAlgClosed K] (hL : IsFunField K L) (hF : IsFunField k F')
    (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (U : ValuationSubring K)
    (hU : ∀ c : k, algebraMap k K c ∈ U) (hres : ∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1) (R : HPlace K L) :
    ∃! P : HPlace k F', IsCompositePlace U R P := by
  have hval : ∀ f ∈ R.1, ∃ a, Val R f a := fun f hf => ZeroSetFiniteness.val_ex hL R hf
  refine ⟨⟨sub U R hval, sub_const U R hval hc hU, sub_ne_top U R hval hF hc hU hres⟩, fun z => Iff.rfl, ?_⟩
  intro P hP
  apply Subtype.ext
  ext z
  exact (hP z).trans (sub_mem_iff U R hval z).symm
end CompositePlace
end PadicSections.G.LocalCurveModels
