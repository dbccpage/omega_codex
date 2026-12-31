import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

namespace PadicSections
namespace G

open B

theorem isIntegral_of_comp_eq_algebraMap {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]
    [Algebra S A] (φ : R →+* S) (hφ : (algebraMap S A).comp φ = algebraMap R A) {x : A}
    (hx : IsIntegral R x) : IsIntegral S x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map φ, hp.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ]; exact hpx

theorem mem_valuationSubring_of_isIntegral₁₂ {A : Type} [CommRing A] {E : Type} [Field E] [Algebra A E]
    (W : ValuationSubring E) (φ : A →+* W) (hφ : (algebraMap W E).comp φ = algebraMap A E) {x : E}
    (hx : IsIntegral A x) : x ∈ W := by
  have h := isIntegral_of_comp_eq_algebraMap φ hφ hx
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := E)).1 h
  rw [← hy]; exact y.2

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem valuationSubring_eq_top_of_integral [Algebra.IsIntegral F E] (W : ValuationSubring E)
    (h : ∀ a : F, algebraMap F E a ∈ W) : W = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  exact mem_valuationSubring_of_isIntegral₁₂ W ((algebraMap F E).codRestrict W.toSubring h) (by ext; rfl)
    (Algebra.IsIntegral.isIntegral y)

def PlaceUnderOfIntegral [Algebra.IsIntegral F E] (Q : HPlace k E) : HPlace k F :=
  ⟨Q.1.comap (algebraMap F E), fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact Q.2.1 c,
   fun h => Q.2.2 (valuationSubring_eq_top_of_integral Q.1 fun a => by
      have : a ∈ Q.1.comap (algebraMap F E) := h ▸ trivial
      exact ValuationSubring.mem_comap.1 this)⟩

theorem mem_placeUnder_iff [Algebra.IsIntegral F E] (Q : HPlace k E) (a : F) :
    a ∈ (PlaceUnderOfIntegral (F := F) Q).1 ↔ algebraMap F E a ∈ Q.1 :=
  ValuationSubring.mem_comap

abbrev PlaceRingAlgebra (P : HPlace k F) : Algebra P.1 E :=
  ((algebraMap F E).comp (algebraMap P.1 F)).toAlgebra

def IsIntegralAtPlace (P : HPlace k F) (x : E) : Prop :=
  letI := PlaceRingAlgebra (E := E) P; IsIntegral P.1 x

theorem mem_place_above_of_isIntegralAtPlace [Algebra.IsIntegral F E] {P : HPlace k F} {x : E}
    (hx : IsIntegralAtPlace P x) (Q : HPlace k E) (hQ : PlaceUnderOfIntegral Q = P) : x ∈ Q.1 := by
  letI := PlaceRingAlgebra (E := E) P
  refine mem_valuationSubring_of_isIntegral₁₂ Q.1
    ((algebraMap F E).comp (algebraMap P.1 F) |>.codRestrict Q.1.toSubring fun a => ?_)
    (by ext; rfl) hx
  have : (a : F) ∈ (PlaceUnderOfIntegral (F := F) Q).1 := by rw [hQ]; exact a.2
  exact (mem_placeUnder_iff Q (a : F)).1 this

section Over

variable (hd : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
  (hu : ∀ V : HPlace k F, ∃ t, IsUnif V t)
include hd hu

theorem eq_place_or_eq_top_of_le (P : HPlace k F) (W : ValuationSubring F) (hle : P.1 ≤ W) :
    W = P.1 ∨ W = ⊤ := by
  by_cases h : ∃ a ∈ W, a ∉ P.1
  · right
    obtain ⟨a, haW, haP⟩ := h
    have ha0 : a ≠ 0 := fun h0 => haP (h0 ▸ P.1.zero_mem)
    have hao : OrderAtPlace P a < 0 := by
      by_contra hc; exact haP ((mem_place_iff_orderAtPlace_nonneg hd hu ha0 P).2 (by omega))
    obtain ⟨t, ht⟩ := hu P
    have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero P ht (by rw [h0, map_zero])
    have hto : OrderAtPlace P t = 1 :=
      zpow_right_injective₀ (valuation_uniformizer_pos ht) (ne_of_lt ht.1)
        ((valuation_eq_zpow_orderAtPlace hd hu ht0 ht).symm.trans (zpow_one _).symm)
    have hti : t⁻¹ ∈ W := by
      have he : t⁻¹ = a * (a⁻¹ * t⁻¹) := by field_simp
      rw [he]
      refine W.mul_mem _ _ haW (hle ?_)
      rw [mem_place_iff_orderAtPlace_nonneg hd hu (mul_ne_zero (inv_ne_zero ha0) (inv_ne_zero ht0)),
        orderAtPlace_mul hd hu (inv_ne_zero ha0) (inv_ne_zero ht0), orderAtPlace_inv hd hu ha0,
        orderAtPlace_inv hd hu ht0, hto]
      omega
    refine eq_top_iff.2 fun f _ => ?_
    by_cases hf : f = 0
    · rw [hf]; exact W.zero_mem
    set N := (-(OrderAtPlace P f)).toNat
    have he : f = (f * t ^ N) * (t⁻¹) ^ N := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, mul_one]
    rw [he]
    refine W.mul_mem _ _ (hle ?_) (W.pow_mem hti N)
    rw [mem_place_iff_orderAtPlace_nonneg hd hu (mul_ne_zero hf (pow_ne_zero _ ht0)),
      orderAtPlace_mul hd hu hf (pow_ne_zero _ ht0), orderAtPlace_pow hd hu ht0, hto]
    omega
  · left
    push Not at h
    exact le_antisymm (fun a ha => h a ha) hle

theorem isIntegralAtPlace_of_forall_mem_above [Algebra.IsIntegral F E] (P : HPlace k F) (x : E)
    (hx : ∀ Q : HPlace k E, PlaceUnderOfIntegral Q = P → x ∈ Q.1) : IsIntegralAtPlace P x := by
  let _ := PlaceRingAlgebra (E := E) P
  have : IsScalarTower P.1 F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hS := Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure P.1 E).toSubring)
  have hmem : x ∈ (integralClosure P.1 E).toSubring := by
    rw [hS, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hPV : P.1 ≤ V.comap (algebraMap F E) := fun a ha => by
      rw [ValuationSubring.mem_comap]
      exact hV ((integralClosure P.1 E).algebraMap_mem ⟨a, ha⟩)
    rcases eq_place_or_eq_top_of_le hd hu P _ hPV with h | h
    · have hne : V ≠ ⊤ := fun hV' => P.2.2 (by
        rw [← h]
        exact eq_top_iff.2 fun a _ => by
          rw [ValuationSubring.mem_comap, hV']; exact ValuationSubring.mem_top _)
      have hk : ∀ c : k, algebraMap k E c ∈ V := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        have : algebraMap k F c ∈ V.comap (algebraMap F E) := by rw [h]; exact P.2.1 c
        exact ValuationSubring.mem_comap.1 this
      exact hx ⟨V, hk, hne⟩ (Subtype.ext h)
    · have hVt : V = ⊤ := valuationSubring_eq_top_of_integral V (fun a => ValuationSubring.mem_comap.1
        (show a ∈ V.comap (algebraMap F E) by rw [h]; exact ValuationSubring.mem_top _))
      subst hVt
      show x ∈ (⊤ : ValuationSubring E)
      exact ValuationSubring.mem_top _
  exact hmem

end Over

end G
end PadicSections
