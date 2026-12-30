import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.OrderArithmetic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem bOrdGlue_f0 {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) {f : F} {D : HDiv k F} (h : IsDivOf k F f D) : f ≠ 0 := by
  obtain ⟨-, hU, -, -, hI, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨V⟩ : Nonempty (HPlace k F) := inferInstance
  obtain ⟨t, ht⟩ := hU V
  intro hf
  have e := h V t ht
  rw [hf, map_zero] at e
  exact (zpow_ne_zero _ (PadicSections.V.isUnif_valuation_pos₃ ht).ne') e.symm

theorem injOn_two_mul_mod_odd_prime (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) :
    Set.InjOn (fun j => (2 * j) % l) (Finset.range l : Set ℕ) := by
  intro a ha b hb h
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hc : Nat.Coprime l 2 := (Nat.coprime_primes hl Nat.prime_two).2 hl2
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime (m := l) (c := 2) hc h) ha hb

theorem divisorMapRh_zsmul_apply {k F : Type} [Field k] [Field F] [Algebra k F] (l : ℕ) (D : HDiv k F)
    (j : ℤ) (V : HPlace k F) : divisorMapRh l (j • D) V = rhZ l (j * D V) := by
  simp [divisorMapRh, Finsupp.mapRange_apply]

theorem bOrdGlue_exp {l : ℕ} {k F E : Type} [Field k] [CharP k 2]
    [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (c : KummerCyclicCover (k := k) (F := F) l E) (t : F) (u : ℕ → F) (j : ℕ) :
    (algebraMap F E (u j) * c.y ^ j) ^ 2 • pull E (dd (k := k) t) =
      c.y ^ ((2 * j) % l) • pull E ((c.f ^ ((2 * j) / l) * u j ^ 2) • dd (k := k) t) := by
  rw [map_smul, ← algebraMap_smul E (c.f ^ ((2 * j) / l) * u j ^ 2) (pull E (dd (k := k) t)), smul_smul]
  congr 1
  have hy : c.y ^ (2 * j) = c.y ^ ((2 * j) % l) * algebraMap F E c.f ^ ((2 * j) / l) := by
    conv_lhs => rw [← Nat.mod_add_div (2 * j) l]
    rw [pow_add, pow_mul, c.pow]
  rw [mul_pow, ← pow_mul, mul_comm j 2, hy, map_mul, map_pow, map_pow]
  ring

theorem bOrd_of (hK : CartierKernelSquares) (hNz : SquareMulFormNeZero) (hDt : FormNeZeroOfDivisor) (hDec : KummerPowerBasisCoordinates)
    (hN : NewFormIffZeroComponent) (hA : RegularFormComponents) (hRi : ComponentRegularOfOrder) (hRo : OrderOfRegularComponent)
    (hSh : OrdinarityReduction) : CartierInjectiveCriterionCharTwo := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE c CE hCE t BB Df ht hD
  have hdt : dd (k := k) t ≠ 0 := hDt k F hF t _ ht
  have hdeg := c.deg
  have f0 : c.f ≠ 0 := bOrdGlue_f0 hF hD
  have hodd : Odd l := hl.odd_of_ne_two hl2
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨hOrdIff, hLw⟩ := hSh l k F E hl hl2 hF hE c BB Df hD
  rw [hOrdIff]
  have rinj := injOn_two_mul_mod_odd_prime l hl hl2
  have rlt : ∀ j < l, (fun j => (2 * j) % l) j < l := fun j _ => Nat.mod_lt _ hl.pos
  have hord : ∀ (j : ℕ) (u : F), u ≠ 0 → ∀ V : HPlace k F,
      PadicSections.V.PlaceOrder₂ V (c.f ^ ((2 * j) / l) * u ^ 2) =
        (((2 * j) / l : ℕ) : ℤ) * Df V + 2 * PadicSections.V.PlaceOrder₂ V u := by
    intro j u hu V
    rw [PadicSections.V.placeOrder_mul₂ hU hDv (pow_ne_zero _ f0) (pow_ne_zero _ hu), PadicSections.V.placeOrder_pow hU hDv f0,
      PadicSections.V.placeOrder_pow hU hDv hu, PadicSections.V.placeOrder_eq_of_isDivOf hU hD]
    push_cast; ring
  have y0 : c.y ≠ 0 := by
    intro h
    have e := c.pow
    rw [h, zero_pow hl.ne_zero] at e
    exact f0 ((map_eq_zero_iff _ (algebraMap F E).injective).1 e.symm)
  constructor
  · intro hinj j hj0 hjl
    by_contra hne
    obtain ⟨w, hwL, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hr0 : (2 * j) % l ≠ 0 := by
      intro h
      have e := rinj (Finset.mem_coe.2 (Finset.mem_range.2 hjl))
        (Finset.mem_coe.2 (Finset.mem_range.2 hl.pos)) (show (2 * j) % l = (2 * 0) % l by simpa using h)
      omega
    have hω : (algebraMap F E w * c.y ^ j) ^ 2 • pull E (dd (k := k) t) =
        c.y ^ ((2 * j) % l) • pull E ((c.f ^ ((2 * j) / l) * w ^ 2) • dd (k := k) t) :=
      bOrdGlue_exp c t (fun _ => w) j
    have hG0 : c.f ^ ((2 * j) / l) * w ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ f0) (pow_ne_zero _ hw0)
    have hhol : (algebraMap F E w * c.y ^ j) ^ 2 • pull E (dd (k := k) t) ∈ holo k E := by
      rw [hω]
      refine hRi l k F E hl hl2 hF hE c t BB Df ht hD _ (rlt j hjl) _ hG0 (fun V => ?_)
      rw [hord j w hw0 V]
      have h1 := (hLw _ w hw0).1 hwL V
      rw [Finsupp.add_apply, divisorMapRh_zsmul_apply] at h1
      exact (component_order_bound_iff l j hodd (Df V) (PadicSections.V.PlaceOrder₂ V w) (BB V)).2 (by linarith)
    have hnew : (algebraMap F E w * c.y ^ j) ^ 2 • pull E (dd (k := k) t) ∈ c.newForms := by
      rw [hω]
      exact Submodule.subset_span ⟨_, Nat.pos_of_ne_zero hr0, rlt j hjl, _, rfl⟩
    have hC : CE ((algebraMap F E w * c.y ^ j) ^ 2 • pull E (dd (k := k) t)) = 0 :=
      (hK l k F E hl hl2 hF hE hdeg CE hCE t hdt _).2 ⟨_, rfl⟩
    have hne0 := hNz l k F E hl hl2 hF hE hdeg t hdt (algebraMap F E w * c.y ^ j)
      (mul_ne_zero ((map_ne_zero _).2 hw0) (pow_ne_zero _ y0))
    exact hne0 (hinj (Submodule.mem_inf.2 ⟨hhol, hnew⟩) (zero_mem c.newHolo) (by rw [hC, map_zero]))
  · intro hOrd ω1 h1 ω2 h2 hC
    rw [← sub_eq_zero]
    have hm : ω1 - ω2 ∈ c.newHolo := sub_mem h1 h2
    have hC0 : CE (ω1 - ω2) = 0 := by rw [map_sub, hC, sub_self]
    obtain ⟨w, hw⟩ := (hK l k F E hl hl2 hF hE hdeg CE hCE t hdt _).1 hC0
    obtain ⟨u, hu⟩ := hDec l k F E hl hl2 hF hE c w
    have hcE : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
    have hF2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hsum : ω1 - ω2 = ∑ j ∈ Finset.range l,
        c.y ^ ((2 * j) % l) • pull E ((c.f ^ ((2 * j) / l) * u j ^ 2) • dd (k := k) t) := by
      rw [hw, hu, sum_pow_char, Finset.sum_smul]
      exact Finset.sum_congr rfl (fun j _ => bOrdGlue_exp c t u j)
    rw [hsum] at hm ⊢
    obtain ⟨hmH, hmN⟩ := Submodule.mem_inf.1 hm
    have hall : ∀ j < l, u j = 0 := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        have e := (hN l k F E hl hl2 hF hE c t hdt (fun j => (2 * j) % l)
          (fun j => c.f ^ ((2 * j) / l) * u j ^ 2) rlt rinj).1 hmN 0 hl.pos (by simp)
        simpa using e
      · by_contra hu0
        have hG0 : c.f ^ ((2 * j) / l) * u j ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ f0) (pow_ne_zero _ hu0)
        have hcomp := hA l k F E hl hl2 hF hE c t (fun j => (2 * j) % l)
          (fun j => c.f ^ ((2 * j) / l) * u j ^ 2) rlt rinj hmH j hj
        have hcond := hRo l k F E hl hl2 hF hE c t BB Df ht hD _ (rlt j hj) _ hG0 hcomp
        have hL : u j ∈ LSp (BB + divisorMapRh l ((j : ℤ) • Df)) := by
          refine (hLw _ _ hu0).2 (fun V => ?_)
          have h3 := hcond V
          rw [hord j (u j) hu0 V] at h3
          have h4 := (component_order_bound_iff l j hodd (Df V) (PadicSections.V.PlaceOrder₂ V (u j)) (BB V)).1 h3
          rw [Finsupp.add_apply, divisorMapRh_zsmul_apply]
          linarith
        rw [hOrd j (Nat.pos_of_ne_zero hj0) hj] at hL
        exact hu0 ((Submodule.mem_bot k).1 hL)
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [hall j (Finset.mem_range.1 hj)]
    simp

end G
end PadicSections
