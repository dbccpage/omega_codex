import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.CompositePlace
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
namespace ResidueRingHomRoots
variable {K k : Type} [Field K] [Field k] (U : ValuationSubring K) (res : U →+* k)
  (hres : ∀ a : U, res a = 0 ↔ U.valuation (a : K) < 1)
include hres
theorem div_lin {b : K} (hb : b ∈ U) (G : Polynomial U) (H : Polynomial K)
    (hGH : G.map (algebraMap U K) = (1 - C b * X) * H) : ∀ i, H.coeff i ∈ U := by
  intro i
  induction i with
  | zero =>
    have := congrArg (fun p => p.coeff 0) hGH
    simp only [coeff_map, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero] at this
    rw [← this]; exact (G.coeff 0).2
  | succ n ih =>
    have := congrArg (fun p => p.coeff (n + 1)) hGH
    simp only [coeff_map, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul] at this
    have e : H.coeff (n + 1) = (algebraMap U K) (G.coeff (n + 1)) + b * H.coeff n := by rw [this]; ring
    rw [e]; exact add_mem (G.coeff (n + 1)).2 (mul_mem hb ih)

theorem roots_disc [IsAlgClosed K] (n : ℕ) : ∀ G : Polynomial U, (G.map (algebraMap U K)).natDegree = n → G.map res ≠ 0 →
    (G.map res).rootMultiplicity 0 = ((G.map (algebraMap U K)).roots.filter (fun α => U.valuation α < 1)).card := by
  have hinj : Function.Injective (algebraMap U K) := Subtype.val_injective
  induction n with
  | zero =>
    intro G hd hG
    have hd' : G.natDegree = 0 := by rwa [natDegree_map_eq_of_injective hinj] at hd
    rw [eq_C_of_natDegree_eq_zero hd', Polynomial.map_C, Polynomial.map_C, roots_C, rootMultiplicity_C]
    rfl
  | succ n ih =>
    intro G hd hG
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (G.map (algebraMap U K)) (by
      rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hd; omega), hd]; exact_mod_cast Nat.succ_ne_zero n)
    have hGK0 : G.map (algebraMap U K) ≠ 0 := fun h => by rw [h, natDegree_zero] at hd; omega
    by_cases hv : U.valuation α ≤ 1
    · set a : U := ⟨α, (U.valuation_le_one_iff α).1 hv⟩ with ha
      have hroot : IsRoot G a := by
        apply hinj; rw [map_zero, ← hα.eq_zero, eval_map, show α = algebraMap U K a from rfl, eval₂_at_apply]
      set G1 := G /ₘ (X - C a)
      have hG1 : (X - C a) * G1 = G := mul_divByMonic_eq_iff_isRoot.2 hroot
      have hK : G.map (algebraMap U K) = (X - C α) * G1.map (algebraMap U K) := by
        conv_lhs => rw [← hG1]
        rw [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_C]; rfl
      have hk : G.map res = (X - C (res a)) * G1.map res := by
        conv_lhs => rw [← hG1]
        rw [Polynomial.map_mul, Polynomial.map_sub, map_X, Polynomial.map_C]
      have hG1k : G1.map res ≠ 0 := fun h => hG (by rw [hk, h, mul_zero])
      have hG1K : G1.map (algebraMap U K) ≠ 0 := fun h => hGK0 (by rw [hK, h, mul_zero])
      have hd1 : (G1.map (algebraMap U K)).natDegree = n := by
        have := congrArg natDegree hK
        rw [natDegree_mul (X_sub_C_ne_zero α) hG1K, natDegree_X_sub_C, hd] at this; omega
      rw [hk, rootMultiplicity_mul (by rw [← hk]; exact hG), rootMultiplicity_X_sub_C, ih G1 hd1 hG1k, hK,
        roots_mul (by rw [← hK]; exact hGK0), roots_X_sub_C, Multiset.filter_add, Multiset.card_add]
      rw [Multiset.filter_singleton]
      by_cases h0 : U.valuation α < 1
      · rw [if_pos h0, if_pos ((hres a).2 h0).symm, Multiset.card_singleton]
      · rw [if_neg h0, if_neg (fun h => h0 ((hres a).1 h.symm))]; rfl
    · rw [not_le] at hv
      have hα0 : α ≠ 0 := by intro h; rw [h, map_zero] at hv; exact not_lt.2 zero_le hv
      set Q := G.map (algebraMap U K) /ₘ (X - C α)
      have hQ : (X - C α) * Q = G.map (algebraMap U K) := mul_divByMonic_eq_iff_isRoot.2 hα
      have hβ : U.valuation α⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
      have hβU : α⁻¹ ∈ U := (U.valuation_le_one_iff _).1 hβ.le
      set H := C (-α) * Q
      have hGH : G.map (algebraMap U K) = (1 - C α⁻¹ * X) * H := by
        rw [← hQ]
        have h1 : C α⁻¹ * C α = (1 : Polynomial K) := by rw [← C_mul, inv_mul_cancel₀ hα0, C_1]
        simp only [H, C_neg]
        linear_combination (-(X * Q)) * h1
      have hHU := div_lin U res hres hβU G H hGH
      set HU : Polynomial U := H.toSubring U.toSubring (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx; exact hHU i)
      have hHUK : HU.map (algebraMap U K) = H := Polynomial.map_toSubring _ _ _
      have hGU : G = (1 - C ⟨α⁻¹, hβU⟩ * X) * HU := by
        apply map_injective _ hinj
        rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, map_X, hHUK, hGH]; rfl
      have hr0 : res ⟨α⁻¹, hβU⟩ = 0 := (hres _).2 hβ
      have hk : G.map res = HU.map res := by
        conv_lhs => rw [hGU]
        rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, map_X, hr0, C_0, zero_mul,
          sub_zero, one_mul]
      have hQ0 : Q ≠ 0 := fun h => hGK0 (by rw [← hQ, h, mul_zero])
      have hd1 : (HU.map (algebraMap U K)).natDegree = n := by
        rw [hHUK]
        have := congrArg natDegree hQ
        rw [natDegree_mul (X_sub_C_ne_zero α) hQ0, natDegree_X_sub_C, hd] at this
        simp only [H]; rw [natDegree_C_mul (neg_ne_zero.2 hα0)]; omega
      have e1 : H.roots = Q.roots := roots_C_mul _ (neg_ne_zero.2 hα0)
      have e2 : (G.map (algebraMap U K)).roots = α ::ₘ Q.roots := by
        rw [← hQ, roots_mul (by rw [hQ]; exact hGK0), roots_X_sub_C, Multiset.singleton_add]
      rw [hk, ih HU hd1 (by rw [← hk]; exact hG), hHUK, e1, e2, Multiset.filter_cons_of_neg (p := fun α => U.valuation α < 1) _ (not_lt.2 hv.le)]
end ResidueRingHomRoots

namespace ResidueRingHomRoots
variable {K k : Type} [Field K] [Field k] [Algebra k K] (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U)
  (hex : ∀ a ∈ U, ∃ c : k, U.valuation (a - algebraMap k K c) < 1)
def rs (a : U) : k := Classical.choose (hex a a.2)
theorem valuation_sub_rs_lt_one (a : U) : U.valuation ((a : K) - algebraMap k K (rs U hex a)) < 1 := Classical.choose_spec (hex a a.2)
include hU
theorem rs_eq_of_valuation_lt_one {a : U} {c : k} (h : U.valuation ((a : K) - algebraMap k K c) < 1) : rs U hex a = c :=
  CompositePlace.val_uniq U hU (valuation_sub_rs_lt_one U hex a) h
def rsHom : U →+* k where
  toFun := rs U hex
  map_one' := rs_eq_of_valuation_lt_one U hU hex (by rw [map_one, OneMemClass.coe_one, sub_self, map_zero]; exact zero_lt_one)
  map_mul' a b := rs_eq_of_valuation_lt_one U hU hex (by
    rw [map_mul, MulMemClass.coe_mul]
    exact CompositePlace.val_mul U (CompositePlace.cle U hU _) (CompositePlace.cle U hU _) (valuation_sub_rs_lt_one U hex a) (valuation_sub_rs_lt_one U hex b))
  map_zero' := rs_eq_of_valuation_lt_one U hU hex (by rw [map_zero, ZeroMemClass.coe_zero, sub_self, map_zero]; exact zero_lt_one)
  map_add' a b := rs_eq_of_valuation_lt_one U hU hex (by
    rw [map_add, AddMemClass.coe_add]; exact CompositePlace.val_add U (valuation_sub_rs_lt_one U hex a) (valuation_sub_rs_lt_one U hex b))
theorem rsHom_apply (a : U) : rsHom U hU hex a = rs U hex a := rfl
theorem rsHom_const (c : k) : rsHom U hU hex ⟨algebraMap k K c, hU c⟩ = c :=
  rs_eq_of_valuation_lt_one U hU hex (by rw [sub_self, map_zero]; exact zero_lt_one)
theorem rsHom_zero_iff (a : U) : rsHom U hU hex a = 0 ↔ U.valuation (a : K) < 1 := by
  constructor
  · intro h; have := valuation_sub_rs_lt_one U hex a; rw [← rsHom_apply U hU hex, h, map_zero, sub_zero] at this; exact this
  · intro h; exact rs_eq_of_valuation_lt_one U hU hex (by rw [map_zero, sub_zero]; exact h)
end ResidueRingHomRoots
end PadicSections.G.LocalCurveModels
