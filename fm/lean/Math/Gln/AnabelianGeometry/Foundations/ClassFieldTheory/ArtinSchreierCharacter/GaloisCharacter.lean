import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem artinSchreierChar_root {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] (z : F)
    (hz : z ^ p = z) : ∃ n : ZMod p, z = ZMod.castHom (dvd_refl p) F n := by
  have hq := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hq
  have hp1 : 1 < p := hp.out.one_lt
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp1
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p)
    rw [Polynomial.degree_X_pow, Polynomial.degree_X]
    exact_mod_cast hp1
  have hsplit := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hq, hdeg, Finset.card_val, Finset.card_univ, ZMod.card])
  have h := congrArg (fun Q => eval z (Q.map (ZMod.castHom (dvd_refl p) F))) hsplit
  simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_pow, eval_multiset_prod, Multiset.map_map,
    eval_sub, eval_X, eval_C, eval_pow, hz, sub_self] at h
  obtain ⟨b, -, hb0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  exact ⟨b, sub_eq_zero.1 hb0⟩

section
variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem artinSchreierChar_cast_inj {a b : ZMod p}
    (h : ZMod.castHom (dvd_refl p) (HE.Cl K) a = ZMod.castHom (dvd_refl p) (HE.Cl K) b) : a = b :=
  (ZMod.castHom (dvd_refl p) (HE.Cl K)).injective h

theorem artinSchreierChar_fix (g : HE.GK K) (n : ZMod p) :
    g (ZMod.castHom (dvd_refl p) (HE.Cl K) n) = ZMod.castHom (dvd_refl p) (HE.Cl K) n := by
  rw [← ZMod.natCast_zmod_val n, map_natCast, map_natCast]

theorem artinSchreierChar_ex (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K) :
    ∃ n : ZMod p, g y = y + ZMod.castHom (dvd_refl p) (HE.Cl K) n := by
  obtain ⟨n, hn⟩ := artinSchreierChar_root p (g y - y) (by
    rw [sub_pow_char, ← map_pow]
    have h1 : y ^ p = y + algebraMap K (HE.Cl K) φ := by rw [← hy]; ring
    rw [h1, map_add, AlgEquiv.commutes]
    ring)
  exact ⟨n, by rw [← hn]; ring⟩

def artinSchreierShift (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K) : ZMod p :=
  (artinSchreierChar_ex p φ y hy g).choose

theorem artinSchreierShift_spec (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K) :
    g y = y + ZMod.castHom (dvd_refl p) (HE.Cl K) (artinSchreierShift p φ y hy g) :=
  (artinSchreierChar_ex p φ y hy g).choose_spec

theorem artinSchreierShift_eq (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K)
    (n : ZMod p) (h : g y = y + ZMod.castHom (dvd_refl p) (HE.Cl K) n) : artinSchreierShift p φ y hy g = n := by
  apply artinSchreierChar_cast_inj p (K := K)
  have := artinSchreierShift_spec p φ y hy g
  rw [h] at this
  exact (add_left_cancel this).symm

theorem artinSchreierShift_mul (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g h : HE.GK K) :
    artinSchreierShift p φ y hy (g * h) = artinSchreierShift p φ y hy g + artinSchreierShift p φ y hy h := by
  apply artinSchreierShift_eq
  rw [AlgEquiv.mul_apply, artinSchreierShift_spec p φ y hy h, map_add, artinSchreierChar_fix, artinSchreierShift_spec p φ y hy g,
    map_add]
  ring

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem pow_mod_eq_pow_of_pow_eq_one₃ {R : Type} [Monoid R] (ζ : R) (hζ : ζ ^ p = 1) (m : ℕ) : ζ ^ (m % p) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ, one_pow, mul_one]

def artinSchreierChar {R : Type} [CommMonoid R] (φ : K) (y : HE.Cl K) (hy : y ^ p - y = algebraMap K (HE.Cl K) φ)
    (ζ : Rˣ) (hζ : ζ ^ p = 1) : HE.GK K →* Rˣ where
  toFun g := ζ ^ (artinSchreierShift p φ y hy g).val
  map_one' := by
    rw [artinSchreierShift_eq p φ y hy 1 0 (by simp), ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [artinSchreierShift_mul, ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one₃ p ζ hζ, pow_add]

variable {p}

theorem artinSchreierChar_ap {R : Type} [CommMonoid R] {φ : K} {y : HE.Cl K} {hy : y ^ p - y = algebraMap K (HE.Cl K) φ}
    {ζ : Rˣ} {hζ : ζ ^ p = 1} (g : HE.GK K) (m : ℕ) (h : g y = y + m) : artinSchreierChar p φ y hy ζ hζ g = ζ ^ m := by
  show ζ ^ (artinSchreierShift p φ y hy g).val = _
  rw [artinSchreierShift_eq p φ y hy g (m : ZMod p) (by rw [map_natCast]; exact h), ZMod.val_natCast,
    pow_mod_eq_pow_of_pow_eq_one₃ p ζ hζ]

theorem artinSchreierChar_open {R : Type} [CommMonoid R] {φ : K} {y : HE.Cl K} {hy : y ^ p - y = algebraMap K (HE.Cl K) φ}
    {ζ : Rˣ} {hζ : ζ ^ p = 1} :
    IsOpen (((artinSchreierChar p φ y hy ζ hζ).ker : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  have : FiniteDimensional K (IntermediateField.adjoin K ({y} : Set (HE.Cl K))) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  refine Subgroup.isOpen_mono ?_
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K ({y} : Set (HE.Cl K))))
  intro g hg
  rw [MonoidHom.mem_ker]
  have hgy : g y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg y
    (IntermediateField.mem_adjoin_simple_self K y)
  rw [artinSchreierChar_ap g 0 (by rw [hgy, Nat.cast_zero, add_zero]), pow_zero]

omit [Fact p.Prime] [CharP (HE.Cl K) p] in
theorem artinSchreierChar_int (hp2 : 2 ≤ p) {φ : K} {y : HE.Cl K} (hy : y ^ p - y = algebraMap K (HE.Cl K) φ)
    (w : ValuationSubring (HE.Cl K)) (hφ : algebraMap K (HE.Cl K) φ ∈ w) : y ∈ w := by
  by_contra hyw
  rw [← ValuationSubring.valuation_le_one_iff, not_le] at hyw
  have h1 : w.valuation y < w.valuation (y ^ p) := by
    rw [show p = (p - 1) + 1 by omega, pow_succ, map_mul]
    have : 1 < w.valuation (y ^ (p - 1)) := by
      rw [map_pow]; exact one_lt_pow₀ hyw (by omega)
    calc w.valuation y = 1 * w.valuation y := (one_mul _).symm
      _ < w.valuation (y ^ (p - 1)) * w.valuation y :=
        mul_lt_mul_of_pos_right this (lt_trans zero_lt_one hyw)
  have h2 : w.valuation (y ^ p - y) = w.valuation (y ^ p) := Valuation.map_sub_eq_of_lt_left _ h1
  rw [hy] at h2
  have h3 := (ValuationSubring.valuation_le_one_iff w _).2 hφ
  rw [h2] at h3
  exact absurd (lt_of_lt_of_le (lt_trans hyw h1) h3) (lt_irrefl 1)

theorem artinSchreierChar_inert {R : Type} [CommMonoid R] {φ : K} {y : HE.Cl K} {hy : y ^ p - y = algebraMap K (HE.Cl K) φ}
    {ζ : Rˣ} {hζ : ζ ^ p = 1} (w : ValuationSubring (HE.Cl K)) (hyw : y ∈ w) (i : HE.GK K)
    (hi : HE.InertAt i w) : artinSchreierChar p φ y hy ζ hζ i = 1 := by
  have hs := artinSchreierShift_spec p φ y hy i
  set n := artinSchreierShift p φ y hy i with hn
  have hlt := hi.2 y hyw
  rw [hs, add_sub_cancel_left] at hlt
  by_cases h0 : n = 0
  · show ζ ^ n.val = 1
    rw [h0, ZMod.val_zero, pow_zero]
  · exfalso
    have hmul : ZMod.castHom (dvd_refl p) (HE.Cl K) n * ZMod.castHom (dvd_refl p) (HE.Cl K) n⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    have hle : w.valuation (ZMod.castHom (dvd_refl p) (HE.Cl K) n⁻¹) ≤ 1 := by
      rw [← ZMod.natCast_zmod_val n⁻¹, map_natCast]
      exact (ValuationSubring.valuation_le_one_iff w _).2 (natCast_mem w _)
    have := congrArg w.valuation hmul
    rw [map_mul, map_one] at this
    have hlt2 : w.valuation (ZMod.castHom (dvd_refl p) (HE.Cl K) n) *
        w.valuation (ZMod.castHom (dvd_refl p) (HE.Cl K) n⁻¹) < 1 :=
      calc _ ≤ w.valuation (ZMod.castHom (dvd_refl p) (HE.Cl K) n) * 1 := by gcongr
        _ = _ := mul_one _
        _ < 1 := hlt
    rw [this] at hlt2
    exact lt_irrefl 1 hlt2

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
