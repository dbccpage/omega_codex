import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.CharpolyPowers

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem eigPow : EigPow := by
  intro p _ n M e
  set s := M.charpoly.roots with hs
  have hcard : s.card = n := by
    rw [hs, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hl : s.toList.length = n := by simp [hcard]
  let d : Fin n → AutomorphyLiftingStatement.Ql p := fun i => s.toList.get (Fin.cast hl.symm i)
  have hd : Finset.univ.val.map d = s := by
    rw [Fin.univ_val_map]
    have : List.ofFn d = s.toList := by
      rw [← List.ofFn_get s.toList]
      exact (List.ofFn_congr hl.symm _)
    rw [this, Multiset.coe_toList]
  have hprod : (s.map fun z => X - C z).prod = M.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic IsAlgClosed.card_roots_eq_natDegree
  have hDc : (Matrix.diagonal d).charpoly = M.charpoly := by
    rw [Matrix.charpoly_diagonal, ← hprod, ← hd, Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have h := ArtinGaloisProofs.PolarizedExtensionReduction.charpoly_pow_congr (K := AutomorphyLiftingStatement.Ql p) hDc.symm e
  rw [h, Matrix.diagonal_pow, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  have : (Finset.univ.val.map fun i => X - C ((d ^ e) i)) =
      ((Finset.univ.val.map d).map (· ^ e)).map fun z => X - C z := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C, hd]

theorem norm_nat_one {p : ℕ} [Fact p.Prime] {e : ℕ} (he : ¬ p ∣ e) : ‖(e : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) e]
  refine (PadicAlgCl.norm_extends (p := p) (e : ℚ_[p])).trans ?_
  exact (Padic.norm_natCast_eq_one_iff).2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 he)

theorem norm_eq_one_of_norm_sub_one_lt_one₃ {p : ℕ} [Fact p.Prime] {w : AutomorphyLiftingStatement.Ql p} (hw : ‖w - 1‖ < 1) : ‖w‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := w - 1) (y := (1 : AutomorphyLiftingStatement.Ql p))
    (by rw [norm_one]; exact hw.ne)
  rw [sub_add_cancel, norm_one] at this
  rw [this]; exact max_eq_right hw.le

theorem norm_pow_sub_one_lt_one₂ {p : ℕ} [Fact p.Prime] {w : AutomorphyLiftingStatement.Ql p} (hw : ‖w - 1‖ < 1) (i : ℕ) : ‖w ^ i - 1‖ < 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : w ^ (i + 1) - 1 = w ^ i * (w - 1) + (w ^ i - 1) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ih)
    rw [norm_mul, norm_pow, norm_eq_one_of_norm_sub_one_lt_one₃ hw, one_pow, one_mul]; exact hw

theorem sum_small {p : ℕ} [Fact p.Prime] (f : ℕ → AutomorphyLiftingStatement.Ql p) (hf : ∀ i, ‖f i‖ < 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, f i‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (hf n))

theorem root_one {p : ℕ} [Fact p.Prime] {w : AutomorphyLiftingStatement.Ql p} (hw : ‖w - 1‖ < 1) {e : ℕ} (he : ¬ p ∣ e)
    (h : w ^ e = 1) : w = 1 := by
  have hs : ‖(∑ i ∈ Finset.range e, w ^ i) - e‖ < 1 := by
    have : (∑ i ∈ Finset.range e, w ^ i) - e = ∑ i ∈ Finset.range e, (w ^ i - 1) := by simp
    rw [this]; exact sum_small _ (norm_pow_sub_one_lt_one₂ hw) e
  have hne : (∑ i ∈ Finset.range e, w ^ i) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_nat_one he] at hs
    exact lt_irrefl _ hs
  have hg := geom_sum_mul w e
  rw [h, sub_self] at hg
  exact sub_eq_zero.1 ((mul_eq_zero.1 hg).resolve_left hne)

theorem eq_of_pow_eq_of_norm_sub_one_lt_one {p : ℕ} [Fact p.Prime] {x y : AutomorphyLiftingStatement.Ql p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) {e : ℕ}
    (he : ¬ p ∣ e) (h : x ^ e = y ^ e) : x = y := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := norm_eq_one_of_norm_sub_one_lt_one₃ hy; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hw : ‖x / y - 1‖ < 1 := by
    have : x / y - 1 = (x - y) / y := by field_simp
    rw [this, norm_div, norm_eq_one_of_norm_sub_one_lt_one₃ hy, div_one]
    have : x - y = (x - 1) + (1 - y) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx ?_)
    rw [norm_sub_rev]; exact hy
  have h1 : (x / y) ^ e = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hy0)]
  exact (div_eq_one_iff_eq hy0).1 (root_one hw he h1)

theorem prinInj : PrincipalUnitPowInjective := by
  intro p _ A B e he hA hB h
  ext x
  by_cases hx : ‖x - 1‖ < 1
  · have key : ∀ (M : Multiset (AutomorphyLiftingStatement.Ql p)), (∀ z ∈ M, ‖z - 1‖ < 1) →
        (M.map (· ^ e)).count (x ^ e) = M.count x := by
      intro M hM
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun z hz => ?_
      constructor
      · intro hz'; exact (eq_of_pow_eq_of_norm_sub_one_lt_one hx (hM z hz) he hz').symm ▸ rfl
      · rintro rfl; rfl
    rw [← key A hA, ← key B hB, h]
  · rw [Multiset.count_eq_zero_of_notMem (fun hm => hx (hA x hm)),
      Multiset.count_eq_zero_of_notMem (fun hm => hx (hB x hm))]

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
