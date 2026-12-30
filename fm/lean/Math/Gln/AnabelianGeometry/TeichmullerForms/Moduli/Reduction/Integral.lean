import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Lattice
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.NormalCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Series Rigidity
open WithZero hiding map
open Polynomial (X C aeval)
open scoped Polynomial

section roots
variable {R Γ ι : Type} [CommRing R] [LinearOrderedCommGroupWithZero Γ] [Fintype ι] {ν : Valuation R Γ} {M : Γ}

theorem valuation_coeff_le_pow {a : ι → R} (h : ∀ i, ν (a i) ≤ M) {j : ℕ} (hj : j < Fintype.card ι) :
    ν ((∏ i, (X - C (a i))).coeff j) ≤ M ^ (Fintype.card ι - j) := by
  simp only [sub_eq_add_neg, ← Polynomial.C_neg]
  rw [Finset.prod_X_add_C_coeff _ _ hj.le]
  refine ν.map_sum_le fun s hs => ?_
  rw [map_prod, ← Finset.card_univ, ← (Finset.mem_powersetCard.1 hs).2]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => by simpa using h i

theorem pow_add_sum_coeff_prod [Nontrivial R] (a : ι → R) (i : ι) :
    a i ^ Fintype.card ι + ∑ j ∈ .range (Fintype.card ι), (∏ i, (X - C (a i))).coeff j * a i ^ j = 0 := by
  have := congrArg (Polynomial.eval (a i)) (Polynomial.monic_prod_X_sub_C a .univ).as_sum
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at this
  simpa [Polynomial.eval_finsetSum] using this.symm

theorem valuation_root_le {d : ℕ} {a : R} {c : ℕ → R} (e : a ^ d + ∑ j ∈ .range d, c j * a ^ j = 0)
    (h : ∀ j < d, ν (c j) ≤ M ^ (d - j)) : ν a ≤ M := not_lt.1 fun H => by
  refine (ν.map_sum_lt (s := .range d) (f := fun j => c j * a ^ j) (pow_ne_zero d H.ne_zero) fun j hj => ?_).ne ?_
  · rw [Finset.mem_range] at hj
    rw [map_mul, map_pow, ← pow_sub_mul_pow _ hj.le]
    exact mul_lt_mul_of_pos_right ((h j hj).trans_lt (pow_lt_pow_left₀ H zero_le (by omega)))
      (pow_pos (zero_le.trans_lt H) _)
  · rw [eq_neg_of_add_eq_zero_right e, ν.map_neg, map_pow]

theorem valuation_eval₂_le {A : Type} [CommRing A] {φ : A →+* R} (hφ : ∀ a, ν (φ a) ≤ 1) (x : R) {p : A[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : ν (p.eval₂ φ x) ≤ max 1 (ν x) ^ d := by
  rw [Polynomial.eval₂_eq_sum]
  refine ν.map_sum_le fun j hj => ?_
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_of_le (hφ _) ((pow_le_pow_left' le_sup_right j).trans
    (pow_le_pow_right₀ le_sup_left ((Polynomial.le_natDegree_of_mem_supp j hj).trans hp)))

end roots

variable {k G F : Type} {n : ℕ} [Field k] {T : Trait k} [Group G] [Fintype G]

section series
variable {V : Cover G n T.K} {f : Series G n T.K} {m : ℕ}

theorem exists_equation (i₀ : G × Fin n) (hf : f ∈ V.ring) (h : ∀ i, T.gauss (sheet i f) ≤ 1)
    (hm : f ∈ degreeLE G n T.K m) : ∃ (d : ℕ) (p : ℕ → T.O[X]), (∀ j < d, (p j).natDegree ≤ m * (d - j)) ∧
      f ^ d + ∑ j ∈ .range d, poly ((p j).map (algebraMap T.O T.K)) * f ^ j = 0 := by
  obtain ⟨P, -, e⟩ := V.exists_charpoly hf
  replace e (i : G × Fin n) (j) : sheet i (poly (P.coeff j)) = (∏ i, (X - C (sheet i f))).coeff j := by
    rw [sheet_poly, ← e, Polynomial.coeff_map]
  choose! p hp using fun j hj =>
    exists_polynomial_of_gauss_le (e i₀ j ▸ (valuation_coeff_le_pow h (j := j) hj).trans (one_pow _).le)
  refine ⟨Fintype.card (G × Fin n), p, fun j hj => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l hl => ?_,
    ext_sheet fun i => ?_⟩
  · have := valuation_coeff_le_pow (fun i => valuation_le_exp_iff (a := sheet i f).2 (hm i)) hj
    rw [← e i₀, ← exp_nsmul, valuation_le_exp_iff, ← hp j hj] at this
    simpa [← coeff_apply, coeff_poly_neg] using
      this (-l) (by rw [neg_lt_neg_iff, nsmul_eq_mul, mul_comm]; exact_mod_cast hl)
  · rw [map_zero, ← pow_add_sum_coeff_prod (sheet · f) i, map_add, map_pow, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [hp j (Finset.mem_range.1 hj), map_mul, map_pow, e])

theorem abs_leading_le (hf : f ∈ V.ring) (h : ∀ i, T.gauss (sheet i f) ≤ 1) (hm : f ∈ degreeLE G n T.K m) (i) :
    T.abs (coeff i (-m) f) ≤ 1 := by
  obtain ⟨d, p, hp, e⟩ := exists_equation i hf h hm
  have pow (j : ℕ) : f ^ j ∈ degreeLE G n T.K (m * j) ∧ coeff i (-(m * j)) (f ^ j) = coeff i (-m) f ^ j := by
    induction j with
    | zero => simpa [coeff_one_eq] using poly_mem_degreeLE (G := G) (n := n) (1 : T.K[X])
    | succ j ih =>
      rw [Nat.cast_succ, mul_add_one, pow_succ, pow_succ, ← ih.2]
      exact ⟨mul_mem_degreeLE ih.1 hm, coeff_mul_of_mem_degreeLE ih.1 hm i⟩
  refine valuation_root_le (d := d) (c := fun j => algebraMap T.O T.K ((p j).coeff (m * (d - j)))) ?_
    fun j _ => by simpa using T.abs_le_one _
  rw [← map_zero (coeff i (-(m * d))), ← e, map_add, map_sum, (pow d).2]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [show (m * d : ℤ) = (m * (d - j) : ℕ) + m * j by push_cast [hj.le]; ring,
    coeff_mul_of_mem_degreeLE (degreeLE_mono (Nat.cast_le.2 (Polynomial.natDegree_map_le.trans (hp j hj)))
      (poly_mem_degreeLE _)) (pow j).1, (pow j).2, coeff_poly_neg, Polynomial.coeff_map]

theorem map_special_eq_zero {w : Series G n T.O} (hw : map (algebraMap T.O T.K) w ∈ V.ring)
    (h : map (T.special : T.O →+* k) w ∈ degreeLE G n k (-1)) : map (T.special : T.O →+* k) w = 0 := ext_sheet fun i => by
  obtain ⟨P, -, e⟩ := V.exists_charpoly hw
  refine (Valued.v (R := LaurentSeries k)).zero_iff.1 (le_zero_iff.1 (valuation_root_le
    (pow_add_sum_coeff_prod (sheet · (map (T.special : T.O →+* k) w)) i) fun j hj => ?_))
  refine ((Valuation.zero_iff _).2 (HahnSeries.ext (funext fun l => ?_))).trans_le zero_le
  rcases le_or_gt l 0 with hl | hl
  · have := valuation_coeff_le_pow (fun i => valuation_le_exp_iff (a := sheet i (map _ w)).2 (h i)) hj
    rw [← exp_nsmul, valuation_le_exp_iff] at this
    exact this l (by rw [nsmul_eq_mul]; omega)
  refine Trait.Specializes.coeff_eq_zero (T := T) (a := sheet i (poly (P.coeff j)))
    ⟨(∏ i, (X - C (sheet i w))).coeff j, ?_⟩ (coeff_poly_pos i hl _)
  simp only [sheet_poly, ← Polynomial.coeff_map, e, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  exact ⟨rfl, rfl⟩

end series

namespace NormalCover
variable [Field F] [Algebra T.K F] [IsFunctionField T.K F] [MulSemiringAction G F] (N : NormalCover T.K G n F) {f : F}

def gauss (i : G × Fin n) : Valuation F T.Value := T.gauss.comap ((sheet i).comp (N.expand : F →+* Series G n T.K))

theorem gauss_apply (i) (f : F) : N.gauss i f = T.gauss (sheet i (N.expand f)) := rfl

theorem gauss_algebraMap (i) (a : T.K) : N.gauss i (algebraMap T.K F a) = T.abs a := by
  rw [gauss_apply, AlgHom.commutes]; rfl

theorem gauss_smul (i) (a : T.K) (f : F) : N.gauss i (a • f) = T.abs a * N.gauss i f := by
  rw [Algebra.smul_def, map_mul, gauss_algebraMap]

theorem gauss_aeval (i) {p : T.O[X]} (hp : p.map (T.special : T.O →+* k) ≠ 0) :
    N.gauss i (aeval N.x (p.map (algebraMap T.O T.K))) = 1 := by
  rw [gauss_apply, N.expand_aeval]
  exact (specializes_poly p i).reduces.gauss_eq ((isUnit_poly_of_ne_zero hp).map _).ne_zero

theorem gauss_x (i) : N.gauss i N.x = 1 := by simpa using N.gauss_aeval i (p := X) (by simp)

theorem isGauss (i) : IsGauss T.K (N.gauss i) N.x := .of_le (N.gauss_x i).le fun a => by
  rcases le_or_gt (T.abs a) 1 with h | h
  · obtain ⟨a, rfl⟩ := T.abs_le_one_iff.1 h
    simpa using (N.gauss_aeval i ((Polynomial.monic_X_sub_C a).map _).ne_zero).ge
  · rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [gauss_x, gauss_algebraMap]), gauss_algebraMap]
    exact h.le

theorem gauss_derivative_le (i) (f : F) : N.gauss i (derivative T.K N.x f) ≤ N.gauss i f :=
  (N.isGauss i).derivative_le (fun m hm => by simpa [T.abs_natCast hm] using N.gauss_algebraMap i m) f

theorem exists_gauss_eq_one (hf : f ≠ 0) : ∃ c : T.K, (∀ i, N.gauss i (c • f) ≤ 1) ∧ ∃ i, N.gauss i (c • f) = 1 := by
  have : Nonempty _ := ⟨N.first⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (N.gauss · f)
  obtain ⟨c, hc⟩ := (N.isGauss i).exists_smul_eq_one hf
  exact ⟨c, fun j => by rw [← hc, gauss_smul, gauss_smul]; exact mul_le_mul' le_rfl (hi j), i, hc⟩

theorem valuation_le_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {ν : Valuation F Γ}
    (hν : ∀ c, ν (algebraMap T.K F (algebraMap T.O T.K c)) ≤ 1) (hf : N.expand f ∈ N.cover.ring)
    (h : ∀ i, N.gauss i f ≤ 1) {m : ℕ} (hm : N.expand f ∈ degreeLE G n T.K m) : ν f ≤ max 1 (ν N.x) ^ m := by
  obtain ⟨d, p, hp, e⟩ := exists_equation N.first hf h hm
  refine valuation_root_le (d := d) (c := fun j => aeval N.x ((p j).map (algebraMap T.O T.K)))
    (N.injective (by simpa only [map_add, map_pow, map_sum, map_mul, map_zero, N.expand_aeval] using e)) fun j hj => ?_
  rw [← pow_mul, Polynomial.aeval_def, Polynomial.eval₂_map]
  exact valuation_eval₂_le hν _ (hp j hj)

theorem exists_monic_denominator (hf : ∀ v : Place T.K F, N.x ∈ v.ring → 1 < T.abs (v.eval N.x) → f ∈ v.ring) :
    ∃ p : T.O[X], p.Monic ∧ poly (p.map (algebraMap T.O T.K)) * N.expand f ∈ N.cover.ring := by
  choose! a ha using fun v : Place T.K F => T.abs_le_one_iff (a := v.eval N.x).1
  refine ⟨∏ v ∈ (principalDivisor T.K f)⁻.support, (X - C (a v)) ^ (-v.ord f).toNat,
    Polynomial.monic_prod_of_monic _ _ fun v _ => (Polynomial.monic_X_sub_C _).pow _, ?_⟩
  rw [← N.expand_aeval, ← map_mul, N.mem_ring]
  intro v hv
  have mem (p : T.K[X]) : aeval N.x p ∈ v.ring :=
    mem_stalk_toPoint.1 (Nodal.Point.aeval_mem (mem_stalk_toPoint.2 hv) p)
  by_cases h : f ∈ v.ring
  · exact mul_mem (mem _) h
  have h₀ : v.ord f < 0 := not_le.1 (mt v.ord_nonneg_iff.1 h)
  classical
  rw [← Finset.prod_erase_mul _ _ (mem_support_negPart_principalDivisor.2 h₀), Polynomial.map_mul, map_mul, mul_assoc]
  refine mul_mem (mem _) (mem_stalk_toPoint.1 (Nodal.Point.mul_mem (l := (-v.ord f).toNat * -1) (m := -v.ord f) ?_ ?_))
  · rw [Polynomial.map_pow, map_pow]
    refine Nodal.Point.pow_mem ((Nodal.Point.mem_stalk_ofPlace ..).2 ?_) _
    simpa [Place.mem_stalk_iff_lt, ha v (not_lt.1 (mt (hf v hv) h))] using (v.eval_eq_iff hv).1 rfl
  · exact (Nodal.Point.mem_stalk_ofPlace ..).2 (Place.mem_stalk_of_le le_rfl)

variable [SMulCommClass G T.K F]
  (h : ∀ v : Place T.K F, N.x ∈ v.ring → 1 < T.abs (v.eval N.x) → canonicalDivisor T.K N.x v = 0)
include h

theorem exists_leading_eq (hf : ∀ v : Place T.K F, N.x ∈ v.ring → 1 < T.abs (v.eval N.x) → f ∈ v.ring)
    (h₁ : ∀ i, N.gauss i f ≤ 1) (l : ℤ) : ∃ m : ℕ, ∃ w ∈ N.cover.ring, w ∈ degreeLE G n T.K m ∧
      ∀ i, T.gauss (sheet i w) ≤ 1 ∧ coeff i (-m) w = coeff i l (N.expand f) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N.expand f ∈ degreeLE G n T.K (d - l) :=
    let ⟨m, hm⟩ := exists_mem_degreeLE (N.expand f)
    ⟨(m + l).toNat, degreeLE_mono (by omega) hm⟩
  induction d generalizing f with
  | zero =>
    obtain ⟨p, hp, hl, H⟩ : ∃ p : T.O[X], p.Monic ∧ l ≤ p.natDegree ∧
        poly (p.map (algebraMap T.O T.K)) * N.expand f ∈ N.cover.ring := by
      obtain ⟨p, hp, H⟩ := N.exists_monic_denominator hf
      refine ⟨X ^ l.toNat * p, (Polynomial.monic_X_pow _).mul hp, ?_, ?_⟩
      · rw [Polynomial.natDegree_X_pow_mul _ hp.ne_zero]; omega
      · rw [Polynomial.map_mul, map_mul, mul_assoc]; exact mul_mem (N.cover.poly_mem _) H
    have hq := poly_mem_degreeLE (G := G) (n := n) (p.map (algebraMap T.O T.K))
    rw [hp.natDegree_map] at hq
    rw [Nat.cast_zero, zero_sub] at hd
    refine ⟨(p.natDegree + -l).toNat, _, H, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    refine ⟨mul_mem_degreeLE hq hd, fun i => ⟨?_, ?_⟩⟩
    · rw [map_mul, map_mul]; exact mul_le_one' (specializes_poly p i).gauss_le (h₁ i)
    · rw [coeff_mul_of_mem_degreeLE hq hd, coeff_poly_neg]; simp [hp]
  | succ d ih =>
    let f' := ((d + 1 : ℕ) : T.K)⁻¹ • ((d + 1 - l : ℤ) • f - N.x * derivative T.K N.x f)
    have e (i j) : coeff i j (N.expand f') = (d + 1 : T.K)⁻¹ * (d + 1 - l + j : ℤ) * coeff i j (N.expand f) := by
      simp only [f', map_smul, map_sub, map_zsmul, map_mul, N.expand_x, N.expand_derivative, coeff_coord_mul]
      simp; ring
    have := ih (f := f') (fun v hv H => ?_) (fun i => ?_) fun i j hj => ?_
    · simpa [e, Nat.cast_add_one_ne_zero] using this
    · refine Place.mem_stalk_zero.1 (Submodule.smul_mem _ _ (Place.mem_stalk_zero.2
        (sub_mem (zsmul_mem (hf v hv H) _) (mul_mem hv ?_))))
      obtain ⟨t, ht⟩ := v.exists_ord_eq_one
      have h₀ := (derivative_ne_zero_iff (v.transcendental_of_ord_ne_zero (f := t) (by omega))).2 N.transcendental
      rw [eq_div_of_mul_eq h₀ (derivative_mul_derivative N.transcendental t f), div_eq_mul_inv]
      exact mul_mem (v.derivative_mem ht (hf v hv H))
        (v.ord_nonneg_iff.1 (by simp [← canonicalDivisor_apply _ ht, h v hv H]))
    · rw [gauss_smul, map_inv₀, T.abs_natCast d.succ_ne_zero, inv_one, one_mul]
      exact (N.gauss i).integer.sub_mem (zsmul_mem (h₁ i) _)
        (mul_mem (N.gauss_x i).le ((N.gauss_derivative_le i f).trans (h₁ i)))
    · by_cases H : d + 1 - l + j = 0
      · rw [e, H]; simp
      · rw [e, hd i j (by omega), mul_zero]

theorem exists_model : ∃ W : Cover G n T.O, W.map (algebraMap T.O T.K) = N.cover := by
  have lead {f} (hf : N.expand f ∈ N.cover.ring) := N.exists_leading_eq h fun v hv _ => (N.mem_ring f).1 hf v hv
  have int {f} (hf : f ∈ N.cover.ring) (h₁ : ∀ i, T.gauss (sheet i f) ≤ 1) : ∃ w, map (algebraMap T.O T.K) w = f := by
    obtain ⟨f, rfl⟩ := N.exists_expand_eq hf
    refine exists_map_eq _ _ fun i l => T.abs_le_one_iff.1 ?_
    obtain ⟨m, w, hw, hm, H⟩ := lead hf h₁ l
    exact (H i).2 ▸ abs_leading_le hw (fun i => (H i).1) hm i
  have hV : IsPolarBounded N.cover := .of_primitive fun f hf h₀ => by
    obtain ⟨f, rfl⟩ := N.exists_expand_eq hf
    obtain ⟨c, hc, i, hi⟩ := N.exists_gauss_eq_one (f := f) (by rintro rfl; simp at h₀)
    simp only [gauss_apply, map_smul] at hc hi
    obtain ⟨w, hw⟩ := int (N.cover.ring.smul_mem hf c) hc
    refine ⟨c, w, hw, fun H => hi.not_lt (hw ▸ (specializes_map w i).gauss_lt_iff.2 ?_)⟩
    rw [map_special_eq_zero (hw ▸ N.cover.ring.smul_mem hf c) H, map_zero]
  refine hV.exists_cover fun i => ?_
  obtain ⟨f, hf, e⟩ := exists_mem_sections_valuation_eq
    (D := .single (N.pole i) (2 * genus T.K F + (principalDivisor T.K N.x)⁻.degree) - (principalDivisor T.K N.x)⁻)
    (by simp [-Finsupp.single_mul]) (N.pole i)
  have hr : N.expand f ∈ N.cover.ring := (N.mem_ring f).2 fun v hv => v.valuation_le_one_iff.1 <| by
    have : N.pole i ≠ v := fun e => N.notMem_pole i (e ▸ hv)
    simpa [this, negPart_principalDivisor_apply, v.ord_nonneg_iff.2 hv] using hf v
  obtain ⟨c, u, hu, i', l, hl, h₁⟩ := hV.exists_coeff_eq_one hr
    ((map_ne_zero_iff _ N.injective).2 ((N.pole i).valuation.ne_zero_iff.1 (e ▸ exp_ne_zero)))
  have h₀ (j) (hj : j ≠ i) : coeff j l u = 0 := by
    have : coeff j l (N.expand f) = 0 := (N.isExpansion j).le_exp_iff.1 (hf _) l <| by
      simp [hj, negPart_principalDivisor_apply, Place.ord, valuation_pole]; omega
    simpa [this] using congrArg (coeff j l) hu
  obtain rfl : i' = i := by_contra fun e => one_ne_zero (h₁.symm.trans (h₀ _ e))
  rw [← map_smul] at hu
  obtain ⟨m, w, hw, hm, H⟩ := lead (f := c • f) (by simpa using N.cover.ring.smul_mem hr c)
    (fun j => by rw [gauss_apply, ← hu]; exact (specializes_map u j).gauss_le) l
  obtain ⟨w, rfl⟩ := int hw fun i => (H i).1
  refine ⟨m, w, fun j l hl => by simpa using hm j l hl, hw, fun j => ?_⟩
  rw [show coeff j (-m) w = coeff j l u from IsFractionRing.injective T.O T.K ((H j).2.trans (by rw [← hu]; rfl))]
  by_cases e : j = i' <;> simp [e, h₀, h₁]

end NormalCover
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
