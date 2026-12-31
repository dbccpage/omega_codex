import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.HoweDuality
import Gln.ForMathlib.Compatibility.Declarations
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.CharacterStatements
section
open Matrix Finset Filter Topology
noncomputable section
namespace UnitaryLift.KoikeCauchyDeterminant
open SymplecticTransfer WhittakerFunctionals
theorem alt_del {n : ℕ} (y : Fin n → ℂ) : alt (fun i => (n : ℤ) - 1 - i) y = ∏ i, ∏ j ∈ Ioi i, (y i - y j) := by
  have := det_projVandermonde (fun _ => 1) y
  simp only [one_mul] at this
  rw [← this, alt, ← det_transpose]
  congr 1; ext i j
  have := j.2
  rw [projVandermonde_apply, one_pow, one_mul, transpose_apply, of_apply, ← zpow_natCast, Fin.val_rev]
  congr 1; omega
open Polynomial in
theorem det_prod_compl_eq_mul_vandermonde {N : ℕ} (a b : Fin N → ℂ) : ∃ c : ℂ, ∀ t : Fin N → ℂ,
    (Matrix.of fun r k => ∏ s ∈ {r}ᶜ, (a s + b s * t k)).det = c * ∏ i, ∏ j ∈ Ioi i, (t j - t i) := by
  let p : Fin N → ℂ[X] := fun r => ∏ s ∈ {r}ᶜ, (C (b s) * X + C (a s))
  have d : ∀ r, (p r).natDegree < N := fun r => by
    refine (natDegree_prod_le _ _).trans_lt ((sum_le_card_nsmul _ _ 1 fun s _ => natDegree_linear_le).trans_lt ?_)
    have := r.2
    simp [card_compl]; omega
  refine ⟨(Matrix.of fun r j : Fin N => (p r).coeff j).det, fun t => ?_⟩
  rw [← det_vandermonde, ← det_transpose (vandermonde t), ← det_mul]
  congr 1; ext r k
  have := eval_eq_sum_range' (d r) (t k)
  rw [← Fin.sum_univ_eq_sum_range (fun j => (p r).coeff j * t k ^ j)] at this
  simp only [mul_apply, of_apply, transpose_apply, vandermonde_apply, ← this]
  simp [p, eval_prod, add_comm]
theorem cau {N : ℕ} {a b : Fin N → ℂ} (hb : ∀ r, b r ≠ 0) (hab : ∀ r s, r < s → a r * b s - a s * b r ≠ 0)
    {t : Fin N → ℂ} (ht : ∀ r k, a r + b r * t k ≠ 0) :
    (Matrix.of fun r k => (a r + b r * t k)⁻¹).det * ∏ k, ∏ r, (a r + b r * t k) =
      (∏ r, ∏ s ∈ Ioi r, (a r * b s - a s * b r)) * alt (fun i => (N : ℤ) - 1 - i) t := by
  obtain ⟨c, hc⟩ := det_prod_compl_eq_mul_vandermonde a b
  have h1 := hc fun k => -a k / b k
  rw [show (Matrix.of fun r k => ∏ s ∈ {r}ᶜ, (a s + b s * (-a k / b k))) =
    diagonal fun r => ∏ s ∈ {r}ᶜ, (a s + b s * (-a r / b r)) from by
      ext r k
      by_cases e : r = k
      · simp [e]
      · rw [diagonal_apply_ne _ e, of_apply]
        exact prod_eq_zero (i := k) (by simpa using Ne.symm e) (by have := hb k; field_simp; ring),
    det_diagonal, ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun s r => a s + b s * (-a r / b r))] at h1
  have h2 : c = ∏ r, ∏ s ∈ Ioi r, (a s * b r - a r * b s) := by
    refine mul_right_cancel₀ (b := ∏ i, ∏ j ∈ Ioi i, (-a j / b j - -a i / b i))
      (prod_ne_zero_iff.2 fun r _ => prod_ne_zero_iff.2 fun s hs e => hab r s (mem_Ioi.1 hs) ?_) ?_
    · have := hb r; have := hb s
      field_simp at e; linear_combination e
    · rw [← h1, ← prod_mul_distrib]
      refine prod_congr rfl fun r _ => ?_
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun s _ => ?_
      have := hb r; have := hb s
      field_simp; ring
  rw [mul_comm, ← det_mul_row, alt_del]
  refine Eq.trans (congrArg det ?_) ((hc t).trans ?_)
  · ext r k
    rw [of_apply, of_apply, of_apply, Fintype.prod_eq_mul_prod_compl r, mul_right_comm, mul_inv_cancel₀ (ht r k), one_mul]
  · simp only [h2, ← prod_mul_distrib]
    exact prod_congr rfl fun r _ => prod_congr rfl fun s _ => by ring
abbrev I (n : ℕ) := Fin n ⊕ Unit ⊕ Fin n
def eI (n : ℕ) : I n ≃ Fin (2 * n + 1) := Equiv.ofBijective
  (Sum.elim (fun i => ⟨i, by omega⟩) (Sum.elim (fun _ => ⟨n, by omega⟩) fun j => ⟨2 * n - j, by omega⟩))
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
    rintro (i | i | i) (j | j | j) h <;> simp [Fin.ext_iff] at h ⊢ <;> omega, by simp; omega⟩)
variable {n : ℕ}
theorem eI1 (i : Fin n) : (eI n (.inl i) : ℕ) = i := rfl
theorem eI2 (i : Unit) : (eI n (.inr (.inl i)) : ℕ) = n := rfl
theorem eI3 (i : Fin n) : (eI n (.inr (.inr i)) : ℕ) = 2 * n - i := rfl
theorem prod_I (f : I n → I n → ℂ) : ∏ r, ∏ s ∈ Ioi r, f ((eI n).symm r) ((eI n).symm s) =
    (∏ i, ∏ j ∈ Ioi i, f (.inl i) (.inl j)) * (∏ i, f (.inl i) (.inr (.inl ()))) *
    (∏ i, ∏ j, f (.inl i) (.inr (.inr j))) * (∏ i, f (.inr (.inl ())) (.inr (.inr i))) *
    ∏ i, ∏ j ∈ Ioi i, f (.inr (.inr j)) (.inr (.inr i)) := by
  simp only [← filter_lt_eq_Ioi, prod_filter]
  rw [← (eI n).prod_comp]
  simp only [← (eI n).prod_comp, Equiv.symm_apply_apply, Fintype.prod_sum_type, Fin.lt_def, eI1, eI2, eI3,
    Fintype.prod_unique, prod_mul_distrib]
  have a1 : ∀ i : Fin n, ((i : ℕ) < n) = True := fun i => eq_true i.2
  have a2 : ∀ i j : Fin n, ((i : ℕ) < 2 * n - j) = True := fun i j => eq_true (by omega)
  have a3 : ∀ i : Fin n, (n < (i : ℕ)) = False := fun i => eq_false (by omega)
  have a4 : ∀ j : Fin n, (n < 2 * n - j) = True := fun j => eq_true (by omega)
  have a5 : ∀ i j : Fin n, (2 * n - j < (i : ℕ)) = False := fun i j => eq_false (by omega)
  have a6 : ∀ j : Fin n, (2 * n - j < n) = False := fun j => eq_false (by omega)
  have a7 : ∀ i j : Fin n, (2 * n - j < 2 * n - i) = ((i : ℕ) < j) := fun i j => propext (by omega)
  simp only [a1, a2, a3, a4, a5, a6, a7, lt_self_iff_false, if_true, if_false, prod_const_one, one_mul]
  rw [Finset.prod_comm (f := fun j i : Fin n => if (i : ℕ) < j then f (.inr (.inr j)) (.inr (.inr i)) else 1)]
  simp only [mul_assoc, one_mul]
  congr!
theorem cauchy_determinant_alternant {t : Fin (2 * n + 1) → ℂ} {y y' : Fin n → ℂ} (hy : Function.Injective y) (hy' : Function.Injective y')
    (y0 : ∀ i, y i ≠ 0) (y0' : ∀ i, y' i ≠ 0) (yy : ∀ i j, 1 - y i * y' j ≠ 0) (t0 : ∀ a, t a ≠ 0)
    (h : ∀ a i, 1 - t a * y i ≠ 0) (h' : ∀ a i, 1 - (t a)⁻¹ * y' i ≠ 0) :
    (Matrix.of fun r k : I n => Sum.elim (fun i => (1 - t (eI n k) * y i)⁻¹) (Sum.elim (fun _ => (t (eI n k))⁻¹)
      fun j => y' j * ((t (eI n k))⁻¹ ^ 2 * (1 - (t (eI n k))⁻¹ * y' j)⁻¹)) r).det *
      ((∏ a, t a ^ (n + 1 : ℤ)) * ((∏ a, ∏ i, (1 - t a * y i)) * ∏ a, ∏ i, (1 - (t a)⁻¹ * y' i))) =
    alt (fun i => (n : ℤ) - 1 - i) y * (∏ i, ∏ j, (1 - y i * y' j)) * (∏ i, y' i) *
      alt (fun i => (n : ℤ) - 1 - i) y' * alt (fun i => ((2 * n + 1 : ℕ) : ℤ) - 1 - i) t := by
  let a : I n → ℂ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) fun j => -y' j)
  let b : I n → ℂ := Sum.elim (fun i => -y i) fun _ => 1
  have g : ∀ a i, t a - y' i = t a * (1 - (t a)⁻¹ * y' i) := fun a i => by have := t0 a; field_simp
  have P := prod_I fun r s => a r * b s - a s * b r
  have P' : ∏ r, ∏ s ∈ Ioi r, (a ((eI n).symm r) * b ((eI n).symm s) - a ((eI n).symm s) * b ((eI n).symm r)) =
      alt (fun i => (n : ℤ) - 1 - i) y * (∏ i, ∏ j, (1 - y i * y' j)) * (∏ i, y' i) *
      alt (fun i => (n : ℤ) - 1 - i) y' := by
    rw [P, alt_del, alt_del]
    simp [a, b, mul_comm, neg_add_eq_sub]
  have nz : ∀ r s, r < s → a ((eI n).symm r) * b ((eI n).symm s) - a ((eI n).symm s) * b ((eI n).symm r) ≠ 0 := by
    have := P' ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (schur_alt hy y0).1 (prod_ne_zero_iff.2 fun i _ =>
      prod_ne_zero_iff.2 fun j _ => yy i j)) (prod_ne_zero_iff.2 fun i _ => y0' i)) (schur_alt hy' y0').1
    exact fun r s e => prod_ne_zero_iff.1 (prod_ne_zero_iff.1 this r (mem_univ _)) s (mem_Ioi.2 e)
  have := cau (a := fun r => a ((eI n).symm r)) (b := fun r => b ((eI n).symm r)) (t := t)
    (fun r => by rcases (eI n).symm r with i | i <;> simp [b, y0]) nz fun r k => by
      rcases (eI n).symm r with i | i | i
      · simpa [a, b, mul_comm, ← sub_eq_add_neg] using h k i
      · simpa [a, b] using t0 k
      · simpa [a, b, neg_add_eq_sub, g] using ⟨t0 k, h' k i⟩
  rw [← P', ← this, ← det_submatrix_equiv_self (eI n)]
  congr 1
  · refine det_eq_of_forall_row_eq_smul_add_const (Sum.elim 0 (Sum.elim 0 fun _ => -1)) (.inr (.inl ())) rfl ?_
    rintro (i | i | i) k
    · simp [a, b, mul_comm, ← sub_eq_add_neg]
    · simp [a, b]
    · have := t0 (eI n k); have := h' (eI n k) i
      simp only [submatrix_apply, of_apply, Equiv.symm_apply_apply, a, b, Sum.elim_inr, Sum.elim_inl, one_mul,
        neg_add_eq_sub, g, zero_add]
      generalize hw : 1 - (t (eI n k))⁻¹ * y' i = w at *
      have : y' i = t (eI n k) * (1 - w) := by rw [← hw]; field_simp; ring
      rw [this]; field_simp; ring
  · simp only [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [← (eI n).prod_comp]
    simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, a, b, Sum.elim_inr, Sum.elim_inl, one_mul,
        neg_add_eq_sub, g, zero_add, prod_mul_distrib, zpow_add_one₀ (t0 k)]
    simp [mul_comm, ← sub_eq_add_neg, mul_left_comm, mul_assoc]
end UnitaryLift.KoikeCauchyDeterminant
end
end
section
open Matrix Finset Filter Topology
noncomputable section
namespace UnitaryLift.KoikeCauchyDeterminant
open SymplecticTransfer WhittakerFunctionals
variable {n : ℕ}
theorem one_sub_ne {z : ℂ} (h : ‖z‖ < 1) : 1 - z ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h
def MM (T : I n → ℂ) (l l' : Fin n → ℕ) : Matrix (I n) (I n) ℂ := Matrix.of fun r k =>
  T k ^ (Sum.elim (fun i => (l i : ℤ)) (Sum.elim (fun _ => -1) fun j => -(l' j : ℤ) - 2) r : ℤ)
theorem geo_pi {z : Fin n → ℂ} (h : ∀ i, ‖z i‖ < 1) : (Summable fun l : Fin n → ℕ => ‖∏ i, z i ^ l i‖) ∧
    ∑' l : Fin n → ℕ, ∏ i, z i ^ l i = ∏ i, (1 - z i)⁻¹ := by
  have := sum_pi n (fun i l => z i ^ l) fun i => by
    simpa using summable_geometric_of_lt_one (norm_nonneg _) (h i)
  simpa only [fun i => tsum_geometric_of_norm_lt_one (h i)] using this
theorem hasSum_mixed_cauchy_det {T : I n → ℂ} {y y' : Fin n → ℂ} (t0 : ∀ a, T a ≠ 0) (h : ∀ a i, ‖T a * y i‖ < 1)
    (h' : ∀ a i, ‖(T a)⁻¹ * y' i‖ < 1) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (∏ i, y' i) * ((∏ i, y i ^ p.1 i) * ∏ i, y' i ^ p.2 i) *
      (MM T p.1 p.2).det)
    (Matrix.of fun r k : I n => Sum.elim (fun i => (1 - T k * y i)⁻¹) (Sum.elim (fun _ => (T k)⁻¹)
      fun j => y' j * ((T k)⁻¹ ^ 2 * (1 - (T k)⁻¹ * y' j)⁻¹)) r).det := by
  rw [← det_transpose, det_apply']
  have := hasSum_sum (s := univ) fun (σ : Equiv.Perm (I n)) _ => by
    have a := geo_pi fun i => h (σ (.inl i)) i
    have b := geo_pi fun i => h' (σ (.inr (.inr i))) i
    have c := (summable_mul_of_summable_norm a.1 b.1).hasSum
    rw [← tsum_mul_tsum_of_summable_norm a.1 b.1, a.2, b.2] at c
    exact c.mul_left (((Equiv.Perm.sign σ : ℤ) : ℂ) * (T (σ (.inr (.inl ()))))⁻¹ *
      ∏ j, y' j * (T (σ (.inr (.inr j))))⁻¹ ^ 2)
  refine hs_congr this (fun l => ?_) ?_
  · rw [← det_transpose, det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [MM, Fintype.prod_sum_type, transpose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
      zpow_sub₀ (t0 _), _root_.zpow_neg, zpow_natCast, zpow_ofNat, div_eq_mul_inv, mul_pow, prod_mul_distrib,
      inv_pow]
    ring
  · refine sum_congr rfl fun σ _ => ?_
    simp only [Fintype.prod_sum_type, transpose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
      prod_mul_distrib]
    ring
theorem mix1 (μ ν : Fin n → ℤ) (i) : mix μ ν (eI n (.inl i)) = μ i := by
  rw [mix, dif_pos (by rw [eI1]; exact i.2)]; rfl
theorem mix_apply_middle (μ ν : Fin n → ℤ) (i) : mix μ ν (eI n (.inr (.inl i))) = 0 := by
  rw [mix, dif_neg (by rw [eI2]; omega), dif_pos (eI2 i)]
theorem mix_apply_last (μ ν : Fin n → ℤ) (i) : mix μ ν (eI n (.inr (.inr i))) = -ν i := by
  have := i.2
  rw [mix, dif_neg (by rw [eI3]; omega), dif_neg (by rw [eI3]; omega)]
  congr 2; apply Fin.ext; simp only [eI3]; omega
theorem mix_anti (μ ν : Dom n) : Antitone (mix μ.1 ν.1) := fun a b l => by
  obtain ⟨a, rfl⟩ := (eI n).surjective a
  obtain ⟨b, rfl⟩ := (eI n).surjective b
  rw [Fin.le_def] at l
  have p := WhittakerFunctionals.Dom.nonneg μ
  have q := WhittakerFunctionals.Dom.nonneg ν
  rcases a with i | i | i <;> rcases b with j | j | j <;> simp only [eI1, eI2, eI3, mix1, mix_apply_middle, mix_apply_last] at l ⊢
  · exact μ.2.1 l
  · exact p i
  · have := p i; have := q j; omega
  · omega
  · rfl
  · have := q j; omega
  · omega
  · omega
  · exact neg_le_neg (ν.2.1 (show (j : ℕ) ≤ i by omega))
theorem alt_mix (μ ν : Dom n) {t : Fin (2 * n + 1) → ℂ} (t0 : ∀ a, t a ≠ 0) :
    alt (fun a => mix μ.1 ν.1 a + (((2 * n + 1 : ℕ) : ℤ) - 1 - a)) t =
      (∏ a, t a ^ (n + 1 : ℤ)) * (MM (fun k => t (eI n k)) (lamN μ) (lamN ν)).det := by
  rw [alt, ← det_submatrix_equiv_self (eI n), ← (eI n).prod_comp, ← det_mul_row]
  congr 1; ext r k
  simp only [MM, submatrix_apply, of_apply, ← zpow_add₀ (t0 _)]
  congr 1
  rcases r with i | i | i <;> simp only [eI1, eI2, eI3, mix1, mix_apply_middle, mix_apply_last, Sum.elim_inl, Sum.elim_inr, shiftedWeight_cast] <;>
    omega
theorem det_MM_perm (T : I n → ℂ) (l l' : Fin n → ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (MM T (fun k => l (σ k)) fun k => l' (τ k)).det =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * (MM T l l').det := by
  have := det_permute (Equiv.Perm.sumCongr σ (Equiv.Perm.sumCongr (1 : Equiv.Perm Unit) τ)) (MM T l l')
  simp only [Equiv.Perm.sign_sumCongr, map_one, one_mul, Units.val_mul, Int.cast_mul] at this
  rw [← this]; congr 1; ext (i | i | i) k <;> rfl
theorem koike_hasSum_of_injective {t : Fin (2 * n + 1) → ℂ} {y y' : Fin n → ℂ} (ht : Function.Injective t)
    (hy : Function.Injective y) (hy' : Function.Injective y')
    (y0 : ∀ i, y i ≠ 0) (y0' : ∀ i, y' i ≠ 0) (t0 : ∀ a, t a ≠ 0)
    (h : ∀ a i, ‖t a * y i‖ < 1) (h' : ∀ a i, ‖(t a)⁻¹ * y' i‖ < 1) :
    HasSum (fun p : Dom n × Dom n => schur (mix p.1.1 p.2.1) t * schur p.1.1 y * schur p.2.1 y')
      ((∏ i, ∏ j, (1 - y i * y' j)) / ((∏ a, ∏ i, (1 - t a * y i)) * ∏ a, ∏ i, (1 - (t a)⁻¹ * y' i))) := by
  have yy : ∀ i j, 1 - y i * y' j ≠ 0 := fun i j => one_sub_ne (by
    rw [show y i * y' j = t 0 * y i * ((t 0)⁻¹ * y' j) by have := t0 0; field_simp, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h 0 i) (h' 0 j).le)
  have C := cauchy_determinant_alternant hy hy' y0 y0' yy t0 (fun a i => one_sub_ne (h a i)) fun a i => one_sub_ne (h' a i)
  have s3 := hasSum_mixed_cauchy_det (T := fun k => t (eI n k)) (fun _ => t0 _) (fun _ => h _) fun _ => h' _
  have s4 := ((eD_injective.prodMap eD_injective).hasSum_iff fun l hl => by
    refine mul_eq_zero_of_right _ ?_
    by_cases e1 : Function.Injective l.1
    · by_cases e2 : Function.Injective l.2
      · obtain ⟨p, hp⟩ := mem_range_eD_of_injective e1
        obtain ⟨q, hq⟩ := mem_range_eD_of_injective e2
        exact (hl ⟨(p, q), Prod.ext hp hq⟩).elim
      · obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 e2
        exact det_zero_of_row_eq (i := .inr (.inr a)) (j := .inr (.inr b)) (by simpa using ab)
          (by funext j; simp [MM, e])
    · obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 e1
      exact det_zero_of_row_eq (i := .inl a) (j := .inl b) (by simpa using ab) (by funext j; simp [MM, e])).2 s3
  have s5 := ((Equiv.prodProdProdComm _ _ _ _).hasSum_iff.2 s4).prod_fiberwise
    (g := fun p : Dom n × Dom n => (∏ i, y' i) * (alt (fun i => p.1.1 i + (n - 1 - i)) y *
      alt (fun i => p.2.1 i + (n - 1 - i)) y') * (MM (fun k => t (eI n k)) (lamN p.1) (lamN p.2)).det) fun p => by
    refine hs_congr (hasSum_fintype _) (fun _ => rfl) ?_
    rw [alt, alt, det_apply', det_apply', sum_mul_sum, Fintype.sum_prod_type, mul_sum, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun τ _ => ?_
    have := det_MM_perm (fun k => t (eI n k)) (lamN p.1) (lamN p.2) σ τ
    simp only [of_apply, ← shiftedWeight_cast, zpow_natCast]
    refine Eq.trans ?_ (congrArg ((∏ i, y' i) * ((∏ i, y i ^ lamN p.1 (σ i)) * ∏ i, y' i ^ lamN p.2 (τ i)) * ·)
      this.symm)
    ring
  obtain ⟨a, b⟩ := schur_alt hy y0
  obtain ⟨a', b'⟩ := schur_alt hy' y0'
  obtain ⟨a'', b''⟩ := schur_alt ht t0
  have n1 : ∏ i, y' i ≠ 0 := prod_ne_zero_iff.2 fun i _ => y0' i
  have n2 : ∏ a, ∏ i, (1 - t a * y i) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h a i)
  have n3 : ∏ a, ∏ i, (1 - (t a)⁻¹ * y' i) ≠ 0 :=
    prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h' a i)
  refine hs_congr (s5.mul_right ((∏ a, t a ^ (n + 1 : ℤ)) / (alt (fun i => (n : ℤ) - 1 - i) y * (∏ i, y' i) *
      alt (fun i => (n : ℤ) - 1 - i) y' * alt (fun i => ((2 * n + 1 : ℕ) : ℤ) - 1 - i) t))) (fun p => ?_) ?_
  · have := (b'' _ (mix_anti p.1 p.2)).trans (alt_mix p.1 p.2 t0)
    rw [← b _ p.1.2.1, ← b' _ p.2.2.1, ← mul_div_assoc, mul_assoc _ (det _), mul_comm (det _), ← this]
    field_simp
  · rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero n2 n3) (mul_ne_zero (mul_ne_zero (mul_ne_zero a n1) a') a''),
      mul_assoc (det _), C]
    ring
end UnitaryLift.KoikeCauchyDeterminant
end
end
section
open Matrix Finset Filter Topology
noncomputable section
namespace UnitaryLift
namespace KoikeCauchyDeterminant
open SymplecticTransfer WhittakerFunctionals
variable {n : ℕ}
theorem generic' (y : Fin n → ℂ) : ∃ u : ℂ → Fin n → ℂ, Tendsto u (𝓝[≠] 0) (𝓝 y) ∧
    ∀ᶠ t in 𝓝[≠] 0, Function.Injective (u t) ∧ ∀ i, u t i ≠ 0 := by
  have ne : ∀ a b : ℂ, b ≠ 0 → ∀ᶠ u in 𝓝[≠] (0 : ℂ), a + u * b ≠ 0 := fun a b hb => by
    by_cases e : a = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa [e, hb] using hu
    · exact ((Continuous.tendsto' (f := fun u : ℂ => a + u * b) (by fun_prop) 0 a (by simp)).eventually_ne e).filter_mono
        nhdsWithin_le_nhds
  refine ⟨fun (u : ℂ) (i : Fin n) => y i + u * (i + 1),
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin n => ne (y i) (i + 1) (Nat.cast_add_one_ne_zero _),
    eventually_all.2 fun i : Fin n => eventually_all.2 fun j : Fin n => eventually_all.2 fun e : i ≠ j =>
      ne (y i - y j) (i - j) (sub_ne_zero.2 fun z => e (Fin.ext (by exact_mod_cast z)))] with u u2 u3
  refine ⟨fun i j z => ?_, u2⟩
  by_contra e
  exact u3 i j e (by linear_combination z)
theorem continuous_schur (μ : Dom n) : Continuous (schur μ.1) := by
  refine Continuous.mul (Continuous.zpow₀ (by fun_prop) _ fun _ => Or.inr μ.2.2)
    (Continuous.matrix_det (continuous_matrix fun i j => ?_))
  simp only [of_apply, hc]
  split_ifs
  · exact MvPolynomial.continuous_eval _
  · exact continuous_const
theorem sbd {m : ℕ} {μ : Fin m → ℤ} (hμ : Antitone μ) {y : Fin m → ℂ} (h0 : ∀ i, y i ≠ 0) {P : ℝ} (P1 : 1 ≤ P)
    (h : ∀ i, |(μ i : ℝ)| + 1 ≤ P) :
    ∃ π : Equiv.Perm (Fin m), ‖schur μ y‖ ≤ P ^ (2 * m * m) * ∏ i, ‖y (π i)‖ ^ μ i := by
  obtain ⟨π, hπ⟩ := inSchurBd m μ y hμ h0
  refine ⟨π, hπ.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => zpow_nonneg (norm_nonneg _) _))⟩
  have nn : ∀ i, ∀ j ∈ Ioi i, 0 ≤ 1 + (μ i : ℝ) - μ j := fun i j hj => by
    have : (μ j : ℝ) ≤ μ i := by exact_mod_cast hμ (mem_Ioi.1 hj).le
    linarith
  calc _ ≤ ∏ _i : Fin m, (P ^ 2) ^ m := prod_le_prod₀ (fun i _ => prod_nonneg (nn i)) fun i _ => by
        calc _ ≤ ∏ _j ∈ Ioi i, P ^ 2 := prod_le_prod₀ (nn i) fun j _ => by
              have := h i; have := h j
              have := le_abs_self (μ i : ℝ); have := neg_le_abs (μ j : ℝ)
              nlinarith [sq_nonneg (P - 1)]
          _ ≤ _ := by
              rw [prod_const]
              exact pow_le_pow_right₀ (one_le_pow₀ P1) (by simpa using card_le_univ (Ioi i))
    _ = _ := by simp [← pow_mul]
def SuccWeightProduct (μ : Dom n) : ℝ := ∏ i, (((μ.1 i).toNat : ℝ) + 1)
theorem one_le_succWeightProduct (μ : Dom n) : 1 ≤ SuccWeightProduct μ := Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_left (Nat.cast_nonneg _)
theorem abs_add_one_le_succWeightProduct (μ : Dom n) (i) : |(μ.1 i : ℝ)| + 1 ≤ SuccWeightProduct μ := by
  have p := WhittakerFunctionals.Dom.nonneg μ i
  rw [abs_of_nonneg (by exact_mod_cast p), SuccWeightProduct, Fintype.prod_eq_mul_prod_compl i, ← Int.cast_natCast,
    Int.toNat_of_nonneg p]
  exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_left (Nat.cast_nonneg _))
def PolynomialGeometricBound (K : ℕ) (q : ℝ) (μ : Dom n) : ℝ := SuccWeightProduct μ ^ K * ∏ i, q ^ μ.1 i
theorem summable_polynomialGeometricBound (K : ℕ) {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) : Summable (PolynomialGeometricBound (n := n) K q) := by
  have := (sum_pi n (fun _ l => ((((l : ℝ) + 1) ^ K * q ^ l : ℝ) : ℂ)) fun _ => (summable_add_one_pow_mul_geometric K q0 q1).congr fun l => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]).1.comp_injective
    (i := fun (μ : Dom n) i => (μ.1 i).toNat) fun μ ν e => Subtype.ext (funext fun i => by
      have := congrFun e i; have := WhittakerFunctionals.Dom.nonneg μ i; have := WhittakerFunctionals.Dom.nonneg ν i; simp only at *; omega)
  refine this.congr fun μ => ?_
  rw [Function.comp, norm_prod, PolynomialGeometricBound, SuccWeightProduct, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← zpow_natCast q,
    Int.toNat_of_nonneg (WhittakerFunctionals.Dom.nonneg μ i)]
theorem schur_product_norm_le_geometricBound {t : Fin (2 * n + 1) → ℂ} {y y' : Fin n → ℂ} (y0 : ∀ i, y i ≠ 0) (y0' : ∀ i, y' i ≠ 0) (t0 : ∀ a, t a ≠ 0)
    {q : ℝ} (h : ∀ a i, ‖t a * y i‖ ≤ q) (h' : ∀ a i, ‖(t a)⁻¹ * y' i‖ ≤ q) (μ ν : Dom n) :
    ‖schur (mix μ.1 ν.1) t * schur μ.1 y * schur ν.1 y'‖ ≤
      PolynomialGeometricBound (2 * (2 * n + 1) * (2 * n + 1) + 2 * n * n) q μ * PolynomialGeometricBound (2 * (2 * n + 1) * (2 * n + 1) + 2 * n * n) q ν := by
  have p := one_le_succWeightProduct μ
  have p' := one_le_succWeightProduct ν
  obtain ⟨π, a⟩ := sbd (mix_anti μ ν) t0 (one_le_mul_of_one_le_of_one_le p p') fun a => by
    obtain ⟨a, rfl⟩ := (eI n).surjective a
    rcases a with i | i | i
    · rw [mix1]; exact (abs_add_one_le_succWeightProduct μ i).trans (le_mul_of_one_le_right (by linarith) p')
    · rw [mix_apply_middle]; simpa using one_le_mul_of_one_le_of_one_le p p'
    · rw [mix_apply_last, Int.cast_neg, abs_neg]; exact (abs_add_one_le_succWeightProduct ν i).trans (le_mul_of_one_le_left (by linarith) p)
  obtain ⟨σ, b⟩ := sbd μ.2.1 y0 p (abs_add_one_le_succWeightProduct μ)
  obtain ⟨τ, c⟩ := sbd ν.2.1 y0' p' (abs_add_one_le_succWeightProduct ν)
  rw [← (eI n).prod_comp] at a
  simp only [Fintype.prod_sum_type, mix1, mix_apply_middle, mix_apply_last, zpow_zero, prod_const_one, one_mul] at a
  have d : (∏ i, ‖t (π (eI n (.inl i)))‖ ^ μ.1 i) * ∏ i, ‖y (σ i)‖ ^ μ.1 i ≤ ∏ i, q ^ μ.1 i := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [← mul_zpow, ← norm_mul]
    exact zpow_le_zpow_left₀ (WhittakerFunctionals.Dom.nonneg μ i) (norm_nonneg _) (h _ _)
  have e : (∏ i, ‖t (π (eI n (.inr (.inr i))))‖ ^ (-ν.1 i)) * ∏ i, ‖y' (τ i)‖ ^ ν.1 i ≤ ∏ i, q ^ ν.1 i := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [← _root_.inv_zpow', ← mul_zpow, ← norm_inv, ← norm_mul]
    exact zpow_le_zpow_left₀ (WhittakerFunctionals.Dom.nonneg ν i) (norm_nonneg _) (h' _ _)
  have p0 : 0 < SuccWeightProduct μ := by linarith
  have p0' : 0 < SuccWeightProduct ν := by linarith
  rw [norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul a b (norm_nonneg _) (by positivity)) c (norm_nonneg _) (by positivity)).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_left d (by positivity))
    (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)
    (mul_nonneg (by positivity) (le_trans (by positivity) d)))
  rw [pow_add, pow_add, mul_pow]; ring
end KoikeCauchyDeterminant
open KoikeCauchyDeterminant SymplecticTransfer WhittakerFunctionals
theorem stKoike : KoikeCauchyIdentity := by
  intro n t y y' t0 h
  obtain ⟨q0, h0, h1⟩ : ∃ q0 < (1 : ℝ), ∀ a i, ‖t a * y i‖ ≤ q0 ∧ ‖(t a)⁻¹ * y' i‖ ≤ q0 := by
    let f : Fin (2 * n + 1) × Fin n → ℂ × ℂ := fun x => (t x.1 * y x.2, (t x.1)⁻¹ * y' x.2)
    exact ⟨‖f‖, (pi_norm_lt_iff one_pos).2 fun x => max_lt (h _ _).1 (h _ _).2,
      fun a i => max_le_iff.1 (norm_le_pi_norm f (a, i))⟩
  obtain ⟨q, q1, q2⟩ := exists_between (max_lt h0 one_pos)
  have qa := (le_max_left _ _).trans_lt q1
  have qb := ((le_max_right _ _).trans_lt q1).le
  obtain ⟨u, ua, ub⟩ := generic' t
  obtain ⟨v, va, vb⟩ := generic' y
  obtain ⟨w, wa, wb⟩ := generic' y'
  have m1 := fun a i => (tendsto_pi_nhds.1 ua a).mul (tendsto_pi_nhds.1 va i)
  have m2 := fun a i => ((tendsto_pi_nhds.1 ua a).inv₀ (t0 a)).mul (tendsto_pi_nhds.1 wa i)
  have m3 := fun a i => (tendsto_pi_nhds.1 va a).mul (tendsto_pi_nhds.1 wa i)
  have e1 := eventually_all.2 fun a => eventually_all.2 fun i =>
    (m1 a i).norm.eventually_lt_const ((h1 a i).1.trans_lt qa)
  have e2 := eventually_all.2 fun a => eventually_all.2 fun i =>
    (m2 a i).norm.eventually_lt_const ((h1 a i).2.trans_lt qa)
  set K := 2 * (2 * n + 1) * (2 * n + 1) + 2 * n * n
  have nn : 0 ≤ PolynomialGeometricBound (n := n) K q := fun μ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_succWeightProduct μ)) _) (by positivity)
  have su := (summable_polynomialGeometricBound (n := n) K qb q2).mul_of_nonneg (summable_polynomialGeometricBound (n := n) K qb q2) nn nn
  have bd : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ p : Dom n × Dom n,
      ‖schur (mix p.1.1 p.2.1) (u x) * schur p.1.1 (v x) * schur p.2.1 (w x)‖ ≤ PolynomialGeometricBound K q p.1 * PolynomialGeometricBound K q p.2 := by
    filter_upwards [ub, vb, wb, e1, e2] with x a b c d e p
    exact schur_product_norm_le_geometricBound b.2 c.2 a.2 (fun a i => (d a i).le) (fun a i => (e a i).le) _ _
  have tm := fun p : Dom n × Dom n => (((schur_cont (mix p.1.1 p.2.1) t0).tendsto.comp ua).mul
    (((continuous_schur p.1).tendsto _).comp va)).mul (((continuous_schur p.2).tendsto _).comp wa)
  have T := tendsto_tsum_of_dominated_convergence su tm bd
  have sm := Summable.of_norm_bounded su fun p => le_of_tendsto (tm p).norm (bd.mono fun x hx => hx p)
  have T2 := (tendsto_finsetProd univ fun i _ => tendsto_finsetProd univ fun j _ => (m3 i j).const_sub 1).div
    ((tendsto_finsetProd univ fun a _ => tendsto_finsetProd univ fun i _ => (m1 a i).const_sub 1).mul
      (tendsto_finsetProd univ fun a _ => tendsto_finsetProd univ fun i _ => (m2 a i).const_sub 1))
    (mul_ne_zero (prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h a i).1)
      (prod_ne_zero_iff.2 fun a _ => prod_ne_zero_iff.2 fun i _ => one_sub_ne (h a i).2))
  rw [← tendsto_nhds_unique_of_eventuallyEq T T2 ?_]
  · exact sm.hasSum
  filter_upwards [ub, vb, wb, e1, e2] with x a b c d e
  exact (koike_hasSum_of_injective a.1 b.1 c.1 b.2 c.2 a.2 (fun a i => (d a i).trans q2) fun a i => (e a i).trans q2).tsum_eq
end UnitaryLift
end
end
