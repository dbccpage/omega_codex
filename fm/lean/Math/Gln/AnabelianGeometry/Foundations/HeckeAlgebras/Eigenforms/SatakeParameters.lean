import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.RationalSpan
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.CellDecomposition
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass Cv.WhittakerUnfolding
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {k : ℕ} {R : Type} [Field R]

theorem exists_multiset_esymm_eq [IsAlgClosed R] (n : ℕ) (c : ℕ → R) (h : c 0 = 1) : ∃ A : Multiset R, A.card = n ∧ ∀ j ≤ n, A.esymm j = c j := by
  let p : R[X] := ∑ i ∈ Finset.range (n + 1), monomial i ((-1) ^ (n - i) * c (n - i))
  have co : ∀ i, p.coeff i = if i < n + 1 then (-1) ^ (n - i) * c (n - i) else 0 := fun i => by
    simp [p, coeff_monomial]
  have c1 : p.coeff n = 1 := by simp [co, h]
  have d : p.natDegree = n := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [co, if_neg (by omega)]) (by simp [c1])
  refine ⟨p.roots, by rw [IsAlgClosed.card_roots_eq_natDegree, d], fun j hj => ?_⟩
  have := coeff_eq_esymm_roots_of_card (p := p) IsAlgClosed.card_roots_eq_natDegree (k := n - j) (by omega)
  rw [leadingCoeff, d, c1, co, if_pos (by omega), Nat.sub_sub_self hj, one_mul] at this
  exact (mul_left_cancel₀ (by simp) this).symm

theorem multiset_ext_of_esymm {A B : Multiset R} (h : A.card = B.card) (e : ∀ j ≤ A.card, A.esymm j = B.esymm j) : A = B := by
  rw [← roots_multiset_prod_X_sub_C A, ← roots_multiset_prod_X_sub_C B, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← h]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [e j (by simpa [Nat.lt_succ_iff] using hj)]

theorem esymm_map_ringHom {R' : Type} [Field R'] (f : R →+* R') (A : Multiset R) (j : ℕ) : (A.map f).esymm j = f (A.esymm j) := by
  simp [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, map_multiset_prod]

theorem esymm_eq_zero_of_card_lt {A : Multiset R} {j : ℕ} (h : A.card < j) : A.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

variable (O π k) in
def LocalHeckeDoubleCoset (j : ℕ) : Set (GL (Fin k) K) := {y | Lo.Len O π y j ∧ Lo.Int O (Lo.pw π 1 * y⁻¹)}

theorem tj_eq_hk_localHeckeDoubleCoset (j : ℕ) (W : GL (Fin k) K → R) : Lo.LocalHeckeOperator₄ O π j W = hk (Lo.IntegralGeneralLinearSubgroup O k) (LocalHeckeDoubleCoset O π k j) W := rfl

theorem pw_one_mul_comm (h : GL (Fin k) K) : Lo.pw π 1 * h = h * Lo.pw π 1 := pw_const_mul_eq_mul_pw_const 1 h

theorem mul_mul_mem_localHeckeDoubleCoset {j : ℕ} {y h h' : GL (Fin k) K} (hy : y ∈ LocalHeckeDoubleCoset O π k j) (a : h ∈ Lo.IntegralGeneralLinearSubgroup O k) (b : h' ∈ Lo.IntegralGeneralLinearSubgroup O k) : h * y * h' ∈ LocalHeckeDoubleCoset O π k j := by
  refine ⟨(len_K a b).2 hy.1, ?_⟩
  have := int_mul (int_mul (mem_Kg_iff_integral_and_inv_integral.1 b).2 hy.2) (mem_Kg_iff_integral_and_inv_integral.1 a).2
  rwa [← mul_assoc, ← pw_one_mul_comm, mul_assoc, mul_assoc, ← mul_inv_rev, ← mul_inv_rev] at this

theorem valuation_det_pw_mul_mul_det_inv (y : GL (Fin k) K) : O.valuation (Lo.pw π 1 * y).val.det * O.valuation y⁻¹.val.det = O.valuation π ^ k := by
  rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel_right, det_pw_eq_zpow_sum]; simp

theorem inv_mem_localHeckeDoubleCoset_iff {i j : ℕ} (e : i + j = k) (y : GL (Fin k) K) : y⁻¹ ∈ LocalHeckeDoubleCoset O π k i ↔ Lo.pw π 1 * y ∈ LocalHeckeDoubleCoset O π k j := by
  have h1 : Lo.pw π 1 * (Lo.pw π 1 * y)⁻¹ = y⁻¹ := by rw [pw_one_mul_comm y]; group
  have h2 := valuation_det_pw_mul_mul_det_inv (O := O) (π := π) y
  have h0 : O.valuation π ≠ 0 := by simp
  have h3 : O.valuation π ^ k = O.valuation π ^ j * O.valuation π ^ i := by rw [← pow_add, add_comm, e]
  rw [h3] at h2
  simp only [LocalHeckeDoubleCoset, Set.mem_ofPred_eq, Lo.Len, h1, inv_inv]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨c, mul_right_cancel₀ (pow_ne_zero i h0) (b ▸ h2)⟩, a⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨c, mul_left_cancel₀ (pow_ne_zero j h0) (b ▸ h2)⟩, a⟩⟩

theorem tj_eq_zero_of_lt (hπ : O.valuation π < 1) {j : ℕ} (hj : k < j) (W : GL (Fin k) K → R) (g) : Lo.LocalHeckeOperator₄ O π j W g = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => finsum_eq_if.trans (if_neg fun ⟨a, b⟩ => ?_)
  have h2 := valuation_det_pw_mul_mul_det_inv (O := O) (π := π) c.out⁻¹
  have : ((Matrix.of fun i j => (⟨_, b i j⟩ : O)).det : K) = (Lo.pw π 1 * c.out⁻¹).val.det := O.subtype.map_det _
  rw [inv_inv, a.2, ← this] at h2
  exact (pow_lt_pow_right_of_lt_one₀ (by simp [zero_lt_iff]) hπ hj).not_ge (h2 ▸ mul_le_of_le_one_left' (O.valuation_le_one _))

theorem local_hecke_operator_zero (hπ : O.valuation π < 1) (W : GL (Fin k) K → R) (hW : Lo.IsRightIntegralInvariant₄ O W) (g) : Lo.LocalHeckeOperator₄ O π 0 W g = W g := by
  have h1 : ((1 : GL (Fin k) K) : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k).out ∈ Lo.IntegralGeneralLinearSubgroup O k := by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (Lo.IntegralGeneralLinearSubgroup O k) 1
    rw [e, one_mul]; exact h.2
  rw [Lo.LocalHeckeOperator₄, finsum_eq_single _ ((1 : GL (Fin k) K) : GL (Fin k) K ⧸ Lo.IntegralGeneralLinearSubgroup O k), finsum_eq_if, if_pos, hW _ _ h1]
  · refine ⟨⟨(mem_Kg_iff_integral_and_inv_integral.1 h1).1, by rw [valuation_det_eq_one_of_mem_Kg h1, pow_zero]⟩, int_mul (fun a b => ?_) (mem_Kg_iff_integral_and_inv_integral.1 h1).2⟩
    rw [uniformizerDiagonal_val₃, Matrix.diagonal_apply]
    split_ifs
    · simpa using (O.valuation_le_one_iff _).1 hπ.le
    · exact zero_mem _
  · refine fun c hc => finsum_eq_if.trans (if_neg fun ⟨a, _⟩ => hc ?_)
    rw [← c.out_eq]
    exact QuotientGroup.eq.2 (by simpa using mem_maximalCompact_of_valuation_det_eq_one a.1 (by simpa using a.2))

theorem satakeParameters_conj_eq_inv [CharZero R] [IsAlgClosed R] (n q M : ℕ) (r : R) (hq : q ≠ 0) (hr : r ^ 2 = q) (l l' : Fin (n + 1) → R) (h0 : l 0 = 1) (hM : 1 ≤ M) (h1 : l (Fin.last n) ^ M = 1)
    (h2 : ∀ j, l j.rev = l' j * l (Fin.last n)) (h3 : ∀ j (e : R →+* ℂ), (starRingEnd ℂ) (e (l j)) = e (l' j)) :
    ∃ A : Multiset R, A.card = n ∧ IsOfFinOrder A.prod ∧ (∀ j : Fin (n + 1), r ^ (j * (n - j) : ℕ) * A.esymm j = l j ∧ r ^ (j * (n - j) : ℕ) * (A.map (·⁻¹)).esymm j = l' j) ∧
      ∀ io : R →+* ℂ, A.map (fun a => (starRingEnd ℂ) (io a)) = A.map fun a => io a⁻¹ := by
  have r0 : r ≠ 0 := by rintro rfl; exact hq (by simpa using hr.symm)
  obtain ⟨A, rfl, hA⟩ := exists_multiset_esymm_eq n (fun j => if h : j < n + 1 then l ⟨j, h⟩ / r ^ (j * (n - j)) else 0) (by simpa using h0)
  have e1 : ∀ j : Fin (A.card + 1), r ^ (j * (A.card - j) : ℕ) * A.esymm j = l j := fun j => by
    rw [hA j (by omega), dif_pos j.2]; field_simp
  have e2 : A.prod = l (Fin.last _) := by simpa [esymm_card] using e1 (Fin.last _)
  have p0 : A.prod ≠ 0 := by intro e; rw [← e2, e, zero_pow (by omega)] at h1; exact zero_ne_one h1
  have e3 : ∀ j : Fin (A.card + 1), r ^ (j * (A.card - j) : ℕ) * (A.map (·⁻¹)).esymm j = l' j := fun j => by
    apply mul_right_cancel₀ p0
    rw [mul_assoc, esymm_inv A (mt Multiset.prod_eq_zero p0) (by omega), e2, ← h2, ← e1, Fin.val_rev, Nat.add_sub_add_right, Nat.sub_sub_self (by omega), mul_comm (j : ℕ)]
  refine ⟨A, rfl, isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM, e2 ▸ h1⟩, fun j => ⟨e1 j, e3 j⟩, fun io => ?_⟩
  have rr : (starRingEnd ℂ) (io r) = io r := by
    have : io r ^ 2 = ((√q : ℝ) : ℂ) ^ 2 := by rw [← map_pow, hr, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e <;> simp [e]
  refine multiset_ext_of_esymm (by simp) fun j hj => ?_
  rw [Multiset.card_map] at hj
  have := h3 ⟨j, by omega⟩ io
  rw [← e1, ← e3, map_mul, map_mul, map_mul, map_pow, map_pow, rr, ← esymm_map_ringHom, ← esymm_map_ringHom, ← esymm_map_ringHom, Multiset.map_map, Multiset.map_map] at this
  exact mul_left_cancel₀ (by simp [r0]) this
end PadicSections.G.FunctionFieldLanglands.B2
