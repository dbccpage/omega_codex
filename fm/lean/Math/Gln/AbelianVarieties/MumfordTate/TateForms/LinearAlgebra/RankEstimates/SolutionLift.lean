import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.MinorsModIdeal

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T


theorem field_matrix_rank_add_le {K m n : Type} [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin :=
    LinearMap.ext fun x => by simp [Matrix.add_mulVec]
  unfold Matrix.rank
  rw [e]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem matrix_rank_smul_of_ne_zero {K m n : Type} [Field K] [Fintype m] [Fintype n] {c : K} (hc : c ≠ 0)
    (A : Matrix m n K) : (c • A).rank = A.rank :=
  Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

theorem field_matrix_rank_neg {K m n : Type} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) :
    (-A).rank = A.rank := by
  rw [← neg_one_smul K A]; exact matrix_rank_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero) A

theorem field_matrix_rank_sub_le {K m n : Type} [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]; exact (field_matrix_rank_add_le _ _).trans (le_of_eq (by rw [field_matrix_rank_neg]))

theorem rank_le_rank_add_add_rank {K m n : Type} [Field K] [Fintype m] [Fintype n] (A B : Matrix m n K) :
    (A.rank : ℝ) ≤ (A + B).rank + B.rank := by
  have e : (A + B) + -B = A := by abel
  have := field_matrix_rank_add_le (A + B) (-B)
  rw [e, field_matrix_rank_neg] at this
  exact_mod_cast this

theorem rank_le_card_of_rows_eq_zero {K m n : Type} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K)
    (S : Finset m) (h : ∀ i ∉ S, ∀ j, A i j = 0) : A.rank ≤ S.card := by
  apply Matrix.rank_le_card_of_support_subset
  intro i hi
  by_contra hn
  exact hi (funext fun j => h i hn j)

theorem rank_le_of_rows_eq_zero_of_card_eq {K m n : Type} [Field K] [Fintype m] [Fintype n] {E : ℝ} (A : Matrix m n K)
    (S : Finset m) (r N : ℕ) (hS : S.card = N - r) (hr : r ≤ N) (hE : (N : ℝ) ≤ r + E)
    (hz : ∀ i ∉ S, ∀ j, A i j = 0) : (A.rank : ℝ) ≤ E := by
  have h1 := rank_le_card_of_rows_eq_zero A S hz
  have h3 : (A.rank : ℝ) ≤ (N : ℝ) - r := by
    rw [← Nat.cast_sub hr, ← hS]; exact_mod_cast h1
  linarith

theorem ensso_rank_blocks {K m n m' n' : Type} [Field K] [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] (A : Matrix m n K) (B : Matrix m' n' K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow m m' K K
  have key : (LinearMap.range (fromBlocks A 0 0 B).mulVecLin).map
      (e : ((m ⊕ m') → K) →ₗ[K] (m → K) × (m' → K)) =
      (LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin) := by
    ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Matrix.mulVecLin_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, hy⟩
      have h1 : (e ((fromBlocks A 0 0 B) *ᵥ x)).1 = u := by rw [hy]
      have h2 : (e ((fromBlocks A 0 0 B) *ᵥ x)).2 = w := by rw [hy]
      refine ⟨⟨fun j => x (Sum.inl j), ?_⟩, ⟨fun j => x (Sum.inr j), ?_⟩⟩
      · rw [← h1]; ext i; simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · rw [← h2]; ext i; simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro ⟨⟨x1, rfl⟩, ⟨x2, rfl⟩⟩
      refine ⟨_, ⟨Sum.elim x1 x2, rfl⟩, ?_⟩
      ext i <;> simp [e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  unfold Matrix.rank
  rw [← LinearEquiv.finrank_map_eq e, key, LinearEquiv.finrank_eq (Submodule.prodEquiv _ _),
    Module.finrank_prod]

theorem exists_row_supported_map_det_add_ne_zero {R K β : Type} [CommRing R] [Field K] [Fintype β] [DecidableEq β] (g : R →+* K)
    (T : Matrix β β R) : ∃ (D : Matrix β β R) (S : Finset β), S.card = card β - (T.map g).rank ∧
      (∀ i ∉ S, ∀ j, D i j = 0) ∧ ((T + D).map g).det ≠ 0 := by
  obtain ⟨a, b, hab⟩ := exists_minor (T.map g)
  set Sa : Finset β := (Finset.univ.map a)ᶜ with hSa
  set Sb : Finset β := (Finset.univ.map b)ᶜ with hSb
  have hca : Sa.card = card β - (T.map g).rank := by
    rw [hSa, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcb : Sb.card = card β - (T.map g).rank := by
    rw [hSb, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨σ⟩ : Nonempty (Sa ≃ Sb) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hca, hcb])⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix β β R, ∀ i j, D i j =
      if h : i ∈ Sa then (if j = (σ ⟨i, h⟩ : β) then 1 else 0) - T i j else 0 :=
    ⟨fun i j => if h : i ∈ Sa then (if j = (σ ⟨i, h⟩ : β) then 1 else 0) - T i j else 0,
      fun _ _ => rfl⟩
  refine ⟨D, Sa, hca, fun i hi j => by rw [hD, dif_neg hi], ?_⟩
  have hM : ∀ i j, ((T + D).map g) i j =
      if h : i ∈ Sa then (if j = (σ ⟨i, h⟩ : β) then 1 else 0) else g (T i j) := by
    intro i j
    rw [Matrix.map_apply, Matrix.add_apply, hD]
    split_ifs <;> simp
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨v, hv0, hv⟩ := hdet
  have hvb : ∀ j ∈ Sb, v j = 0 := by
    intro j hj
    obtain ⟨⟨i, hi⟩, hσ⟩ := σ.surjective ⟨j, hj⟩
    have hj' : (σ ⟨i, hi⟩ : β) = j := by rw [hσ]
    have h1 := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, hM, dif_pos hi, hj', Pi.zero_apply] at h1
    simpa using h1
  have hw : (T.map g).submatrix a b *ᵥ (fun s => v (b s)) = 0 := by
    funext t
    have h1 := congrFun hv (a t)
    have hat : a t ∉ Sa := by
      rw [hSa, Finset.mem_compl, not_not]; exact Finset.mem_map_of_mem a (Finset.mem_univ t)
    have e1 : ((T + D).map g *ᵥ v) (a t) = ∑ j, g (T (a t) j) * v j := by
      simp only [Matrix.mulVec, dotProduct, hM, dif_neg hat]
    rw [e1, Pi.zero_apply] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, Pi.zero_apply]
    refine Eq.trans ?_ h1
    have hsm := Finset.sum_map Finset.univ b (fun j => g (T (a t) j) * v j)
    rw [← hsm]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [hvb j (Finset.mem_compl.mpr hj), mul_zero]
  have hw0 : (fun s => v (b s)) = 0 := by
    by_contra hne
    exact hab ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨_, hne, hw⟩)
  apply hv0
  funext j
  by_cases hj : j ∈ Sb
  · exact hvb j hj
  · have : j ∈ Finset.univ.map b := by
      by_contra hn; exact hj (Finset.mem_compl.mpr hn)
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp this
    exact congrFun hw0 s

theorem exists_row_supported_det_add_ne_zero {K β : Type} [Field K] [Fintype β] [DecidableEq β] (T : Matrix β β K) :
    ∃ (D : Matrix β β K) (S : Finset β), S.card = card β - T.rank ∧
      (∀ i ∉ S, ∀ j, D i j = 0) ∧ (T + D).det ≠ 0 := by
  obtain ⟨D, S, h1, h2, h3⟩ := exists_row_supported_map_det_add_ne_zero (RingHom.id K) T
  have e : ∀ M : Matrix β β K, M.map (RingHom.id K) = M := fun M => by ext; simp
  rw [e] at h1 h3
  exact ⟨D, S, h1, h2, h3⟩

theorem ensso_key {K m n o : Type} [Field K] [Fintype m] [Fintype n] [Fintype o] {E : ℝ}
    (P : Matrix m o K) (T D : Matrix o o K) (Q : Matrix o n K) (W : Matrix o n K)
    (hW : (T + D) * W = Q) (hD : (D.rank : ℝ) ≤ E) (hE : (card o : ℝ) ≤ T.rank + E) :
    Sol E P T Q (P * W) := by
  unfold Sol
  refine ⟨hE, W, ?_, ?_⟩
  · have e : T * W - Q = -(D * W) := by rw [← hW, Matrix.add_mul]; abel
    rw [e, field_matrix_rank_neg]
    exact le_trans (by exact_mod_cast Matrix.rank_mul_le_left D W) hD
  · rw [sub_self, Matrix.rank_zero, Nat.cast_zero]; exact le_trans (Nat.cast_nonneg _) hD

variable {k ι κ β : Type} [Field k] [Fintype ι] [Fintype κ] [Fintype β] {E : ℝ} {P : Matrix κ β k} {T : Matrix β β k} {Q : Matrix β ι k}
theorem Sol.mono {θ} {E' : ℝ} (h : Sol E P T Q θ) (l : E ≤ E') : Sol E' P T Q θ := by
  obtain ⟨h1, W, h2, h3⟩ := h
  exact ⟨by linarith, W, h2.trans l, h3.trans l⟩
theorem Sol.ex (P : Matrix κ β k) (T : Matrix β β k) (Q : Matrix β ι k) : ∃ θ, Sol ((card β : ℝ) - T.rank) P T Q θ := by
  classical
  obtain ⟨D, S, hS, hDz, hdet⟩ := exists_row_supported_det_add_ne_zero T
  have hu : IsUnit (T + D).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨P * ((T + D)⁻¹ * Q), ensso_key P T D Q _ (Matrix.mul_nonsing_inv_cancel_left (T + D) Q hu) ?_
    (by linarith)⟩
  exact rank_le_of_rows_eq_zero_of_card_eq D S T.rank (card β) hS (Matrix.rank_le_card_width T) (by linarith) hDz
theorem Sol.uniq {θ θ'} (h : Sol E P T Q θ) (h' : Sol E P T Q θ') : ((θ - θ').rank : ℝ) ≤ 5 * E := by
  classical
  obtain ⟨hE, W, h1, h2⟩ := h
  obtain ⟨-, W', h1', h2'⟩ := h'
  obtain ⟨D, S, hS, hDz, hdet⟩ := exists_row_supported_det_add_ne_zero T
  have hD : (D.rank : ℝ) ≤ E :=
    rank_le_of_rows_eq_zero_of_card_eq D S T.rank (card β) hS (Matrix.rank_le_card_width T) hE hDz
  have eX : (T + D) * (W - W') = ((T * W - Q) - (T * W' - Q)) + D * (W - W') := by
    simp only [Matrix.add_mul, Matrix.mul_sub]; abel
  have hX : ((W - W').rank : ℝ) ≤ 3 * E := by
    rw [← Matrix.rank_mul_eq_right_of_det_ne_zero (T + D) (W - W') hdet, eX]
    have a1 := field_matrix_rank_add_le ((T * W - Q) - (T * W' - Q)) (D * (W - W'))
    have a2 := field_matrix_rank_sub_le (T * W - Q) (T * W' - Q)
    have a3 := Matrix.rank_mul_le_left D (W - W')
    have b1 : ((((T * W - Q) - (T * W' - Q)) + D * (W - W')).rank : ℝ) ≤
        (T * W - Q).rank + (T * W' - Q).rank + D.rank := by
      exact_mod_cast (a1.trans (add_le_add a2 a3))
    linarith
  have eθ : θ - θ' = ((θ - P * W) - (θ' - P * W')) + P * (W - W') := by
    simp only [Matrix.mul_sub]; abel
  rw [eθ]
  have c1 := field_matrix_rank_add_le ((θ - P * W) - (θ' - P * W')) (P * (W - W'))
  have c2 := field_matrix_rank_sub_le (θ - P * W) (θ' - P * W')
  have c3 := Matrix.rank_mul_le_right P (W - W')
  have d1 : ((((θ - P * W) - (θ' - P * W')) + P * (W - W')).rank : ℝ) ≤
      (θ - P * W).rank + (θ' - P * W').rank + (W - W').rank := by
    exact_mod_cast (c1.trans (add_le_add c2 c3))
  linarith
theorem Sol.border {θ} (h : Sol E P T Q θ) : |((fromBlocks T Q P 0).rank : ℝ) - card β - θ.rank| ≤ 8 * E := by
  classical
  have hE := h.1
  have hT := Matrix.rank_le_card_width T
  have hE0 : 0 ≤ E := by
    have : (T.rank : ℝ) ≤ card β := by exact_mod_cast hT
    linarith
  obtain ⟨D, S, hS, hDz, hdet⟩ := exists_row_supported_det_add_ne_zero T
  have hu : IsUnit (T + D).det := isUnit_iff_ne_zero.mpr hdet
  have hD : (D.rank : ℝ) ≤ E := rank_le_of_rows_eq_zero_of_card_eq D S T.rank (card β) hS hT hE hDz
  have hs : Sol E P T Q (P * ((T + D)⁻¹ * Q)) :=
    ensso_key P T D Q _ (Matrix.mul_nonsing_inv_cancel_left (T + D) Q hu) hD hE
  have hu5 := Sol.uniq h hs
  have u1 : fromBlocks (T + D) Q P 0 * fromBlocks 1 (-((T + D)⁻¹ * Q)) 0 (1 : Matrix ι ι k) =
      fromBlocks (T + D) 0 P (-(P * ((T + D)⁻¹ * Q))) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    all_goals first
      | (simp; done)
      | rw [Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left (T + D) Q hu, Matrix.mul_one, neg_add_cancel]
      | rw [Matrix.mul_neg, Matrix.zero_mul, add_zero]
      | rw [Matrix.neg_mul, Matrix.nonsing_inv_mul_cancel_right (T + D) P hu, Matrix.one_mul, neg_add_cancel]
  have u2 : fromBlocks (1 : Matrix β β k) 0 (-(P * (T + D)⁻¹)) (1 : Matrix κ κ k) *
      fromBlocks (T + D) 0 P (-(P * ((T + D)⁻¹ * Q))) = fromBlocks (T + D) 0 0 (-(P * ((T + D)⁻¹ * Q))) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    all_goals first
      | (simp; done)
      | rw [Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left (T + D) Q hu, Matrix.mul_one, neg_add_cancel]
      | rw [Matrix.mul_neg, Matrix.zero_mul, add_zero]
      | rw [Matrix.neg_mul, Matrix.nonsing_inv_mul_cancel_right (T + D) P hu, Matrix.one_mul, neg_add_cancel]
  have e1 : fromBlocks (1 : Matrix β β k) 0 (-(P * (T + D)⁻¹)) (1 : Matrix κ κ k) *
      (fromBlocks (T + D) Q P 0 * fromBlocks 1 (-((T + D)⁻¹ * Q)) 0 (1 : Matrix ι ι k)) =
      fromBlocks (T + D) 0 0 (-(P * ((T + D)⁻¹ * Q))) := by
    rw [u1, u2]
  have d1 : (fromBlocks (1 : Matrix β β k) 0 (-(P * (T + D)⁻¹)) (1 : Matrix κ κ k)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have d2 : (fromBlocks (1 : Matrix β β k) (-((T + D)⁻¹ * Q)) 0 (1 : Matrix ι ι k)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₂₁]; simp
  have hN0 : (fromBlocks (T + D) Q P 0).rank = card β + (P * ((T + D)⁻¹ * Q)).rank := by
    rw [← Matrix.rank_mul_eq_left_of_det_ne_zero _ (fromBlocks (T + D) Q P 0) d2,
      ← Matrix.rank_mul_eq_right_of_det_ne_zero _
        (fromBlocks (T + D) Q P 0 * fromBlocks 1 (-((T + D)⁻¹ * Q)) 0 (1 : Matrix ι ι k)) d1, e1,
      ensso_rank_blocks, field_matrix_rank_neg, Matrix.rank_of_det_ne_zero hdet]
  have hN : ((fromBlocks (T + D) Q P 0).rank : ℝ) = card β + (P * ((T + D)⁻¹ * Q)).rank := by
    exact_mod_cast hN0
  have eN : fromBlocks T Q P 0 + fromBlocks D 0 0 (0 : Matrix κ ι k) = fromBlocks (T + D) Q P 0 := by
    rw [Matrix.fromBlocks_add]; simp
  have hF : (fromBlocks D 0 0 (0 : Matrix κ ι k)).rank = D.rank := by
    rw [ensso_rank_blocks, Matrix.rank_zero, add_zero]
  have r1 : ((fromBlocks (T + D) Q P 0).rank : ℝ) ≤ (fromBlocks T Q P 0).rank + D.rank := by
    rw [← eN, ← hF]; exact_mod_cast field_matrix_rank_add_le _ _
  have r2 := rank_le_rank_add_add_rank (fromBlocks T Q P 0) (fromBlocks D 0 0 (0 : Matrix κ ι k))
  rw [eN, hF] at r2
  have r3 := rank_le_rank_add_add_rank (P * ((T + D)⁻¹ * Q)) (θ - P * ((T + D)⁻¹ * Q))
  have e3 : P * ((T + D)⁻¹ * Q) + (θ - P * ((T + D)⁻¹ * Q)) = θ := by abel
  rw [e3] at r3
  have r4 := field_matrix_rank_add_le (P * ((T + D)⁻¹ * Q)) (θ - P * ((T + D)⁻¹ * Q))
  rw [e3] at r4
  have r4' : (θ.rank : ℝ) ≤ (P * ((T + D)⁻¹ * Q)).rank + (θ - P * ((T + D)⁻¹ * Q)).rank := by
    exact_mod_cast r4
  rw [abs_le]
  constructor <;> linarith

theorem rank_det_smul_sub_adjugate_le {R K m n o : Type} [CommRing R] [Field K] [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq o] (φ : R →+* K) (P : Matrix m o R) (T D : Matrix o o R) (Q : Matrix o n R) {E : ℝ}
    (hc : φ (T + D).det ≠ 0) (hD : ((D.map φ).rank : ℝ) ≤ E) (θ : Matrix m n K)
    (hθ : Sol E (P.map φ) (T.map φ) (Q.map φ) θ) :
    ((φ (T + D).det • θ - (P * (T + D).adjugate * Q).map φ).rank : ℝ) ≤ 5 * E := by
  have hmA : (T + D).map φ = T.map φ + D.map φ := by ext i j; simp
  have hAd : (T + D).map φ * (T + D).adjugate.map φ = φ (T + D).det • (1 : Matrix o o K) := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  set c := φ (T + D).det with hcdef
  have hW : (T.map φ + D.map φ) * (c⁻¹ • ((T + D).adjugate.map φ * Q.map φ)) = Q.map φ := by
    rw [← hmA, Matrix.mul_smul, ← Matrix.mul_assoc, hAd, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hs := ensso_key (P.map φ) (T.map φ) (D.map φ) (Q.map φ) _ hW hD hθ.1
  have hu := Sol.uniq hθ hs
  have eq : c • θ - (P * (T + D).adjugate * Q).map φ =
      c • (θ - P.map φ * (c⁻¹ • ((T + D).adjugate.map φ * Q.map φ))) := by
    rw [smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.map_mul,
      Matrix.map_mul, Matrix.mul_assoc]
  rw [eq, matrix_rank_smul_of_ne_zero hc]
  exact hu

theorem Sol.lift {R L : Type} [CommRing R] [Field L] (f : R →+* L) (hf : Function.Injective f) (g : R →+* k)
    (P : Matrix κ β R) (T : Matrix β β R) (Q : Matrix β ι R) : ∃ (c : R) (θ₀ : Matrix κ ι R), g c ≠ 0 ∧ ∀ (E : ℝ) θ θ',
      Sol E (P.map f) (T.map f) (Q.map f) θ → Sol E (P.map g) (T.map g) (Q.map g) θ' →
      ((f c • θ - θ₀.map f).rank : ℝ) ≤ 5 * E ∧ ((g c • θ' - θ₀.map g).rank : ℝ) ≤ 5 * E := by
  classical
  obtain ⟨D, S, hS, hDz, hdet⟩ := exists_row_supported_map_det_add_ne_zero g T
  have hgc : g (T + D).det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]; exact hdet
  refine ⟨(T + D).det, P * (T + D).adjugate * Q, hgc, fun E θ θ' h h' => ?_⟩
  have hE' := h'.1
  have hT := Matrix.rank_le_card_width (T.map g)
  have hDf : ((D.map f).rank : ℝ) ≤ E :=
    rank_le_of_rows_eq_zero_of_card_eq (D.map f) S _ _ hS hT hE' (fun i hi j => by simp [hDz i hi j])
  have hDg : ((D.map g).rank : ℝ) ≤ E :=
    rank_le_of_rows_eq_zero_of_card_eq (D.map g) S _ _ hS hT hE' (fun i hi j => by simp [hDz i hi j])
  have hfc : f (T + D).det ≠ 0 := by
    intro h0; apply hgc; rw [hf (h0.trans (map_zero f).symm), map_zero]
  exact ⟨rank_det_smul_sub_adjugate_le f P T D Q hfc hDf θ h, rank_det_smul_sub_adjugate_le g P T D Q hgc hDg θ' h'⟩

end MumfordTateTateForms.N
