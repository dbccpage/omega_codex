import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts Module

variable {K K' I W l m n : Type} [Field K] [Field K'] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  [Fintype l] [Fintype m] [Fintype n]

theorem rank_add (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank; rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_of_range {A : Matrix m n K} {B : Matrix m l K} (h : ∀ x, ∃ y, B *ᵥ y = A *ᵥ x) : A.rank ≤ B.rank :=
  Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ h x

theorem rank_swap (A B : Matrix m n K) : (A - B).rank ≤ (B - A).rank :=
  rank_of_range fun x => ⟨-x, by rw [mulVec_neg, ← neg_mulVec, neg_sub]⟩

theorem rank_null (A : Matrix m n K) : A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans (by simp)

theorem rank_of_ker {A : Matrix m n K} {B : Matrix l n K} (h : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0) : A.rank ≤ B.rank := by
  have := Submodule.finrank_mono (s := LinearMap.ker B.mulVecLin) (t := LinearMap.ker A.mulVecLin) h
  have := rank_null A
  have := rank_null B
  omega

theorem range_of_rank {A : Matrix m n K} {B : Matrix m l K} (h : (fromCols A B).rank ≤ A.rank) (x) :
    ∃ y, A *ᵥ y = B *ᵥ x := by
  have : LinearMap.range A.mulVecLin = LinearMap.range (fromCols A B).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le (fun _ ⟨x, e⟩ => ⟨Sum.elim x 0, by simp [← e]⟩) h
  exact this.ge ⟨Sum.elim 0 x, by simp⟩

theorem ker_of_rank {A : Matrix m n K} {B : Matrix l n K} (h : (fromRows A B).rank ≤ A.rank) {x} (hx : A *ᵥ x = 0) :
    B *ᵥ x = 0 := by
  rw [← rank_transpose, ← rank_transpose A, transpose_fromRows] at h
  refine dotProduct_eq_zero _ fun u => ?_
  obtain ⟨y, e⟩ := range_of_rank h u
  rw [mulVec_transpose, mulVec_transpose] at e
  rw [dotProduct_comm, dotProduct_mulVec, ← e, ← dotProduct_mulVec, hx, dotProduct_zero]

section
variable (G H : Matrix (I ⊕ W) (I ⊕ W) K) (t : W → K)

def den : Matrix W W K := 1 + diagonal t * G.toBlocks₂₂

noncomputable def mid : Matrix W W K := (den G t)⁻¹ * diagonal t

noncomputable def sl : Matrix I I K := G.toBlocks₁₁ - G.toBlocks₁₂ * mid G t * G.toBlocks₂₁

theorem one_add_eq : 1 + diagonal (Sum.elim 0 t) * G = fromBlocks 1 0 (diagonal t * G.toBlocks₂₁) (den G t) := by
  ext (a | a) (b | b) <;> simp [den, Matrix.one_apply, toBlocks₂₁, toBlocks₂₂]

theorem ev_eq : ev (pminor G) (Sum.elim 0 t) = (den G t).det := by simp [ev_pminor, one_add_eq]

variable {G H t}

theorem pminor_sl (h : (den G t).det ≠ 0) : pminor (sl G t) = part Sum.inl (slope (pminor G) (Sum.elim 0 t)) := by
  rw [slope_pminor (by rw [ev_eq]; exact h.isUnit), part_pminor_eq_pminor_submatrix Sum.inl_injective, matrixResolventSlope, one_add_eq,
    inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (by simp [isUnit_iff_isUnit_det, h])]
  congr 1
  nth_rw 2 [← fromBlocks_toBlocks G]
  ext a b
  simp [fromBlocks_multiply, sl, mid, Matrix.mul_assoc, sub_eq_add_neg]

theorem sl_sub (h : (den G t).det ≠ 0) (h' : (den H t).det ≠ 0) : sl G t - sl H t =
    fromCols (1 : Matrix I I K) (-(G.toBlocks₁₂ * mid G t)) *
      ((G - H) * fromRows (1 : Matrix I I K) (-(mid H t * H.toBlocks₂₁))) := by
  have k : mid G t * (G.toBlocks₂₂ - H.toBlocks₂₂) * mid H t = mid H t - mid G t := by
    rw [mid, mul_assoc _ (diagonal t), show diagonal t * (G.toBlocks₂₂ - H.toBlocks₂₂) = den G t - den H t by simp [den, mul_sub],
      mul_sub, nonsing_inv_mul _ h.isUnit, sub_mul, one_mul, mul_assoc, mid, mul_nonsing_inv_cancel_left _ _ h'.isUnit]
  replace k := congrArg (G.toBlocks₁₂ * · * H.toBlocks₂₁) k
  rw [show G - H = fromBlocks (G.toBlocks₁₁ - H.toBlocks₁₁) (G.toBlocks₁₂ - H.toBlocks₁₂) (G.toBlocks₂₁ - H.toBlocks₂₁)
    (G.toBlocks₂₂ - H.toBlocks₂₂) from (fromBlocks_toBlocks _).symm, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [sl, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc] at k ⊢
  linear_combination (norm := abel) -k

theorem gauge_eq (d : W → K) (A : Matrix W W K) : gauge d A = diagonal d * A * diagonal d⁻¹ := by
  ext; simp [gauge, div_eq_mul_inv]

theorem sl_gauge {d : W → K} (hd : ∀ y, d y ≠ 0) :
    (den (gauge (Sum.elim 1 d) G) t).det = (den G t).det ∧ sl (gauge (Sum.elim 1 d) G) t = sl G t := by
  have e : diagonal d * diagonal d⁻¹ = 1 := by simp [hd]
  have e0 : den (gauge (Sum.elim 1 d) G) t = diagonal d * den G t * diagonal d⁻¹ := by
    rw [den, den, mul_add, add_mul, mul_one, e]; congr 1
    ext; simp [gauge, toBlocks₂₂]; ring
  have e1 : mid (gauge (Sum.elim 1 d) G) t = gauge d (mid G t) := by
    rw [mid, e0, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv e, inv_eq_right_inv e]
    ext; simp [gauge, mid]; ring
  refine ⟨by rw [e0, det_mul_right_comm, e, one_mul], ?_⟩
  rw [sl, sl, e1]; congr 1 <;> ext a b
  · simp [gauge, toBlocks₁₁]
  · simp only [mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [gauge, toBlocks₁₂, toBlocks₂₁]; field_simp [hd x, hd y]

variable {S : Sp K K'} {G' : Matrix (I ⊕ W) (I ⊕ W) K'} {t' : W → K'}

theorem Sp.M.den (h : S.M G G') (k : ∀ y, S.R (t y) (t' y)) : S.M (den G t) (den G' t') :=
  (Sp.M.diagonal fun _ => .one).add ((Sp.M.diagonal k).mul (h.submatrix .inr .inr))

theorem Sp.M.den_ne (h : S.M G G') (k : ∀ y, S.R (t y) 0) : (TwistRankBound.den G t).det ≠ 0 := (h.den k).det.ne_zero (by simp [TwistRankBound.den])

theorem Sp.M.sl (h : S.M G G') (k : ∀ y, S.R (t y) (t' y)) (n : (TwistRankBound.den G' t').det ≠ 0) : S.M (sl G t) (sl G' t') :=
  (h.submatrix .inl .inl).sub (((h.submatrix .inl .inr).mul (((h.den k).inv n).mul (.diagonal k))).mul (h.submatrix .inr .inl))

end

variable {G : Pair (I ⊕ W) K}

variable (G) in
def Low (t : Bool → W → K) : Prop :=
  (∀ e, (den (G e) (t e)).det ≠ 0) → (diff fun e => sl (G e) (t e)).rank ≤ (diff G).toBlocks₁₁.rank

variable (G) in
def Free : Prop := ∀ x, ∃ v, (diff G).toBlocks₁₁ *ᵥ v = 0 ∧ (G false).toBlocks₂₁ *ᵥ v = x

theorem Free.eq_zero (h : Free fun e => (G e)ᵀ) {x}
    (hx : (G false).toBlocks₁₂ *ᵥ x ∈ LinearMap.range (diff G).toBlocks₁₁.mulVecLin) : x = 0 := by
  refine dotProduct_eq_zero _ fun y => ?_
  obtain ⟨v, h1 : (diff G).toBlocks₁₁ᵀ *ᵥ v = 0, h2 : (G false).toBlocks₁₂ᵀ *ᵥ v = y⟩ := h y
  obtain ⟨z, e⟩ := hx
  rw [← h2, dotProduct_mulVec, vecMul_transpose, ← e, mulVecLin_apply, ← vecMul_transpose, ← dotProduct_mulVec, h1,
    dotProduct_zero]

variable [Uncountable K]

theorem deriv {t : Bool → W → K} (h : ∀ x : K, Low G (x • t)) {v} (hv : (diff G).toBlocks₁₁ *ᵥ v = 0) :
    (diff fun e => (G e).toBlocks₁₂ * diagonal (t e) * (G e).toBlocks₂₁) *ᵥ v ∈
      LinearMap.range (diff G).toBlocks₁₁.mulVecLin := by
  obtain ⟨x, S, hx, x0, hS⟩ := Sp.exists_small (Sum.elim (ents G) (Sum.elim t.uncurry v))
  have sG : ∀ e, S.M (G e) (G e) := fun e a b => hS (.inl (e, a, b))
  have st : ∀ e y, S.R (t e y) (t e y) := fun e y => hS (.inr (.inl (e, y)))
  have s0 : ∀ e y, S.R ((x • t e) y) 0 := fun e y => by simpa using x0.mul (st e y)
  let E (e) := (G e).toBlocks₁₂ * ((den (G e) (x • t e))⁻¹ * diagonal (t e)) * (G e).toBlocks₂₁
  set E₀ := fun e => (G e).toBlocks₁₂ * diagonal (t e) * (G e).toBlocks₂₁
  have sE : ∀ e, S.M (E e) (E₀ e) := fun e => (((sG e).submatrix .inl .inr).mul (by
    simpa [den] using (((sG e).den (s0 e)).inv (by simp [den])).mul (.diagonal (st e)))).mul ((sG e).submatrix .inr .inl)
  have r := h x fun e => (sG e).den_ne (s0 e)
  rw [show (diff fun e => sl (G e) ((x • t) e)) = (diff G).toBlocks₁₁ - x • diff E by
    change _ = (G false).toBlocks₁₁ - (G true).toBlocks₁₁ - _
    simp only [diff, sl, mid, E, Pi.smul_apply, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]; module] at r
  have s : S.M (fromCols ((diff G).toBlocks₁₁ - x • diff E) (diff E * replicateCol Unit v))
      (fromCols (diff G).toBlocks₁₁ (diff E₀ * replicateCol Unit v)) := by
    rintro a (b | b)
    · have := ((sG false).sub (sG true) (.inl a) (.inl b)).sub (x0.mul ((sE false).sub (sE true) a b))
      rwa [zero_mul, sub_zero] at this
    · exact ((sE false).sub (sE true)).mul (H := replicateCol Unit v) (H' := replicateCol Unit v)
        (fun i _ => hS (.inr (.inr i))) a b
  have c : ∀ z : Unit → K, replicateCol Unit v *ᵥ z = z () • v := fun z => by ext; simp [mulVec, mul_comm]
  have := range_of_rank (s.rank_le.trans ((rank_of_range fun z => ⟨z ∘ .inl - (z (.inr ()) / x) • v, by
    rw [fromCols_mulVec, ← mulVec_mulVec, c, mulVec_sub, mulVec_smul, sub_mulVec _ _ v, hv, smul_mulVec]
    simp [smul_smul, hx, mulVec_smul]⟩).trans r)) 1
  rwa [← mulVec_mulVec, c, Pi.one_apply, one_smul] at this

theorem eq_of_low {t : Bool → W → K} (h : ∀ x : K, Low G (x • t)) (f : Free G) (f' : Free fun e => (G e)ᵀ)
    (r : (diff G).rank ≤ (diff G).toBlocks₁₁.rank) : t false = t true := by
  obtain ⟨v, hv, e⟩ := f 1
  have h1 : ((G false).toBlocks₂₁ - (G true).toBlocks₂₁) *ᵥ v = 0 := ker_of_rank (by
    refine (congrArg Matrix.rank ?_).trans_le ((rank_submatrix_le _ id Sum.inl).trans r); ext (a | a) b <;> rfl) hv
  have h2 : ((G false).toBlocks₁₂ - (G true).toBlocks₁₂) *ᵥ t true ∈ LinearMap.range (diff G).toBlocks₁₁.mulVecLin :=
    range_of_rank (A := (diff G).toBlocks₁₁) (by refine (congrArg Matrix.rank ?_).trans_le ((rank_submatrix_le _ Sum.inl id).trans r); ext a (b | b) <;> rfl) _
  rw [sub_mulVec, sub_eq_zero, e] at h1
  refine sub_eq_zero.1 (f'.eq_zero ?_)
  convert sub_mem (deriv h hv) h2 using 1
  have : ∀ e, diagonal (t e) *ᵥ 1 = t e := fun e => by ext; simp [mulVec_diagonal]
  simp only [diff, sub_mulVec, ← mulVec_mulVec, e, ← h1, this, mulVec_sub]; abel

theorem exists_gauge (h : ∀ t, Low G fun _ => t) (f : Free G) (f' : Free fun e => (G e)ᵀ) :
    ∃ d : W → K, (∀ y, d y ≠ 0) ∧ (G false - gauge (Sum.elim 1 d) (G true)).rank ≤ (diff G).toBlocks₁₁.rank := by
  set D := (diff G).toBlocks₁₁
  have key : ∀ y v, D *ᵥ v = 0 → ((G false).toBlocks₂₁ *ᵥ v) y • (G false).toBlocks₁₂.col y -
      ((G true).toBlocks₂₁ *ᵥ v) y • (G true).toBlocks₁₂.col y ∈ LinearMap.range D.mulVecLin := fun y v hv => by
    have : ∀ z : W → K, diagonal (Pi.single y 1) *ᵥ z = Pi.single y (z y) := fun z => by
      ext a; by_cases e : a = y <;> simp [mulVec_diagonal, e]
    convert deriv (G := G) (t := fun _ => Pi.single y 1) (fun x => by rw [Pi.smul_def]; exact h _) hv using 1
    simp only [diff, sub_mulVec, ← mulVec_mulVec, this, mulVec_single, op_smul_eq_smul]
  have ind : ∀ y (c : K), c • (G false).toBlocks₁₂.col y ∈ LinearMap.range D.mulVecLin → c = 0 := fun y c hc => by
    simpa using f'.eq_zero (x := Pi.single y c) (by rwa [mulVec_single, op_smul_eq_smul])
  obtain ⟨c, k1⟩ : ∃ c : W → K, ∀ y, (G false).toBlocks₁₂.col y - c y • (G true).toBlocks₁₂.col y ∈
      LinearMap.range D.mulVecLin := by
    obtain ⟨v, hv, e⟩ := f 1
    exact ⟨(G true).toBlocks₂₁ *ᵥ v, fun y => by simpa only [e, Pi.one_apply, one_smul] using key y v hv⟩
  have c0 : ∀ y, c y ≠ 0 := fun y e => one_ne_zero (ind y 1 (by simpa [e] using k1 y))
  have d0 : ∀ y, c⁻¹ y ≠ 0 := fun y => inv_ne_zero (c0 y)
  refine ⟨c⁻¹, d0, ?_⟩
  obtain ⟨x, S, hx, x0, hS⟩ := Sp.exists_small (ents G)
  have n : ∀ e, (den (G e) fun _ => x).det ≠ 0 := fun e => Sp.M.den_ne (G' := G e) (fun a b => hS (e, a, b)) fun _ => x0
  obtain ⟨g1, g2⟩ := sl_gauge (G := G true) (t := fun _ => x) d0
  refine le_trans ?_ (h _ n)
  change _ ≤ (sl (G false) _ - sl (G true) _).rank
  have n' := g1 ▸ n true
  rw [← g2, sl_sub (n false) n']
  obtain ⟨A, B, F, e, hA, hB⟩ : ∃ A B F, G false - gauge (Sum.elim 1 c⁻¹) (G true) = fromBlocks D A B F ∧
      LinearMap.range A.mulVecLin ≤ LinearMap.range D.mulVecLin ∧ ∀ v, D *ᵥ v = 0 → B *ᵥ v = 0 := by
    refine ⟨of fun a y => G false (.inl a) (.inr y) - c y * G true (.inl a) (.inr y),
      (G false).toBlocks₂₁ - diagonal c⁻¹ * (G true).toBlocks₂₁, (G false - gauge (Sum.elim 1 c⁻¹) (G true)).toBlocks₂₂,
      ?_, ?_, fun v hv => funext fun y => ?_⟩
    · ext (a | a) (b | b) <;> simp [D, diff, gauge, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, mul_comm]
    · rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]; exact k1
    · have := ind y (c y * ((G false).toBlocks₂₁ *ᵥ v) y - ((G true).toBlocks₂₁ *ᵥ v) y) (by
        convert sub_mem (Submodule.smul_mem _ (c y) (key y v hv))
          (Submodule.smul_mem _ (((G true).toBlocks₂₁ *ᵥ v) y) (k1 y)) using 1
        module)
      rw [sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, ← sub_eq_zero.1 this]; simp [c0]
  have um : ∀ H : Matrix (I ⊕ W) (I ⊕ W) K, (den H fun _ => x).det ≠ 0 → IsUnit (mid H fun _ => x) := fun H a => by
    simp [isUnit_iff_isUnit_det, mid, a, hx]
  generalize gauge (Sum.elim 1 c⁻¹) (G true) = H at e n'
  have eB : (G false).toBlocks₂₁ - H.toBlocks₂₁ = B := congrArg toBlocks₂₁ e
  rw [e]
  refine le_trans (rank_of_range fun z => ?_)
    (rank_of_ker (A := fromBlocks D A B F * fromRows (1 : Matrix I I K) (-(mid H (fun _ => x) * H.toBlocks₂₁))) fun z hz => ?_)
  · obtain ⟨s, hs⟩ := mulVec_surjective_iff_isUnit.2 (um H n') (-(z ∘ .inr))
    obtain ⟨v, hv, e⟩ := f (s - H.toBlocks₂₁ *ᵥ z ∘ .inl)
    have := hB v hv
    rw [← eB, sub_mulVec, sub_eq_zero, e] at this
    refine ⟨z ∘ .inl + v, ?_⟩
    rw [← mulVec_mulVec, fromRows_mulVec, one_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, ← this, add_sub_cancel, hs]
    simp [fromBlocks_mulVec, mulVec_add, hB v hv, show D *ᵥ v = 0 from hv]
  · simp only [← mulVec_mulVec, fromBlocks_mulVec, fromCols_mulVec_sumElim, one_mulVec, neg_mulVec, add_neg_eq_zero] at hz ⊢
    have := f'.eq_zero ((congrArg (· ∈ LinearMap.range D.mulVecLin) hz).mp (add_mem ⟨_, rfl⟩ (hA ⟨_, rfl⟩)))
    rw [hz, mulVec_injective_iff_isUnit.2 (um _ (n false)) (this.trans (mulVec_zero _).symm)]; simp

end ArtinSoluble.G.TwistRankBound
