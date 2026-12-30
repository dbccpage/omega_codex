import Gln.ZilberPink.Siegel.GaloisAction.MarkingsIsogenyKey
import Gln.ZilberPink.Siegel.GaloisAction.ThetaSeries
set_option autoImplicit false

namespace AbelianUniformBounds.P.MarkedBlockSum
open Matrix SiegelZilberPink SiegelZilberPink.ThetaGaloisAction Sum
section
variable {ι κ μ ι' κ' μ' ι'' κ'' μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ κ'' ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def bl : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem blockSum_map {f : R → R'} (h : f 0 = 0) : (bl e e' A B).map f = bl e e' (A.map f) (B.map f) := by
  rw [bl, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, bl]
theorem blockSum_transpose : (bl e e' A B)ᵀ = bl e' e Aᵀ Bᵀ := by rw [bl, transpose_submatrix, fromBlocks_transpose]; rfl
theorem blockSum_add : bl e e' A B + bl e e' A' B' = bl e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem smul_blockSum (c : R) : c • bl e e' A B = bl e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem neg_blockSum : -bl e e' A B = bl e e' (-A) (-B) := by simpa using smul_blockSum e e' A B (-1)
theorem blockSum_zero₂ : bl e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [bl]
theorem dvd_blockSum_sub_blockSum {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (bl e e' A B - bl e e' A' B') i j := by
  rw [Matrix.sub_apply, bl, bl, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem blockSum_mul (C : Matrix ι' ι'' R) (D : Matrix κ' κ'' R) : bl e e' A B * bl e' e'' C D = bl e e'' (A * C) (B * D) := by
  simp [bl, fromBlocks_multiply]
theorem dot (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem vec (y : μ' → R) : (bl e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (bl e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [bl, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem blockSum_one : bl e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [bl]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : Pt g} {τ' : Pt g'}
def ee : SymplecticIndex g ⊕ SymplecticIndex g' ≃ SymplecticIndex G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem blockSum_fromBlocks {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    bl (ee ε) (ee ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (bl ε ε a a') (bl ε ε b b') (bl ε ε c c') (bl ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [bl, ee]
theorem J_eq_blockSum (R : Type) [CommRing R] : J (Fin G) R = bl (ee ε) (ee ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, blockSum_fromBlocks, ← neg_blockSum, blockSum_one, blockSum_zero₂]
variable (h : τ ∈ siegel g) (h' : τ' ∈ siegel g')
include h h'
theorem sg : bl ε ε τ τ' ∈ siegel G := by
  refine ⟨(blockSum_transpose _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [blockSum_map _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((blockSum_transpose _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [dot ε, (vec _ _ _ _ _).1, (vec _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem cxb : cx (bl ε ε τ τ') = bl (ee ε) (ee ε) (cx τ) (cx τ') := by
  have : (bl ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = bl ε ε _ _ := inv_eq_right_inv (by
    rw [blockSum_mul, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, blockSum_one])
  simp only [cx, blockSum_fromBlocks, blockSum_map _ _ _ _ Complex.zero_im, blockSum_map _ _ _ _ Complex.zero_re, this, blockSum_mul, blockSum_add, neg_blockSum]
theorem theta_blockSum (y : SymplecticIndex G → ℚ) : th (bl ε ε τ τ') y = th τ (y ∘ ee ε ∘ inl) * th τ' (y ∘ ee ε ∘ inr) := by
  rw [th_eq, th_eq, th_eq, thC, thC, thC, tsum_mul_tsum_of_summable_norm (term_summable h _) (term_summable h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (ex_add _ _)
  rw [dot ε, dot ε (_ - _), dot ε (_ ∘ inr), (vec _ _ _ _ _).1, (vec _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem mark {σ : ℂ ≃+* ℂ} {u : ℕ → Mat g ℤ} {u' : ℕ → Mat g' ℤ} (m : Mark σ τ τ u) (m' : Mark σ τ' τ' u') :
    Mark σ (bl ε ε τ τ') (bl ε ε τ τ') fun N => bl (ee ε) (ee ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', c0', v'⟩ := And.intro m.val m'.val
  refine ⟨sg ε m.src m'.src, sg ε m.src m'.src, fun N N' a b => dvd_blockSum_sub_blockSum _ _ _ _ _ _ (m.coh N N' a b) (m'.coh N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 c0', fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [J_eq_blockSum ε, blockSum_transpose, blockSum_mul, blockSum_mul, smul_blockSum]
    refine dvd_blockSum_sub_blockSum _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (ex_div_eq a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [theta_blockSum ε m.src m'.src, theta_blockSum ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ ee ε ∘ inl)).trans (by rw [← (vec (ee ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ ee ε ∘ inr)).trans (by rw [← (vec (ee ε) _ (u N') _ y).2]; rfl))
end AbelianUniformBounds.P.MarkedBlockSum
