import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IntegralStability

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
open Classical PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
section
variable {K ι : Type} [Field K] [Fintype ι] {W : LeveledPartitionPartyModel K} {d : ι → ℕ} {k : ℕ} {Y : W.M.Sub ι}
def IsDyadicBlockInvariant (d : ι → ℕ) (k : ℕ) (Y : W.M.Sub ι) : Prop := ∀ c, Y.map (pj K fun a => d a / 2 ^ k = c) ≤ Y
def ct (E : ι → Prop) (Y : W.M.Sub ι) : W.M.Sub ι := Y ⊓ zr W E ⊔ Y.map (pj K E)
theorem dv (n k : ℕ) : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
theorem mem_of_forall_apply_eq₂ {x y} (h : x ∈ Y.1) (e : ∀ a, y a = x a) : y ∈ Y.1 := (funext e : y = x) ▸ h
theorem dyadicInterval_of_lt_pow (h : ∀ a, d a < 2 ^ k) : IsDyadicBlockInvariant d k Y := by
  rintro c _ ⟨x, hx, rfl⟩
  by_cases e : 0 = c
  · refine mem_of_forall_apply_eq₂ (hx) fun a => ?_; simp [act_projection_apply, Nat.div_eq_of_lt (h a), e]
  · refine mem_of_forall_apply_eq₂ (Y.1.zero_mem) fun a => ?_; simp [act_projection_apply, Nat.div_eq_of_lt (h a), e]
theorem IsDyadicBlockInvariant.ct (h : IsDyadicBlockInvariant d (k + 1) Y) : IsDyadicBlockInvariant d k (ct (fun a => d a / 2 ^ k % 2 = 0) Y) := fun c => by
  rw [Gw.ct, Sub.map_sup]
  refine sup_le_sup ?_ ?_
  · rintro _ ⟨x, ⟨hx, z⟩, rfl⟩
    replace z := mem_vanishingSub.1 z
    refine ⟨?_, mem_vanishingSub.2 fun a e => by rw [act_projection_apply, z a e, ite_self]⟩
    by_cases e : c % 2 = 0
    · refine mem_of_forall_apply_eq₂ (Y.1.zero_mem) fun a => ?_
      rw [act_projection_apply]; split_ifs with k
      exacts [z a (k ▸ e), rfl]
    · refine mem_of_forall_apply_eq₂ (h (c / 2) ⟨x, hx, rfl⟩) fun a => ?_
      simp only [act_projection_apply, dv]; split_ifs with k k' k'
      exacts [rfl, by omega, (z a (by omega)).symm, rfl]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    by_cases e : c % 2 = 0
    · refine ⟨_, h (c / 2) ⟨x, hx, rfl⟩, funext fun a => ?_⟩
      simp only [act_projection_apply, dv]; split_ifs <;> first | rfl | omega
    · refine mem_of_forall_apply_eq₂ (Submodule.zero_mem _) fun a => ?_
      simp only [act_projection_apply]; split_ifs <;> first | rfl | omega
theorem IsDyadicBlockInvariant.pc (h : IsDyadicBlockInvariant d (k + 1) Y) (c) : pc d c Y ≤ pc d c (Gw.ct (fun a => d a / 2 ^ k % 2 = 0) Y) := fun y hy => by
  obtain ⟨x, hx, z, e⟩ := mem_gradedPiece.1 hy
  by_cases p : c / 2 ^ k % 2 = 0
  · refine mem_gradedPiece.2 ⟨_, Submodule.mem_sup_right ⟨x, hx, rfl⟩, fun a l => by rw [act_projection_apply, z a l, ite_self], fun a => ?_⟩
    rw [e, act_projection_apply]; split_ifs with k k'
    exacts [rfl, (k' (k ▸ p)).elim, rfl]
  · refine mem_gradedPiece.2 ⟨_, Submodule.mem_sup_left ⟨h (c / 2 ^ (k + 1)) ⟨x, hx, rfl⟩, mem_vanishingSub.2 fun a l => ?_⟩,
      fun a l => by rw [act_projection_apply, z a l, ite_self], fun a => ?_⟩
    · rw [act_projection_apply]; split_ifs with q
      · rw [dv, dv] at q
        exact z a (Nat.lt_of_div_lt_div (c := 2 ^ k) (by omega))
      · rfl
    · rw [e, act_projection_apply]; split_ifs with k k'
      exacts [rfl, (k' (k ▸ rfl)).elim, rfl]
theorem graded_map_projection_le (c) : (grS d 1 Y).map (pj K (d · = c)) ≤ pc d c Y := Sub.map_le_iff.2 (iSup_le fun a => Sub.map_le_iff.1 (by
  rw [show rn ((1 : ι → GG Name) a) (pc d (d a) Y) = _ from W.act.one _ _]
  rintro _ ⟨y, hy, rfl⟩
  have z := mem_vanishingSub.1 (graded_piece_le_vanishing hy)
  by_cases e : d a = c
  · refine mem_of_forall_apply_eq₂ (e ▸ hy) fun i => ?_
    rw [act_projection_apply]; split_ifs with k
    exacts [rfl, (z i (e ▸ k)).symm]
  · refine mem_of_forall_apply_eq₂ (Submodule.zero_mem _) fun i => ?_
    rw [act_projection_apply]; split_ifs with k
    exacts [z i (k ▸ Ne.symm e), rfl]))
theorem length_sup_map_projection {E : ι → Prop} {Z : W.M.Sub ι} (h : Z ≤ zr W E) : lg (Z ⊔ Y.map (pj K E) : W.M.Sub ι) = lg Z + lg (Y.map (pj K E) : W.M.Sub ι) := by
  rw [← length_modular₂, show Z ⊓ Y.map (pj K E) = ⊥ from bot_unique ?_, length_bot₂, add_zero]
  rintro _ ⟨a, y, -, rfl⟩
  funext i
  have := mem_vanishingSub.1 (h a) i
  rw [act_projection_apply] at this ⊢
  split_ifs at this ⊢ with k
  exacts [this k, rfl]
theorem map_dif' (Y Z : W.M.Sub ι) : (Y.oplus Z).map (intCastMatrix₂ K (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ))) ≤ Y ⊔ Z := by
  rintro _ ⟨x, ⟨a, b⟩, rfl⟩
  refine mem_of_forall_apply_eq₂ (sub_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right b)) fun i => ?_
  simp [act_apply, intCastMatrix₂, one_apply, ite_smul, sub_eq_add_neg]
theorem blockMatrix_submatrix {β β' ν : Type} [Fintype β] [Fintype ν] (q : Matrix β' β K) (i : ν) : (bk q (ι × ν)).submatrix (fun p => ((p.1, i), p.2)) id =
    bk q ι * intCastMatrix₂ K (sel ℤ fun p : ι × β => ((p.1, i), p.2)) := by
  ext x ⟨⟨a, j⟩, b⟩
  rw [block_matrix_mul_apply]
  by_cases e : a = x.1 ∧ j = i <;> simp [bk, intCastMatrix₂, sel, e, @eq_comm _ x.1, @eq_comm _ i]
end
variable {A : Arith}
theorem tau_dif {dg : Degree A} {C : ℝ} (T : TauLaws dg) (H : HtLaws dg C) {ι : Type} [Fintype ι]
    {S S' : A.M.Sub ι} {Q : Form ι} (hS : A.Word S) (hS' : A.Word S') (hQ : Q.PosDef) :
    A.tau (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) (Arith.subDirectSum S S') +
      HeightForForm dg (S ⊔ S') Q + HeightForForm dg (S ⊓ S') Q ≤ HeightForForm dg S Q + HeightForForm dg S' Q + 40 * C * mu (card ι) := by
  have p3 := posDef_orthogonalSumForm hQ hQ
  have w := Arith.word_osum_of_word hS hS'
  have wi := Arith.word_inf hS hS'
  have h1 := H.gate (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) (S.oplus S') _ Q 1 w p3 hQ (fun x => by
    rw [re_dif, orthogonalSumForm_apply]
    nlinarith [sub_le_two hQ.nonneg (fun i => x (.inl i)) (fun i => x (.inr i)), four_le_exp,
      hQ.nonneg (fun i => x (.inl i)), hQ.nonneg (fun i => x (.inr i))])
  have h2 := T.int (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) _ w
  rw [cast_dif] at h2
  rw [map_dif, ker_dif] at h1
  have di : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)).mulVec := fun x y e => by
    funext i; simpa using congrFun e (.inl i)
  have h3 := H.inj _ (S ⊓ S') _ wi p3 di
  have h4 := T.split (fromRows (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (fromCols 1 0) _ wi
    (by simp [fromCols_mul_fromRows])
  rw [cast_diag] at h4
  have h5 := H.mono (S ⊓ S') Q _ 0 wi hQ (posDef_pull4 formLaws p3 di) (fun x => by
    rw [pull_apply, re_diag, orthogonalSumForm_apply]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Real.exp_zero, one_mul]
    linarith [hQ.nonneg x])
  have h6 := H.osum S S' _ _ hS hS' hQ hQ
  have m0 := mu_nonneg (card ι)
  have m1 : mu (card ι + card ι) ≤ 4 * mu (card ι) := by rw [← two_mul]; exact mu_two_mul _
  have m2 : mu (card ι + card (ι ⊕ ι)) ≤ 16 * mu (card ι) := by
    have := mu_mono (show card ι + card (ι ⊕ ι) ≤ 2 * (2 * card ι) by rw [card_sum]; omega)
    linarith [mu_two_mul (2 * card ι), mu_two_mul (card ι)]
  rw [add_comm (card (ι ⊕ ι))] at h1
  have C0 : 0 ≤ C := by linarith [H.one_le]
  have := mul_le_mul_of_nonneg_left m1 C0
  have := mul_le_mul_of_nonneg_left m2 C0
  have := mul_le_mul_of_nonneg_right H.one_le m0
  have := length_le_mu (S ⊔ S')
  have := (abs_le.1 h3).2
  have := (abs_le.1 h6).2
  have := h2.1
  linarith


end Gw
end PeriodBoundConeSystems
