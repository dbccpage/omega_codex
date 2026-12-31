import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_le_fintype_card (S : A.M.Sub ι) : lg S ≤ card ι := by
  have h := (length_strictMono (M := A.M) (ι := ι)).monotone (le_top : S ≤ ⊤)
  rwa [length_top_eq, A.mass, mul_one] at h

theorem height_le_height_add_of_form_le (H : HtLaws dg C) {S : A.M.Sub ι} {Q Q' : Form ι} {h : ℝ} (hS : A.Word S) (hQ : Q.PosDef)
    (hQ' : Q'.PosDef) (h0 : 0 ≤ h) (le : ∀ x, Q x ≤ Real.exp (2 * h) * Q' x) :
    HeightForForm dg S Q ≤ HeightForForm dg S Q' + h * card ι :=
  (H.mono S Q Q' h hS hQ hQ' le).trans (by have := mul_le_mul_of_nonneg_left (length_le_fintype_card S) h0; linarith)

theorem posDef_pull_of_injective (F : FormLaws) {u : Matrix κ ι ℚ} (hu : Function.Injective u.mulVec) {Q : Form κ}
    (hQ : Q.PosDef) : (pull (re u) Q).PosDef := fun x hx =>
  hQ _ fun e => hx ((F.inj u).1 hu (by rw [mulVec_zero]; exact e))

theorem lw_up (F : FormLaws) (H : HtLaws dg C) {S : A.M.Sub ι} {Q P : Form ι} {h : ℝ} {u : Matrix ι ι ℚ}
    (hu : Function.Injective u.mulVec) (e : S.map u = S) (hS : A.Word S) (hQ : Q.PosDef) (hP : P.PosDef)
    (h0 : 0 ≤ h) (le : ∀ x, Q (re u *ᵥ x) ≤ Real.exp (2 * h) * P x) :
    HeightForForm dg S Q + tauQ u S ≤ HeightForForm dg S P + h * card ι := by
  have h₁ := H.change u S Q hS hQ hu
  rw [e] at h₁
  rw [← h₁]
  exact height_le_height_add_of_form_le H hS (posDef_pull_of_injective F hu hQ) hP h0 le

theorem height_le_add_rationalIndex (F : FormLaws) (H : HtLaws dg C) {S : A.M.Sub ι} {Q P : Form ι} {h : ℝ} {u : Matrix ι ι ℚ}
    (hu : Function.Injective u.mulVec) (e : S.map u = S) (hS : A.Word S) (hQ : Q.PosDef) (hP : P.PosDef)
    (h0 : 0 ≤ h) (le : ∀ x, P x ≤ Real.exp (2 * h) * Q (re u *ᵥ x)) :
    HeightForForm dg S P ≤ HeightForForm dg S Q + tauQ u S + h * card ι := by
  have h₁ := H.change u S Q hS hQ hu
  rw [e] at h₁
  rw [← h₁]
  exact height_le_height_add_of_form_le H hS hP (posDef_pull_of_injective F hu hQ) h0 le

theorem seven_mul_exp_le_exp_add_one (h : ℝ) : 7 * Real.exp (2 * h) ≤ Real.exp (2 * (h + 1)) := by
  rw [show 2 * (h + 1) = 1 + 1 + 2 * h by ring, Real.exp_add, Real.exp_add]
  have := Real.exp_one_gt_d9
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

theorem one_le_exp_two_mul {h : ℝ} (h0 : 0 ≤ h) : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by linarith)

theorem posDef_add_smul_normSqForm {μ : Type} [Fintype μ] {Q : Form ι} (hQ : Q.PosDef) {E : ℝ} (hE : 0 ≤ E) (a : Matrix μ ι ℝ) :
    (Q + E • normSqForm a).PosDef :=
  posDef_add hQ fun x => by simpa using mul_nonneg hE (euclideanForm_nonneg _)

open Classical in
def graphReflectionMatrix (φ : Matrix κ ι ℚ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ := fromBlocks 1 0 φ (-1)

open Classical in
theorem graphReflectionMatrix_mul_self (φ : Matrix κ ι ℚ) : graphReflectionMatrix φ * graphReflectionMatrix φ = 1 := by
  simp [graphReflectionMatrix, fromBlocks_multiply]

theorem graphReflectionMatrix_mulVec_injective (φ : Matrix κ ι ℚ) : Function.Injective (graphReflectionMatrix φ).mulVec := fun x y e => by
  classical
  have := congrArg (graphReflectionMatrix φ).mulVec e
  rwa [mulVec_mulVec, mulVec_mulVec, graphReflectionMatrix_mul_self, one_mulVec, one_mulVec] at this

theorem graphReflectionMatrix_mulVec_elim (φ : Matrix κ ι ℚ) (x : ι → ℝ) (y : κ → ℝ) :
    re (graphReflectionMatrix φ) *ᵥ Sum.elim x y = Sum.elim x (re φ *ᵥ x - y) := by
  classical
  have : re (graphReflectionMatrix φ) = fromBlocks 1 0 (re φ) (-1) := by
    ext (i | i) (j | j) <;> simp [re, graphReflectionMatrix, one_apply, apply_ite]
  rw [this, fromBlocks_mulVec]
  simp [neg_mulVec, sub_eq_add_neg]

theorem map_oplus_graphReflectionMatrix {φ : Matrix κ ι ℚ} {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : S.map φ ≤ S') :
    (S.oplus S').map (graphReflectionMatrix φ) = S.oplus S' := by
  classical
  have le : (S.oplus S').map (graphReflectionMatrix φ) ≤ S.oplus S' := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := PP.Sub.mem_oplus.1 hx
    rw [PP.Sub.mem_oplus, graphReflectionMatrix, act_fromBlocks]
    refine ⟨by simpa using h₁, ?_⟩
    have := S'.1.sub_mem (h ⟨_, h₁, rfl⟩) h₂
    simpa [act_neg, sub_eq_add_neg, Pi.add_def] using this
  refine le.antisymm ?_
  have := PP.Sub.map_mono (graphReflectionMatrix φ) le
  rw [PP.Sub.map_map, graphReflectionMatrix_mul_self] at this
  simpa using this

theorem forall_of_forall_sumElim (p : (ι ⊕ κ → ℝ) → Prop) (h : ∀ x y, p (Sum.elim x y)) (z) : p z := by
  rw [← Sum.elim_comp_inl_inr z]; exact h _ _

theorem height_add_height_le_height_oplus (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) {S : A.M.Sub ι} {S' : A.M.Sub κ} {Q : Form ι}
    {Q' : Form κ} {N : Form (ι ⊕ κ)} (hS : A.Word S) (hS' : A.Word S') (hQ : Q.PosDef) (hQ' : Q'.PosDef)
    (hN : N.PosDef) (l₁ : ∀ x, Q x ≤ N (Sum.elim x 0)) (l₂ : ∀ x y, Q' y ≤ N (Sum.elim x y)) :
    HeightForForm dg S Q + HeightForForm dg S' Q' ≤ HeightForForm dg (S.oplus S' : A.M.Sub (ι ⊕ κ)) N + 8 * C * mu (card ι + card κ) := by
  classical
  have eθ : intCastMatrix₂ ℚ (fromCols (0 : Matrix κ ι ℤ) (1 : Matrix κ κ ℤ)) = fromCols 0 1 := by
    ext i (j | j) <;> simp [intCastMatrix₂, one_apply]
  have eu : intCastMatrix₂ ℚ (fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) = fromRows 1 0 := by
    ext (i | i) j <;> simp [intCastMatrix₂, one_apply]
  have rθ : re (fromCols (0 : Matrix κ ι ℚ) (1 : Matrix κ κ ℚ)) = fromCols 0 1 := by
    ext i (j | j) <;> simp [re, one_apply, apply_ite]
  have ru : re (fromRows (1 : Matrix ι ι ℚ) (0 : Matrix κ ι ℚ)) = fromRows 1 0 := by
    ext (i | i) j <;> simp [re, one_apply, apply_ite]
  have w := Arith.word_osum_of_word hS hS'
  have g := H.gate (fromCols (0 : Matrix κ ι ℚ) (1 : Matrix κ κ ℚ)) (S.oplus S') N Q' 0 w hN hQ'
    (forall_of_forall_sumElim _ fun x y => by simpa [rθ] using l₂ x y)
  have t₁ := T.int (fromCols (0 : Matrix κ ι ℤ) (1 : Matrix κ κ ℤ)) (S.oplus S') w
  have t₂ := T.split (fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) (fromCols 1 0) S hS
    (by simp [fromCols_mul_fromRows])
  rw [eθ] at t₁
  rw [eu] at t₂
  have hu : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (0 : Matrix κ ι ℚ)).mulVec := fun x y e => by
    funext i; simpa using congrFun e (.inl i)
  have i := (abs_le.1 (H.inj _ S N hS hN hu)).2
  have m := height_le_height_add_of_form_le H hS hQ (posDef_pull_of_injective F hu hN) le_rfl fun x => by simpa [ru] using l₁ x
  have e₁ : (S.oplus S').map (fromCols (0 : Matrix κ ι ℚ) (1 : Matrix κ κ ℚ)) = S' := by
    rw [PP.Sub.map_fromCols]; simp
  have e₂ : kerQ (fromCols (0 : Matrix κ ι ℚ) (1 : Matrix κ κ ℚ)) (S.oplus S') =
      S.map (fromRows (1 : Matrix ι ι ℚ) (0 : Matrix κ ι ℚ)) := by
    refine le_antisymm ?_ ?_
    · rintro x ⟨hx, hk⟩
      have hk' : (fun k => x (.inr k)) = 0 := by simpa [act_fromCols] using PP.Sub.mem_comap.1 hk
      refine ⟨_, (PP.Sub.mem_oplus.1 hx).1, ?_⟩
      rw [act_fromRows]
      funext j
      rcases j with i | k
      · simp
      · simpa using (congrFun hk' k).symm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨PP.Sub.mem_oplus.2 ?_, PP.Sub.mem_comap.2 ?_⟩
      · rw [act_fromRows]
        exact ⟨by simpa using hx, by simp [← Pi.zero_def]⟩
      · rw [act_act]; simp [fromCols_mul_fromRows]
  rw [e₁, e₂] at g
  rw [card_sum] at g i
  have C0 : 0 ≤ C := by linarith [H.one_le]
  have a₁ := mul_le_mul_of_nonneg_left ((mu_mono (show card ι + card κ + card κ ≤ 2 * (card ι + card κ) by
    omega)).trans (mu_two_mul _)) C0
  have a₂ := mul_le_mul_of_nonneg_left ((mu_mono (show card ι + (card ι + card κ) ≤ 2 * (card ι + card κ) by
    omega)).trans (mu_two_mul _)) C0
  linarith [t₁.1, t₁.2]

end HeightLimitLattices
