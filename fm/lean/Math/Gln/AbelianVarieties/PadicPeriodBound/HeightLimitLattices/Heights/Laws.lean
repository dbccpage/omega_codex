import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Heights.KernelImageInequality

open Matrix
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype PP.Sub
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem castMatrix_one_of_commRing [DecidableEq ι] : intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem rationalIndex_one [DecidableEq ι] (T : TauLaws dg) {S : A.M.Sub ι} (hS : A.Word S) :
    tauQ (1 : Matrix ι ι ℚ) S = 0 := by
  rw [← castMatrix_one_of_commRing]; exact T.split 1 1 S hS (Matrix.mul_one _)
theorem posDef_pull4 (F : FormLaws) {u : Matrix κ ι ℚ} {Q : Form κ} (hQ : Q.PosDef)
    (hu : Function.Injective u.mulVec) : (pull (re u) Q).PosDef := fun x hx =>
  hQ _ fun e => hx ((F.inj u).1 hu (e.trans (mulVec_zero _).symm))

theorem ht_inj (F : FormLaws) (T : TauLaws dg) (H : HtLaws₀ dg C) (u : Matrix κ ι ℚ) (S : A.M.Sub ι) (Q : Form κ)
    (hS : A.Word S) (hQ : Q.PosDef) (hu : Function.Injective u.mulVec) :
    |HeightForForm dg S (pull (re u) Q) - HeightForForm dg (S.map u : A.M.Sub κ) Q - tauQ u S| ≤ 9 * C * mu (card ι + card κ) := by
  classical
  have hP := posDef_pull4 F hQ hu
  have h1 := height_image_add_kernel_le_of_contraction F T H u S _ Q hS hP hQ fun _ => le_rfl
  rw [kerQ, comap_bot_of_inj F hu, inf_bot_eq, H.bot _ hP] at h1
  obtain ⟨p, hp, hp'⟩ := F.left u Q hQ hu
  have h2 := height_image_add_kernel_le_add_length F T H p (S.map u) Q _ 1 (Arith.word_map u hS) hQ hP fun y =>
    (hp' y).trans (mul_le_mul_of_nonneg_right four_le_exp (hQ.nonneg y))
  have e : kerQ p (S.map u : A.M.Sub κ) = ⊥ := by
    rw [kerQ, ← map_inf_comap, comap_comap, hp, comap_one, inf_bot_eq, PP.Sub.map_bot]
  have h3 := T.mul_inj p u S hS e
  rw [hp, rationalIndex_one T hS] at h3
  rw [e, H.bot _ hQ, PP.Sub.map_map, hp, PP.Sub.map_one, add_comm (card κ)] at h2
  have m1 : mu (card ι) ≤ mu (card ι + card κ) := mu_mono (by omega)
  have := length_le_mu S
  have := mul_le_mul_of_nonneg_right H.one_le (mu_nonneg (card ι + card κ))
  have := length_nonneg₂ S
  rw [abs_le]; constructor <;> nlinarith

section Pair
variable [DecidableEq ι]
omit [Fintype ι] in
theorem cast_dif : intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) = fromCols 1 (-1) := by
  ext a (b | b) <;> by_cases e : a = b <;> simp [intCastMatrix₂, one_apply, e]
omit [Fintype ι] in
theorem cast_diag : intCastMatrix₂ ℚ (fromRows (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromRows 1 1 := by
  ext (a | a) b <;> by_cases e : a = b <;> simp [intCastMatrix₂, one_apply, e]
theorem re_dif (x : ι ⊕ ι → ℝ) : re (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) *ᵥ x =
    (fun i => x (.inl i)) - fun i => x (.inr i) := by
  ext a
  simp [re, mulVec, dotProduct, one_apply, sub_eq_add_neg, apply_ite (fun q : ℚ => (q : ℝ))]
theorem re_diag (x : ι → ℝ) : re (fromRows (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) *ᵥ x = Sum.elim x x := by
  ext (a | a) <;> simp [re, mulVec, dotProduct, one_apply, apply_ite (fun q : ℚ => (q : ℝ))]
theorem map_dif (S S' : A.M.Sub ι) :
    ((S.oplus S' : A.M.Sub (ι ⊕ ι)).map (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) : A.M.Sub ι) = S ⊔ S' := by
  refine PP.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [act_fromCols, act_neg, act_one, act_one]
    exact Submodule.add_mem_sup hx.1 (neg_mem hx.2)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨Sum.elim a (-b), ⟨ha, neg_mem hb⟩, ?_⟩
    rw [act_fromCols, act_neg, act_one, act_one]
    ext i; simp
theorem ker_dif (S S' : A.M.Sub ι) :
    kerQ (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) (S.oplus S' : A.M.Sub (ι ⊕ ι)) =
      (S ⊓ S').map (fromRows (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)) := by
  refine PP.Sub.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨hy, hk⟩
    have hk' : act A.M.W (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) y = 0 := hk
    rw [act_fromCols, act_neg, act_one, act_one, add_neg_eq_zero] at hk'
    refine ⟨fun i => y (.inl i), ⟨hy.1, hk' ▸ hy.2⟩, ?_⟩
    rw [act_fromRows, act_one]
    ext (i | i)
    · rfl
    · exact congrFun hk' i
  · rintro ⟨x, hx, rfl⟩
    rw [act_fromRows, act_one]
    refine ⟨hx, ?_⟩
    change act A.M.W _ _ = 0
    rw [act_fromCols, act_neg, act_one, act_one]
    ext i; simp
end Pair

theorem ht_pair (F : FormLaws) (T : TauLaws dg) (H : HtLaws₀ dg C) (S S' : A.M.Sub ι) (Q q q' : Form ι)
    (hS : A.Word S) (hS' : A.Word S') (hQ : Q.PosDef) (hq : ∀ x, 0 ≤ q x) (hq' : ∀ x, 0 ≤ q' x) :
    HeightForForm dg (S ⊔ S') Q + HeightForForm dg (S ⊓ S') (Q + q + q') ≤ HeightForForm dg S (Q + q) + HeightForForm dg S' (Q + q') + 300 * C * mu (card ι) := by
  classical
  have p1 := posDef_add hQ hq
  have p2 := posDef_add hQ hq'
  have p3 := posDef_orthogonalSumForm p1 p2
  have w := Arith.word_osum_of_word hS hS'
  have wi := Arith.word_inf hS hS'
  have h1 := height_image_add_kernel_le_add_length F T H (fromCols (1 : Matrix ι ι ℚ) (-1 : Matrix ι ι ℚ)) (S.oplus S') _ Q 1 w p3 hQ (fun x => by
    rw [re_dif, orthogonalSumForm_apply, QuadraticMap.add_apply, QuadraticMap.add_apply]
    nlinarith [sub_le_two hQ.nonneg (fun i => x (.inl i)) (fun i => x (.inr i)), four_le_exp,
      hQ.nonneg (fun i => x (.inl i)), hQ.nonneg (fun i => x (.inr i)), hq (fun i => x (.inl i)),
      hq' (fun i => x (.inr i))])
  have h2 := T.int (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) _ w
  rw [cast_dif] at h2
  rw [map_dif, ker_dif] at h1
  have di : Function.Injective (fromRows (1 : Matrix ι ι ℚ) (1 : Matrix ι ι ℚ)).mulVec := fun x y e => by
    funext i; simpa using congrFun e (.inl i)
  have h3 := ht_inj F T H _ (S ⊓ S') _ wi p3 di
  have h4 := T.split (fromRows (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) (fromCols 1 0) _ wi
    (by simp [fromCols_mul_fromRows])
  rw [cast_diag] at h4
  have h5 := H.mono (S ⊓ S') (Q + q + q') _ 0 wi (posDef_add p1 hq') (posDef_pull4 F p3 di) (fun x => by
    rw [pull_apply, re_diag, orthogonalSumForm_apply]
    simp only [QuadraticMap.add_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Real.exp_zero, one_mul]
    linarith [hQ.nonneg x])
  have h6 := H.osum S S' _ _ hS hS' p1 p2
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
  have := h2.2
  linarith

theorem HtLaws₀.mono_const {C' : ℝ} (H : HtLaws₀ dg C) (h : C ≤ C') : HtLaws₀ dg C' :=
  have k : ∀ m, C * mu m ≤ C' * mu m := fun m => mul_le_mul_of_nonneg_right h (mu_nonneg m)
  { H with
    one_le := H.one_le.trans h
    le_Ht := fun u S Q a b c d => (H.le_Ht u S Q a b c d).trans (add_le_add le_rfl (k _))
    Ht_le := fun u S Q a b c => (H.Ht_le u S Q a b c).trans (add_le_add le_rfl (k _))
    osum := fun S S' Q Q' a b c d => (H.osum S S' Q Q' a b c d).trans (k _)
    plain := fun S a => ⟨(H.plain S a).1, (H.plain S a).2.trans (add_le_add le_rfl (k _))⟩ }
theorem HtLaws.mono_const {C' : ℝ} (H : HtLaws dg C) (h : C ≤ C') : HtLaws dg C' :=
  have k : ∀ m, C * mu m ≤ C' * mu m := fun m => mul_le_mul_of_nonneg_right h (mu_nonneg m)
  { H.toHtLaws₀.mono_const h with
    gate := fun θ S Q Q' r a b c d => (H.gate θ S Q Q' r a b c d).trans (add_le_add le_rfl (k _))
    inj := fun u S Q a b c => (H.inj u S Q a b c).trans (k _)
    submod := fun S Q q q' a b c d => (H.submod S Q q q' a b c d).trans (add_le_add le_rfl (k _))
    sup_inf := fun S S' Q a b c => (H.sup_inf S S' Q a b c).trans (add_le_add le_rfl (k _)) }

theorem htLaws (F : FormLaws) (T : TauLaws dg) (H : HtLaws₀ dg C) : ∃ C', HtLaws dg C' := by
  have C1 := H.one_le
  have k : ∀ (a : ℝ) m, a ≤ 300 → a * C * mu m ≤ 300 * C * mu m := fun a m h =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by linarith)) (mu_nonneg m)
  refine ⟨300 * C, { H.mono_const (by linarith) with
    gate := fun θ S Q Q' r a b c d => (height_image_add_kernel_le_add_length F T H θ S Q Q' r a b c d).trans (add_le_add le_rfl (k _ _ (by norm_num)))
    inj := fun u S Q a b c => (ht_inj F T H u S Q a b c).trans (k _ _ (by norm_num))
    submod := fun S Q q q' a b c d => ?_
    sup_inf := fun S S' Q a b c => ?_ }⟩
  · have := ht_pair F T H S S Q q q' a a b c d
    rw [sup_idem, inf_idem] at this
    linarith
  · simpa using ht_pair F T H S S' Q 0 0 a b c (fun _ => le_rfl) fun _ => le_rfl

end HeightLimitLattices
