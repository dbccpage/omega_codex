import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.CoordinateCuts
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Scaling

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open FiniteLengthSystem PP Classical HeightLimitLattices.Gr
namespace Gr
variable {A : Arith} {L : Type} [Field L] [NumberField L] {G P : Type} [Fintype G] [Fintype P]

def ev (d : G → ℕ) (X : Type) (i : ℕ) (a : G × X) : Prop := d a.1 / 2 ^ i % 2 = 0
def bl (d : G → ℕ) (t : Matrix G G ℂ) (i : ℕ) : Matrix G G ℂ := fun a b => if d a / 2 ^ i = d b / 2 ^ i then t a b else 0
variable {d : G → ℕ}
theorem embeddingMatrix_mulVec_coordProj (σ : P → L →+* ℂ) (i x) : embM σ G *ᵥ pv (ev d _ i) x = pv (ev d _ i) (embM σ G *ᵥ x) :=
  mulVec_coordProj (fun a b => by by_cases h : a.1 = b.1 <;> simp [embM, ev, h]) x
theorem numberFieldForm_coordProj_le (i x) : EmbeddingNormSqForm L G (pv (ev d _ i) x) ≤ EmbeddingNormSqForm L G x := by
  rw [EmbeddingNormSqForm, normSqForm_apply, normSqForm_apply, embeddingMatrix_mulVec_coordProj]; exact euclideanForm_coordProj_le _ _
omit [Fintype G] in
theorem dyadic_block_binary_digit_step {t : Matrix G G ℂ} (h : ∀ a b, d a < d b → t a b = 0) (i a b) :
    ((if d b / 2 ^ i % 2 = 0 then bl d t i a b else 0) = if d a / 2 ^ i % 2 = 0 then bl d t (i + 1) a b else 0) ∧
    (¬d b / 2 ^ i % 2 = 0 → bl d t i a b = bl d t (i + 1) a b) := by
  unfold bl
  rcases lt_or_ge (d a) (d b) with l | l
  · simp [h a b l]
  have := Nat.div_le_div_right (c := 2 ^ i) l
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  refine ⟨?_, fun _ => ?_⟩ <;> split_ifs <;> first | rfl | omega
theorem stable_cut {C} {dg : Degree A} (F : FieldLaws dg C L) (i) (S : A.M.Sub (G × B L)) (h : Stable S) :
    Stable (cut (ev d _ i) S) := by
  have e : prj (ev d (B L) i) = ratM (diagonal fun a => if d a / 2 ^ i % 2 = 0 then (1 : L) else 0) := by
    ext ⟨a, x⟩ ⟨b, y⟩
    rw [prj_apply]
    by_cases h : a = b
    · subst h
      by_cases k : d a / 2 ^ i % 2 = 0 <;> simp [ratM, ev, k, Finsupp.single_apply, @eq_comm _ y x, -integralBasis_apply]
    · simp [ratM, h]
  have := F.stable_map (diagonal fun a => if d a / 2 ^ i % 2 = 0 then (1 : L) else 0) S ⊥
  rw [← e] at this
  intro α
  rw [cut, Sub.map_sup]
  exact sup_le_sup (le_inf ((Sub.map_mono _ inf_le_left).trans (h α))
    ((Sub.map_mono _ inf_le_right).trans (this.2 (fun _ => (Sub.map_bot _).le) α))) (this.1 h α)
theorem fam_prj (hd : ∀ a, d a < card G) {z : P → A.M.Sub G}
    (h : ∀ p i, (z p).map (diagonal fun a => if d a = i then (1 : ℚ) else 0) ≤ z p) (i) :
    (fam z).map (prj (ev d _ i)) ≤ fam z := by
  refine pi_map_le _ _ _ fun q' q => ?_
  by_cases e : q' = q
  · subst e
    refine le_trans (le_of_eq ?_) (map_sum_le (fun n : Fin (card G) => if n.1 / 2 ^ i % 2 = 0 then 1 else 0) _ _ _
      fun n => h q'.1 n)
    congr 1
    ext a b
    rw [of_apply, prj_apply, Matrix.sum_apply, Finset.sum_eq_single ⟨d a, hd a⟩ (fun n _ k => by
      have : d a ≠ n := fun e => k (Fin.ext e.symm)
      simp [diagonal_apply, this]) (by simp)]
    by_cases k : a = b <;> simp [diagonal_apply, ev, k]
  · refine le_trans (le_of_eq ?_) bot_le
    rw [← Sub.map_zero_matrix (z q.1)]
    congr 1
    ext a b
    simp [prj_apply, e]
theorem marg {c H H' C : ℝ} (b : Wa.Bud L G c H) (h : H ^ 2 ≤ H') (C0 : 0 ≤ C) {n : ℕ} (hn : n ≤ 4 * card (G × B L)) [Nonempty G] :
    (4 * (Nat.log 2 (card G) + 1 : ℕ) + 2) * (C * mu (2 * n)) ≤ (8 * c + 6) * (C * (64 * c)) * (H' * card (G × B L)) := by
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left b.cH (one_pos.trans_le b.one)
  have k : (Nat.log 2 (card G) : ℝ) ≤ 2 * (c * H) := by
    have a : (2 : ℝ) ^ Nat.log 2 (card G) ≤ card G := by exact_mod_cast Nat.pow_log_le_self 2 card_ne_zero
    have := (Real.log_le_iff_le_exp (by positivity)).2 (a.trans b.card_le)
    rw [Real.log_pow] at this
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (card G))]
  have m : mu (2 * n) ≤ 64 * c * (H * card (G × B L)) := by linarith [mu_two_mul n, b.mu_le' hn]
  have := b.one
  have := mu_nonneg (2 * n)
  calc _ ≤ (8 * c + 6) * H * (C * (64 * c * (H * card (G × B L)))) := by
        gcongr
        push_cast; linarith
    _ = (8 * c + 6) * (C * (64 * c)) * (H ^ 2 * card (G × B L)) := by ring
    _ ≤ _ := by gcongr
end Gr

open Gr in
theorem gradeGoal (h : HeightLimitLattices.Head) : GradeGoal := by
  intro A dg T W H₁ d ⟨h1, c, hc⟩ hd
  obtain ⟨-, -, K, h⟩ := h
  obtain ⟨Ta, ⟨C, H, F⟩, LL⟩ := h A dg
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have bud : ∀ᶠ j in (T.U : Filter ℕ), Wa.Bud (T.L j) (T.G j) c (H₁ j) := hc.mono fun j a => ⟨(h1 j).1, a.1, a.2⟩
  let k := fun j => Nat.log 2 (card (T.G j)) + 1
  have : ∀ j (x : W.Tj j), ∃ y, W.e j y = cuts (ev (d j) _) (k j) (W.e j x) := fun j x =>
    (W.range_e j).ge (cuts_ind (stable_cut (F _)) _ _ ((W.range_e j).le ⟨x, rfl⟩))
  choose f hf using this
  have hv : ∀ j x, val (f j x) = val x := fun j x => by rw [W.val_e, W.val_e, hf, length_cuts]
  let e : ∀ j, LengthPreservingMonotoneMap (W.Tj j) (W.Tj j) := fun j => ⟨⟨f j, fun x y l => inf_eq_left.1 (ValLat.eq_of_le_of_val_le inf_le_left (by
    rw [W.val_e, W.val_e, InfHomClass.map_inf, hf, hf, inf_eq_left.2 (cuts_mono _ (OrderHomClass.mono _ l))]))⟩,
    hv j, RkLat.eq_top_of_val (hv j ⊤).ge⟩
  refine ⟨um W.U W.U e, fun x hk => ?_, fun S V θ θ₀ z dp tθ tθ₀ tri hz x hk => ?_⟩
  · obtain ⟨x, a, rfl, hx⟩ := (W.mem_K x).1 hk
    refine (W.mem_K _).2 ⟨fun j => f j (x j), a + (8 * c + 6) * (C * (64 * c)), (ultraproductMap_class _ _ e x).symm, ?_⟩
    filter_upwards [hx, bud] with j ⟨w, l⟩ b
    rw [hf]
    have := ht_cuts (E := ev (d j) _) (Q := fun _ => EmbeddingNormSqForm (T.L j) (T.G j)) Ta H (fun _ => (K _).pos _) numberFieldForm_coordProj_le
      (fun _ _ _ => le_rfl) (k j) _ w
    have m := marg b (h1 j).2 C0 (Nat.le_mul_of_pos_left _ four_pos)
    have := mul_nonneg C0 (mu_nonneg (2 * card (T.G j × B (T.L j))))
    exact ⟨cuts_word _ w, by linarith⟩
  obtain ⟨x, a, rfl, hx⟩ := (W.mem_K x).1 hk
  have M := morLaws formLaws A
  have key : ∀ (t : S.Mat) (x : ∀ j, W.Tj j), Tower.Sight.Tame t → (∀ᶠ j in (T.U : Filter ℕ), A.Word (W.e j (x j))) →
      S.s.NormalizedTendsto (fun j => (((redL (S.σ j) (W.e j (x j))).map (realMatrixOfComplexFamily (t j))).add (.plain (fam (z j)))).len dg (S.s.r j))
        (val (V.act t (V.red (W.U.cls x)) ⊔ pf V z)) := fun t x tt w => by
    obtain ⟨ad, rc⟩ := V.red_cls x w
    have p := Scale.Adm.plain (k := S.amb) M (S := fun j => fam (z j))
      ((Wb.ev_iff S).2 (hz.mono fun j a => Word.pi fun p => (a p.1).1))
    have q := ad.map (k' := S.amb) M fun j => realMatrixOfComplexFamily (t j)
    rw [rc, (V.act_eq t tt).2, (LL S.s).2.map_cls _ _ _ _ (V.act_eq t tt).1 ad, ← V.Λ.cls_add _ _ q p]
    exact V.Λ.val_cls _ (q.add M p)
  obtain ⟨Ct, Ct0, bt⟩ := id tθ
  rw [ultraproductMap_class]
  refine (key θ₀ _ tθ₀ (hx.mono fun j a => (hf j _).symm ▸ cuts_word _ a.1)).le (key θ x tθ (hx.mono fun j a => a.1))
    ((Scale.NormalizedTendsto.mul₀ dp (a + C * (2 * c) + (8 * c + 6) * (C * (64 * c)))).add₀ (Scale.HasNegligibleMargin.er S.adm Ct0 1)) ?_
  rw [Wb.ev_iff]
  filter_upwards [hx, bud, hz, bt] with j ⟨w, l⟩ b hz bt
  have e₀ : (fun p => bl (d j) (θ j p) 0) = θ₀ j := by
    ext p a b; simp [bl, (tri j p a b).2]
  have e₁ : (fun p => bl (d j) (θ j p) (k j)) = θ j := by
    have : ∀ a, d j a / 2 ^ k j = 0 := fun a => Nat.div_eq_of_lt ((hd j a).trans (Nat.lt_pow_succ_log_self one_lt_two _))
    ext p a b; simp [bl, this]
  have st := fun p => dyadic_block_binary_digit_step fun a b => (tri j p a b).1
  have ky := len_cuts (E := ev (d j) _) (E' := ev (d j) _)
    (M := fun i => realMatrixOfComplexFamily (fun p => bl (d j) (θ j p) i) * embM (S.σ j) (T.G j)) Ta H ((K _).pos _) numberFieldForm_coordProj_le
    (fun i x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, embeddingMatrix_mulVec_coordProj]
      refine mulVec_coordProj (fun a b => ?_) _
      let φ : ℂ → ℝ := fun u => realMatrixOfComplexFamily (fun _ _ _ => u) a b
      have := congrArg φ (st a.2.1 i a.1 b.1).1
      rw [apply_ite φ, apply_ite φ, show φ 0 = 0 by simp [φ, realMatrixOfComplexFamily, realOrImaginaryPart]] at this
      convert this using 2 <;> rfl)
    (fun i x e => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      refine mul_off (E := ev (d j) _ i) (fun a b n => ?_) (by rw [← embeddingMatrix_mulVec_coordProj, e, mulVec_zero])
      unfold realMatrixOfComplexFamily
      simp only [(st a.2.1 i a.1 b.1).2 n])
    (Z := fam (z j)) (Word.pi fun p => (hz p.1).1) (fam_prj (hd j) fun p => (hz p).2) w (k j) (S.s.r j)
    (mul_nonneg Ct0 (S.s.et_pos j).le) fun v => by
      rw [e₁, ← mulVec_mulVec]
      refine (Wb.bd_real (fun p => (bt p).1) _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      linarith [(K _).le _ _ (S.places j) v, euclideanForm_nonneg (embM (S.σ j) (T.G j) *ᵥ v)]
  simp only [e₀, e₁] at ky
  have m := marg b (h1 j).2 C0 (n := card (T.G j × B (T.L j) ⊕ T.G j × S.P j × Bool)) (by
    have := Nat.mul_le_mul_left (card (T.G j)) (LC.card_le_B (S.places j))
    simp only [card_sum, card_prod, card_bool]; nlinarith)
  have lo := b.lower C0 (F _) _ (cuts_word (E := ev (d j) _) (k j) w)
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left b.cH (one_pos.trans_le b.one)
  have hh : C * (2 * c * (H₁ j * card (T.G j × B (T.L j)))) ≤ C * (2 * c * (T.H j * card (T.G j × B (T.L j)))) := by
    gcongr; nlinarith [(h1 j).1, (h1 j).2]
  have := le_mu (card (T.G j × B (T.L j)))
  change ((ob _ _ (W.e j (f j (x j)))).add _).len dg _ ≤ ((ob _ _ (W.e j (x j))).add _).len dg _ + _
  rw [hf]
  unfold er
  change (4 * (k j : ℝ) + 2) * _ ≤ _ at m
  rw [add_assoc, add_assoc] at ky
  exact le_trans ky (add_le_add le_rfl (by linarith))

end PeriodBoundGradedLattices
