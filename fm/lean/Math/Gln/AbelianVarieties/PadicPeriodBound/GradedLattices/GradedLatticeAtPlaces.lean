import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.OperatorsAlongChain
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitCones.OperatorsAtPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
namespace Pl
open Scale Gr FiniteLengthSystem Soft PP Tower Tower.Sight
variable {A : Arith} {G J : Type} [Fintype G] [Fintype J]

theorem val_pi (S : J → A.M.Sub G) : val (Sub.pi S : A.M.Sub (G × J)) = ∑ i, val (S i) := length_pi₂ S
theorem isChain_pi {c : ℕ → A.M.Sub G} {m : ℕ} (h : Chn c m) : Chn (fun b => (Sub.pi fun _ => c b : A.M.Sub (G × J))) m := by
  refine ⟨fun a b l => Sub.pi_mono fun _ => h.1 l, top_le_iff.1 fun x _ => Sub.mem_pi.2 fun _ => ?_,
    (ValLat.eq_of_le_of_val_le bot_le ?_).symm⟩
  · rw [h.2.1]; trivial
  · simp only [val_pi, h.2.2, RkLat.val_bot, Finset.sum_const_zero, le_refl]
theorem gradedJoinVal_pi (c : ℕ → A.M.Sub G) (m : ℕ) (x y : J → A.M.Sub G) :
    jt (fun b => (Sub.pi fun _ => c b : A.M.Sub (G × J))) m (Sub.pi x) (Sub.pi y) = ∑ i, jt c m (x i) (y i) := by
  unfold jt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Sub.pi_inf, ← Sub.pi_inf, ← Sub.pi_sup, ← Sub.pi_sup, val_pi, val_pi, Finset.sum_sub_distrib]
  try rfl
theorem sum_bool (f : J → ℝ) : ∑ p : J × Bool, f p.1 = 2 * ∑ p, f p := by
  simp [Fintype.sum_prod_type, Finset.mul_sum]

variable {T : Tower} {S : T.Sight} {H₁ : ℕ → ℝ} {n : ℕ → ℕ}
theorem w_mul (j) : S.s.w j = card (T.G j) * (card (S.P j) * 2) := by
  rw [S.w_eq, card_prod, card_prod, card_bool]; push_cast; rfl
theorem fine_le (hM : Mid T H₁) (hF : Fine S n H₁) (j) : H₁ j ≤ S.s.et j ∧ n j * (H₁ j + Real.log (S.s.r j)) ≤ S.s.et j := by
  have a := hF j
  have b := (hM.1 j).1
  have c := Real.log_nonneg (S.s.r_ge j)
  have d : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
  constructor <;> nlinarith [mul_nonneg d c, mul_nonneg d (zero_le_one.trans b), mul_nonneg (zero_le_one.trans b) c]
def fn (hM : Mid T H₁) (hF : Fine S n H₁) : Fn S.s where
  m j := 2 * n j
  η := H₁
  one j := (hM.1 j).1
  key N hN := by
    obtain ⟨C, hC⟩ := hM.2
    refine (NormalizedTendsto.mul₀ hN (2 * (1 + 2 * |C|))).squeeze ?_
    filter_upwards [(Wb.ev_iff S).2 hC, NormalizedTendsto.eventually_le hN one_pos] with j a b
    have h1 := (hM.1 j).1
    have r1 := S.s.r_ge j
    have w1 := S.s.w_ge j
    have lr := Real.log_nonneg r1
    have p : (card (S.P j) : ℝ) ≤ card (B (T.L j)) := by
      rw [← Module.finrank_eq_card_basis (integralBasis (T.L j)), ← Embeddings.card (T.L j) ℂ]
      exact_mod_cast card_le_of_injective _ (Function.Injective.of_comp (f := InfinitePlace.mk) (S.places j).2)
    have q : S.s.w j ≤ 2 * card (T.G j × B (T.L j)) := by
      rw [w_mul, card_prod]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) (card (T.G j)))]
    have e : (N j : ℝ) ≤ S.s.r j * S.s.w j := by linarith [le_mu (N j), mu_le_errorTerm (S.s.et_pos j).le (N j)]
    generalize (card (T.G j × B (T.L j)) : ℝ) = z at a q
    have l : Real.log (2 * N j + 2) ≤ Real.log (S.s.r j) + 2 * Real.log (2 * z + 2) := by
      rw [two_mul (Real.log _), ← Real.log_mul (by linarith) (by linarith), ← Real.log_mul (by linarith) (by nlinarith)]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * S.s.w j + 2 ≤ (2 * z + 2) * (2 * z + 2) by nlinarith) (zero_le_one.trans r1)]
    have l' : H₁ j + Real.log (2 * N j + 2) ≤ (1 + 2 * |C|) * (H₁ j + Real.log (S.s.r j)) := by
      nlinarith [a.2, mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans h1), mul_nonneg (abs_nonneg C) lr]
    have u := mul_le_mul_of_nonneg_left l' (show (0 : ℝ) ≤ 2 * n j * N j by positivity)
    have v := mul_le_mul_of_nonneg_left (fine_le hM hF j).2 (show (0 : ℝ) ≤ 2 * (1 + 2 * |C|) * N j by positivity)
    have m := mul_nonneg (show (0 : ℝ) ≤ 2 * (1 + 2 * |C|) by positivity) (mu_nonneg (N j))
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (errorTerm_nonneg (by linarith) _))]
    simp only [er, mu] at m ⊢
    push_cast
    linarith
end Pl

open Pl Scale Gr FiniteLengthSystem Soft PP Tower Tower.Sight in
theorem placeGoal (h : HeightLimitLattices.Head) : PlaceGoal := by
  intro A dg T W S V H₁ n c C₀ hM hF hc
  obtain ⟨Ta, ⟨C, H, Fl⟩, hL⟩ := h.2.2.2 A dg
  have LL := (hL S.s).2
  have M := morLaws formLaws A
  have M' := mapLaws formLaws A
  obtain ⟨_, Ln⟩ := lenLaws formLaws Ta H M M'
  have hC : 0 ≤ C := zero_le_one.trans H.one_le
  have h0 := abs_nonneg C₀
  have h1 : ∀ j, 0 ≤ H₁ j := fun j => zero_le_one.trans (hM.1 j).1
  have cv : ∀ {f : ℕ → ℝ} {a}, Tendsto f S.s.U a → Tendsto f T.U a := by rw [S.U_eq]; exact id
  have wf : ∀ {j} {z : S.P j → A.M.Sub (T.G j)}, (∀ p, A.Word (z p)) → A.Word (fam z) := fun {j z} w =>
    Arith.word_pi (S := fun p : S.P j × Bool => z p.1) fun p => w p.1
  have hf : ∀ {j} {z : S.P j → A.M.Sub (T.G j)} {a : ℝ}, (∀ p, A.Word (z p) ∧ -dg.deg (z p) ≤ a * card (T.G j)) →
      HeightForForm dg (fam z) (euc _) ≤ a * card (S.amb.k j) + C * mu (card (S.amb.k j)) := fun {j z a} w => by
    refine (H.plain _ (wf fun p => (w p).1)).2.trans (add_le_add_left ?_ _)
    rw [fam, Ta.deg_pi (fun p : S.P j × Bool => z p.1) fun p => (w p.1).1, ← Finset.sum_neg_distrib]
    refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => (w p.1).2).trans_eq ?_
    change _ = a * (card (T.G j × S.P j × Bool) : ℕ)
    rw [card_prod (T.G j), nsmul_eq_mul, Finset.card_univ]; push_cast; ring
  have kk : ∀ {m : ℕ} {a e : ℝ}, a ≤ C₀ * m → mu m ≤ e → a + C * e ≤ (C + |C₀|) * e := fun {m a e} p q => by
    nlinarith [mul_le_mul (le_abs_self C₀) ((le_mu m).trans q) (Nat.cast_nonneg _) h0]
  have km : ∀ {e : ℝ}, 0 ≤ e → C * e ≤ (C + |C₀|) * e := fun p => mul_le_mul_of_nonneg_right (by linarith) p
  let F := fn hM hF
  have tp := Adm.top M S.amb
  let u : ∀ j, ℕ → A.M.Sub (S.amb.k j) := fun j b => fam fun _ => c j b
  have wu : ∀ j b, A.Word (u j b) := fun j b => wf fun _ => ((hc j).2 b).1
  have cu : ∀ j, Chn (u j) (F.m j) := fun j => isChain_pi (hc j).1
  let T₀ : Fm A S.amb := Fm.on tp u (.of_forall wu)
  have lu : ∀ j b, (T₀.X j b).len dg (S.s.r j) ≤ S.s.r j * val (u j b) + (C + |C₀|) * mu (T₀.N j) := fun j b =>
    (sub_le_iff_le_add'.1 (abs_le.1 ((Fl ℚ).even_plain _ _ _ (S.s.r_pos j).le (wu j b))).2).trans
      (add_le_add_right (km (mu_nonneg _)) _)
  have hT : IsChainTopToBottom F V.Λ T₀ := by
    refine ⟨Fm.of₀ M le_rfl (tp.ok.mono fun j o b => M.on _ o ((cu j).1 b.le_succ)),
      (congrArg _ (funext fun j => congrArg Obj.plain (cu j).2.1)).trans V.Λ.cls_top,
      (ValLat.eq_of_le_of_val_le bot_le ?_).symm⟩
    rw [RkLat.val_bot]
    refine (V.Λ.val_cls _ (T₀.adm F.m)).le' (T₀.sm.mu (C + |C₀|)) (.of_forall fun j => ?_)
    simpa only [(cu j).2.2, RkLat.val_bot, mul_zero, zero_add] using lu j (F.m j)
  obtain ⟨G, _, g, hg⟩ := exists_g F M Ln hT
  refine ⟨G, inferInstance, g, fun dp c' x y K e hx => cv ?_, fun x y K hx => cv ?_, fun t K N _ v a ht x y => ?_⟩
  · obtain ⟨d, hd⟩ := hM.2
    have ad := Wb.adm_redL S (A := A) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top)
    rw [← Wb.ev_iff S] at hx hd
    have px := hx.mono fun j p => p _ (.inl rfl)
    have py := hx.mono fun j p => p _ (.inr rfl)
    have ee : ∀ {x : ∀ j, W.Tj j}, (∀ᶠ j in (S.s.U : Filter ℕ), A.Word (W.e j (x j)) ∧
        HeightForForm dg (W.e j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ K * (T.H j * card (T.G j × B (T.L j)))) →
        LeUpToNullSequence S.s.U (fun j => HeightForForm dg (W.e j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) / (S.s.r j * S.s.w j)) fun _ => 0 := fun p =>
      (le_of_to (NormalizedTendsto.mul₀ dp K)).1.ev (p.mono fun j q =>
        sub_le_sub_right (div_le_div_of_nonneg_right q.2 (S.s.rw_pos j).le) _)
    have b0 : ∀ j, (card (B (T.L j)) : ℝ) ≠ 0 := fun j => Nat.cast_ne_zero.2 Wa.card_B_pos.ne'
    rw [(V.red_cls x ((Wb.ev_iff S).1 (px.mono fun _ p => p.1))).2, (V.red_cls y ((Wb.ev_iff S).1 (py.mono fun _ p => p.1))).2]
    refine (chart F M Ln H hT ad (fun j => ⟨{z | A.Word z ∧ z ∈ Set.range (W.e j)}, ?_, ?_⟩)
      (fun j => S.s.r j * (2 * card (S.P j) / card (B (T.L j)))) (fun j b => W.e j (c' j b)) (abs_nonneg d) (add_nonneg hC h0)
      (fun _ _ p => p.1) (hd.mono fun j p => ?_) (fun j => ?_) (.of_forall fun j b => ?_)
      (x := fun j => W.e j (x j)) (y := fun j => W.e j (y j)) (px.mono fun _ p => ⟨p.1, _, rfl⟩)
      (py.mono fun _ p => ⟨p.1, _, rfl⟩) (ee px) (ee py) (px.mono fun _ p => p.1) (py.mono fun _ p => p.1) (hg _ _)).congr
      fun j => ?_
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_sup p q, _, (W.e j).map_sup' a b⟩
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_inf p q, _, (W.e j).map_inf' a b⟩
    · have sm := p.1.mono (mul_le_mul_of_nonneg_right (le_abs_self d) (h1 j))
      have nn := mul_nonneg (abs_nonneg d) (h1 j)
      refine ⟨fun z q => ⟨((Fl _).even _ _ z _ (S.places j) (S.s.r_pos j).le q.1 ((W.range_e j).le q.2)).trans
        (km (mu_nonneg _)), (neg_le_neg (km (errorTerm_nonneg nn _))).trans ((Fl _).lower _ z _ sm q.1)⟩, fun b => ?_⟩
      rw [e]
      refine ((Fl _).upper _ _ _ sm ((hc j).2 b).1).trans (kk ?_ (mu_le_errorTerm nn _))
      rw [card_prod]; push_cast
      linarith [mul_le_mul_of_nonneg_left ((hc j).2 b).2 (Nat.cast_nonneg (α := ℝ) (card (B (T.L j))))]
    · refine ⟨?_, fun b => ⟨?_, _, rfl⟩⟩
      · simp only [e]; exact isChain_pi (hc j).1
      · rw [e]; exact Arith.word_pi fun _ => ((hc j).2 b).1
    · rw [e]
      refine ⟨(Fl _).ext_fam _ _ _ _ (S.places j), (lu j b).trans_eq (congrArg (· + _) ?_)⟩
      refine (congrArg _ (val_pi _)).trans (Eq.trans ?_ (congrArg _ (val_pi _)).symm)
      have := b0 j
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_prod, card_bool]
      push_cast; field_simp
    · have : jt (c' j) (2 * n j) (x j) (y j) = (card (T.G j × B (T.L j)) : ℝ)⁻¹ *
          jt (fun b => W.e j (c' j b)) (2 * n j) (W.e j (x j)) (W.e j (y j)) := by
        simp only [jt, W.val_e, Finset.mul_sum, mul_sub, SupHomClass.map_sup, InfHomClass.map_inf]
        rfl
      refine Eq.trans (congrArg (· * _) ?_) this.symm
      have := b0 j
      have := (S.s.r_pos j).ne'
      have := (S.card_pos j).ne'
      have : (card (T.G j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
      rw [w_mul, card_prod]; push_cast; field_simp
  · rw [← Wb.ev_iff S] at hx
    have px := hx.mono fun j q p => q p _ (.inl rfl)
    have py := hx.mono fun j q p => q p _ (.inr rfl)
    have ee : ∀ {x : ∀ j, S.P j → A.M.Sub (T.G j)}, (∀ᶠ j in (S.s.U : Filter ℕ), ∀ p, A.Word (x j p) ∧
        -dg.deg (x j p) ≤ K * (H₁ j * card (T.G j))) →
        LeUpToNullSequence S.s.U (fun j => HeightForForm dg (fam (x j)) (euc _) / (S.s.r j * S.s.w j)) fun _ => 0 := fun p =>
      (le_of_to (S.amb.sm.er (abs_nonneg K) C)).1.ev (p.mono fun j q =>
        sub_le_sub_right (div_le_div_of_nonneg_right ((hf (a := K * H₁ j) (by simpa only [mul_assoc] using q)).trans (by
          have a := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) (fine_le hM hF j).1 (h1 j) (abs_nonneg K))
            (Nat.cast_nonneg (α := ℝ) (card (S.amb.k j)))
          have b := le_mul_of_one_le_left (show 0 ≤ |K| * S.s.et j * card (S.amb.k j) from
            mul_nonneg (mul_nonneg (abs_nonneg K) (S.s.et_pos j).le) (Nat.cast_nonneg _)) H.one_le
          simp only [er]; linarith)) (S.s.rw_pos j).le) _)
    have wx := px.mono fun _ q => wf fun p => (q p).1
    have wy := py.mono fun _ q => wf fun p => (q p).1
    refine (chart F M Ln H hT tp (fun j => ⟨{z | A.Word z}, fun _ p _ q => Arith.word_sup p q, fun _ p _ q => Arith.word_inf p q⟩)
      S.s.r u le_rfl (add_nonneg hC h0) (fun _ _ p => p) (.of_forall fun j => ?_) (fun j => ⟨cu j, wu j⟩)
      (.of_forall fun j b => ⟨M.mono (M.admissible_plain (wu j b)) zero_le_one (M.refl _ (M.admissible_plain (wu j b))), lu j b⟩)
      (x := fun j => fam (x j)) (y := fun j => fam (y j)) wx wy (ee px) (ee py) wx wy (hg _ _)).congr fun j => ?_
    · have nn := F.nn le_rfl j
      refine ⟨fun z q => ⟨((Fl ℚ).even_plain _ z _ (S.s.r_pos j).le q).trans (km (mu_nonneg _)),
        (neg_nonpos.2 (mul_nonneg (add_nonneg hC h0) (errorTerm_nonneg nn _))).trans
          ((neg_nonneg.2 (dg.nonpos _ q)).trans (H.plain z q).1)⟩, fun b => (hf fun _ => (hc j).2 b).trans ?_⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (mu_le_errorTerm nn _) hC) _).trans (kk le_rfl (mu_le_errorTerm nn _))
    · refine (congrArg _ ((gradedJoinVal_pi (c j) _ _ _).trans (sum_bool fun p => jt (c j) (2 * n j) (x j p) (y j p)))).trans ?_
      have := (S.s.r_pos j).ne'
      have := (S.card_pos j).ne'
      have : (card (T.G j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
      rw [w_mul]; field_simp
  · classical
    have mo : ∀ {j} {t : Matrix (T.G j) (T.G j) ℂ} {a b : ℝ}, a ≤ b → CBdOn a t 0 → CBdOn b t 0 := fun l p v q =>
      (p v q).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity))
    have l₁ : ∀ j, K * H₁ j ≤ |K| * H₁ j := fun j => mul_le_mul_of_nonneg_right (le_abs_self K) (h1 j)
    have l₂ : ∀ j, K * H₁ j ≤ |K| * S.s.et j := fun j => mul_le_mul (le_abs_self K) (fine_le hM hF j).1 (h1 j) (abs_nonneg K)
    obtain ⟨tm, e⟩ := V.act_eq t ⟨|K|, abs_nonneg K, ht.mono fun j q p =>
      ⟨mo (l₂ j) (q p).1, (q p).2.1.imp fun _ r => ⟨r.1, mo (l₂ j) r.2⟩⟩⟩
    have ec : ∀ X, Adm X → V.act t (V.Λ.cls X) = V.Λ.cls fun j => (X j).map (realMatrixOfComplexFamily (t j)) := fun X p =>
      (e _).trans (LL.map_cls _ _ _ _ tm p)
    rw [← Wb.ev_iff S] at ht
    obtain ⟨t', h'⟩ := Wb.ev_choice (ht.mono fun j q => Classical.skolem.1 fun p => (q p).2.1)
    rw [← V.Λ.cls_rep x, ← V.Λ.cls_rep y, ec _ (V.Λ.rep_adm x), ec _ (V.Λ.rep_adm y)]
    refine act F M Ln M' (t := fun j => realMatrixOfComplexFamily (t j)) (t' := fun j => realMatrixOfComplexFamily (t' j)) (abs_nonneg K) hT ?_
      (Fm.of₀ M (d := 0 + 2) (by norm_num) (ht.mono fun j q b => ?_)) (V.Λ.rep_adm x) (V.Λ.rep_adm y)
      (fun X p => (congrArg val (ec X p)).symm.trans (V.act_val _ _)) (hg _ _) (hg _ _)
    · filter_upwards [ht, h'] with j q r
      refine ⟨Wb.bd_real fun p => mo (l₁ j) (q p).1, Wb.bd_real fun p => mo (l₁ j) (r p).2,
        ((chartLaws ℚ).real_mul _ _).symm.trans ?_⟩
      rw [funext fun p => (r p).1]
      exact ((chartLaws ℚ).real_one _ _).trans (Wb.one_congr _ _)
    · obtain ⟨φ, p₁, p₂⟩ := (Fl ℚ).off_fam (v j) (a j) (fun _ => c j b) (fun _ => c j b) (realMatrixOfComplexFamily (t j)) (0 : Matrix Empty _ ℝ) _ 0
        (S.s.r_pos j).le le_rfl (fun p i => (q p).2.2.2 i b) fun w _ => by
          rw [← funext fun p => (q p).2.2.1, sub_self, zero_mulVec, map_zero]
          exact mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)
      exact ⟨φ, p₁, fun z => p₂ z (zero_mulVec z)⟩

end PeriodBoundGradedLattices
