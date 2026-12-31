import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeAtPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
open PeriodBoundGradedLattices Pl Scale Soft Tower Tower.Sight in
theorem place {A : Arith} {dg : Degree A} {T : Tower} {S : T.Sight} (Λ : Lim dg S.amb) {Tj : ℕ → Type} [∀ j, RkLat (Tj j)]
    (E : ∀ j, BoundedLatticeHom (Tj j) (A.M.Sub (T.G j × B (T.L j)))) (ve : ∀ j x, val x = (card (T.G j × B (T.L j)) : ℝ)⁻¹ * lg (E j x))
    (re : ∀ j, Set.range (E j) = {S | Stable S}) (H₁ : ℕ → ℝ) (n : ℕ → ℕ) (c : ∀ j, ℕ → A.M.Sub (T.G j)) (C₀ : ℝ) (hM : Mid T H₁)
    (hF : Fine S n H₁) (hc : ∀ j, Chn (c j) (2 * n j) ∧ ∀ b, A.Word (c j b) ∧ -dg.deg (c j b) ≤ C₀ * card (T.G j)) :
    ∃ (G : Type 1) (_ : RkLat G) (g : LengthPreservingMonotoneMap Λ.W G),
    (Deep S → ∀ (c' : ∀ j, ℕ → Tj j) (x y : ∀ j, Tj j) (C : ℝ), (∀ j b, E j (c' j b) = ext (T.L j) (c j b)) →
      (∀ᶠ j in (T.U : Filter ℕ), ∀ u ∈ ({x j, y j} : Set _), A.Word (E j u) ∧
        HeightForForm dg (E j u) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ C * (T.H j * card (T.G j × B (T.L j)))) →
      Tendsto (fun j => jt (c' j) (2 * n j) (x j) (y j)) T.U
        (𝓝 (val (g.f (Λ.cls fun j => redL (S.σ j) (E j (x j))) ⊔ g.f (Λ.cls fun j => redL (S.σ j) (E j (y j))))))) ∧
    ∀ (x y : ∀ j, S.P j → A.M.Sub (T.G j)) (C : ℝ), (∀ᶠ j in (T.U : Filter ℕ), ∀ p, ∀ u ∈ ({x j p, y j p} : Set _),
        A.Word u ∧ -dg.deg u ≤ C * (S.s.et j * card (T.G j))) →
      Tendsto (fun j => (∑ p, jt (c j) (2 * n j) (x j p) (y j p)) / (card (S.P j) * card (T.G j))) T.U
        (𝓝 (val (g.f (Λ.cls fun j => Obj.plain (fam (x j))) ⊔ g.f (Λ.cls fun j => Obj.plain (fam (y j)))))) := by
  obtain ⟨Ta, ⟨C, H, Fl⟩, hL⟩ := head.2.2.2 A dg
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
  have hT : IsChainTopToBottom F Λ T₀ := by
    refine ⟨Fm.of₀ M le_rfl (tp.ok.mono fun j o b => M.on _ o ((cu j).1 b.le_succ)),
      (congrArg _ (funext fun j => congrArg Obj.plain (cu j).2.1)).trans Λ.cls_top,
      (ValLat.eq_of_le_of_val_le bot_le ?_).symm⟩
    rw [RkLat.val_bot]
    refine (Λ.val_cls _ (T₀.adm F.m)).le' (T₀.sm.mu (C + |C₀|)) (.of_forall fun j => ?_)
    simpa only [(cu j).2.2, RkLat.val_bot, mul_zero, zero_add] using lu j (F.m j)
  obtain ⟨G, _, g, hg⟩ := exists_g F M Ln hT
  refine ⟨G, inferInstance, g, fun dp c' x y K e hx => cv ?_, fun x y K hx => cv ?_⟩
  · obtain ⟨d, hd⟩ := hM.2
    have ad := Wb.adm_redL S (A := A) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top)
    rw [← Wb.ev_iff S] at hx hd
    have px := hx.mono fun j p => p _ (.inl rfl)
    have py := hx.mono fun j p => p _ (.inr rfl)
    have ee : ∀ {x : ∀ j, Tj j}, (∀ᶠ j in (S.s.U : Filter ℕ), A.Word (E j (x j)) ∧
        HeightForForm dg (E j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) ≤ K * (T.H j * card (T.G j × B (T.L j)))) →
        LeUpToNullSequence S.s.U (fun j => HeightForForm dg (E j (x j)) (EmbeddingNormSqForm (T.L j) (T.G j)) / (S.s.r j * S.s.w j)) fun _ => 0 := fun p =>
      (le_of_to (NormalizedTendsto.mul₀ dp K)).1.ev (p.mono fun j q =>
        sub_le_sub_right (div_le_div_of_nonneg_right q.2 (S.s.rw_pos j).le) _)
    have b0 : ∀ j, (card (B (T.L j)) : ℝ) ≠ 0 := fun j => Nat.cast_ne_zero.2 Wa.card_B_pos.ne'
    refine (chart F M Ln H hT ad (fun j => ⟨{z | A.Word z ∧ z ∈ Set.range (E j)}, ?_, ?_⟩)
      (fun j => S.s.r j * (2 * card (S.P j) / card (B (T.L j)))) (fun j b => E j (c' j b)) (abs_nonneg d) (add_nonneg hC h0)
      (fun _ _ p => p.1) (hd.mono fun j p => ?_) (fun j => ?_) (.of_forall fun j b => ?_)
      (x := fun j => E j (x j)) (y := fun j => E j (y j)) (px.mono fun _ p => ⟨p.1, _, rfl⟩)
      (py.mono fun _ p => ⟨p.1, _, rfl⟩) (ee px) (ee py) (px.mono fun _ p => p.1) (py.mono fun _ p => p.1) (hg _ _)).congr
      fun j => ?_
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_sup p q, _, (E j).map_sup' a b⟩
    · rintro _ ⟨p, a, rfl⟩ _ ⟨q, b, rfl⟩
      exact ⟨Arith.word_inf p q, _, (E j).map_inf' a b⟩
    · have sm := p.1.mono (mul_le_mul_of_nonneg_right (le_abs_self d) (h1 j))
      have nn := mul_nonneg (abs_nonneg d) (h1 j)
      refine ⟨fun z q => ⟨((Fl _).even _ _ z _ (S.places j) (S.s.r_pos j).le q.1 ((re j).le q.2)).trans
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
          jt (fun b => E j (c' j b)) (2 * n j) (E j (x j)) (E j (y j)) := by
        simp only [jt, ve, Finset.mul_sum, mul_sub, SupHomClass.map_sup, InfHomClass.map_inf]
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
        -dg.deg (x j p) ≤ K * (S.s.et j * card (T.G j))) →
        LeUpToNullSequence S.s.U (fun j => HeightForForm dg (fam (x j)) (euc _) / (S.s.r j * S.s.w j)) fun _ => 0 := fun p =>
      (le_of_to (S.amb.sm.er (abs_nonneg K) C)).1.ev (p.mono fun j q =>
        sub_le_sub_right (div_le_div_of_nonneg_right ((hf (a := K * S.s.et j) (by simpa only [mul_assoc] using q)).trans (by
          have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (S.s.et_pos j).le)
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

end GB
end PeriodBoundConeSystems
