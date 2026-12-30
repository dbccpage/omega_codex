import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open PeriodBoundGradedLattices.Gr PeriodBoundJetGap.Gq
namespace LowDistanceReduction
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L}
  {O : ℕ → Type} [∀ j, CommRing (O j)] {S : UltrafilterModuleSystem b O CoverAuxTypeFamily} {ι κ : ExponentialSizeIndexSets b}
structure Bd (m : LevelwiseModuleStructure W.L) (S : UltrafilterModuleSystem b O CoverAuxTypeFamily) (ρ : ∀ j, 𝓞 K →+* O j) (v : ∀ ι j, LengthPreservingMonotoneMap (W.L.T ι j) (S.T ι j))
    (R : ∀ j (ι : Type) [Fintype ι], (m.mo j).M.Sub ι →o (S.M j).Sub ι) (a : ℕ → ℝ) : Prop where
  ev : ∀ {ι j} x, S.e ((v ι j).f x) = R j _ (m.e x)
  rl : ∀ j ι [Fintype ι] x, lg (R j ι x) = lg x
  map : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 K)) x, (R j ι x).map (θ.map (ρ j)) ≤ R j κ (x.map (up θ))
  d_map : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 K)) x, A.Word ((m.mo j).ε ι x) →
    a j * (lg (x.map (up θ) : (m.mo j).M.Sub κ) - lg ((R j ι x).map (θ.map (ρ j)) : (S.M j).Sub κ)) ≤ A.tau (zM θ) ((m.mo j).ε ι x)
  d_sup : ∀ C, HtLaws dg C → ∀ j ι [Fintype ι] x y, A.Word ((m.mo j).ε ι x) → A.Word ((m.mo j).ε ι y) →
    a j * (lg (x ⊔ y) - lg (R j ι x ⊔ R j ι y)) + HeightForForm dg ((m.mo j).ε ι (x ⊔ y)) (EmbeddingNormSqForm K ι) + HeightForForm dg ((m.mo j).ε ι (x ⊓ y)) (EmbeddingNormSqForm K ι) ≤
      HeightForForm dg ((m.mo j).ε ι x) (EmbeddingNormSqForm K ι) + HeightForForm dg ((m.mo j).ε ι y) (EmbeddingNormSqForm K ι) + 40 * C * mu (card (ι × B K))
  d_gr : ∀ C, HtLaws dg C → ∀ j ι [Fintype ι] (d : ι → ℕ) (s : ι → GG Name) x, (∀ a a', d a = d a' → s a = s a') → A.Word ((m.mo j).ε ι x) →
    a j * d1 (gradedTranslateSubmodule (S.a j) d s (R j ι x)) (R j ι (gradedTranslateSubmodule (m.mo j).a d s x)) + 2 * HeightForForm dg ((m.mo j).ε ι (gradedTranslateSubmodule (m.mo j).a d 1 x)) (EmbeddingNormSqForm K ι) ≤
      2 * HeightForForm dg ((m.mo j).ε ι x) (EmbeddingNormSqForm K ι) + 4 * (Nat.log 2 (card ι) + 1 : ℕ) * (C * mu (2 * card (ι × B K)))
theorem scale₃ {j} {a x C H : ℝ} (h : card (ι.ι j) * (a * x) ≤ C * (H * card (ι.ι j × B K))) : a * x ≤ C * card (B K) * H :=
  le_of_mul_le_mul_left (h.trans_eq (by rw [card_prod, Nat.cast_mul]; ring)) (ι.pos j)
variable {ρ : ∀ j, 𝓞 K →+* O j} {v : ∀ ι j, LengthPreservingMonotoneMap (W.L.T ι j) (S.T ι j)} {R : ∀ j (ι : Type) [Fintype ι], (m.mo j).M.Sub ι →o (S.M j).Sub ι} {a H : ℕ → ℝ}
section
variable (h : Bd m S ρ v R a) (hH : Bud b H)
include h
theorem Bd.cs_le {C} (l : HtLaws dg C) {j} (p q : W.L.T ι j) (k : A.Word (W.L.e p)) (k' : A.Word (W.L.e q)) :
    card (ι.ι j) * (a j * cs (v ι j) p q) + HeightForForm dg (W.L.e (p ⊔ q)) (EmbeddingNormSqForm K _) + HeightForForm dg (W.L.e (p ⊓ q)) (EmbeddingNormSqForm K _) ≤
      HeightForForm dg (W.L.e p) (EmbeddingNormSqForm K _) + HeightForForm dg (W.L.e q) (EmbeddingNormSqForm K _) + 40 * C * mu (card (ι.ι j × B K)) := by
  have t := h.d_sup C l j _ (m.e p) (m.e q) (by rwa [m.ε_e]) (by rwa [m.ε_e])
  rw [← OrderIso.map_sup, ← OrderIso.map_inf, m.ε_e, m.ε_e, m.ε_e, m.ε_e] at t
  rwa [cs, S.val_e, S.val_e, OrderIso.map_sup, h.ev, h.ev, h.ev, h.rl, ← mul_sub, mul_left_comm (a j), mul_inv_cancel_left₀ (ι.pos j).ne']
include hH
theorem Bd.index_le_const_mul_height (z : ∀ j, ℕ → A.M.Sub Unit) (n : ℕ → ℕ) (s : ∀ j i, z j i ∈ A.steps) (hn : ∀ j, n j * b.H₀ j ≤ 2 * H j)
    (c : ∀ j, ℕ → W.L.T ι j) (e : ∀ j i, c j i = (W.L.dsV ι j).f fun _ => z j i) (hc : ∀ j, PeriodBoundGradedLattices.Chn (c j) (n j)) (C₁ C₂) :
    ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C₁ j, ∀ y ∈ (W.g H ι).Low C₂ j, a j * cj (v ι j) (c j) (n j) x y ≤ C * H j ∧ a j * cs (v ι j) x y ≤ C * H j := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨g, ha⟩ := GB.exists_eventually_size_bound W.small ι
  refine ⟨(C₁ + C₂ + 16 * (1 + 40 * (C * g))) * card (B K), ha.mono fun j u x hx y hy => ?_⟩
  have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
  have o := b.ge j
  have a0 : 0 ≤ C * g := mul_nonneg C0 (nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le o))
  have N0 : (0 : ℝ) ≤ card (ι.ι j × B K) := Nat.cast_nonneg _
  have p0 := mul_nonneg (zero_le_one.trans o) N0
  have p1 := mul_nonneg a0 p0
  have ws : ∀ p q : W.L.T ι j, A.Word (W.L.e p) → A.Word (W.L.e q) → A.Word (W.L.e (p ⊔ q)) ∧ A.Word (W.L.e (p ⊓ q)) := fun p q k k' => by
    rw [W.L.e_sup, W.L.e_inf]; exact ⟨Arith.word_sup k k', Arith.word_inf k k'⟩
  have mu' := mul_le_mul_of_nonneg_left u.mu_le C0
  have t := height_telescope_chain (hc j) ws (fun p => HeightForForm dg (W.L.e p) (EmbeddingNormSqForm K (ι.ι j)))
    (fun p q => card (ι.ι j) * (a j * cs (v ι j) p q)) (m := (1 + 40 * (C * g)) * (b.H₀ j * card (ι.ι j × B K)))
    (fun p q k k' => (h.cs_le Hl p q k k').trans (add_le_add le_rfl (by linarith)))
    (fun p k => le_trans (by linarith) (u.lower C0 (Fl _) _ k))
    (fun i => by
      rw [e, W.L.lattice_directSum_eq]
      exact (GK.height_restriction_le Ta Hl (Fl _) u fun _ => s j i).imp_right fun k => k.trans (by linarith))
    (low' hH hx).1 (low' hH hy).1
  simp only [← mul_add, ← Finset.mul_sum] at t
  have q : (7 * n j + 2) * b.H₀ j ≤ 16 * H j := by nlinarith [hn j, hH j]
  have q' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q N0) (show 0 ≤ 1 + 40 * (C * g) by positivity)
  have w := ws _ _ (low' hH hx).1 (low' hH hy).1
  have p2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n j)) p0
  have p3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n j)) p1
  exact ⟨scale₃ (K := K) (t.trans (by linarith [(low' hH hx).2, (low' hH hy).2])), scale₃ (ι := ι) (j := j) (by
    linarith [(low' hH hx).2, (low' hH hy).2, h.cs_le Hl x y (low' hH hx).1 (low' hH hy).1, u.lower C0 (Fl _) _ w.1, u.lower C0 (Fl _) _ w.2])⟩
theorem Bd.sup_le (C₁ C₂) : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C₁ j, ∀ y ∈ (W.g H ι).Low C₂ j, a j * cs (v ι j) x y ≤ C * H j := by
  have k : PeriodBoundGradedLattices.Chn (fun i => if i = 0 then (⊤ : A.M.Sub Unit) else ⊥) 1 :=
    ⟨fun i i' l => by dsimp only; split_ifs <;> first | omega | simp, rfl, rfl⟩
  exact (h.index_le_const_mul_height hH (fun _ i => if i = 0 then ⊤ else ⊥) (fun _ => 1) (fun _ i => by
    split_ifs; exacts [A.top_mem_steps, A.bot_mem_steps]) (fun j => by have := b.ge j; have := hH j; push_cast; nlinarith) _ (fun _ _ => rfl)
    (fun j => PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => if i = 0 then ⊤ else ⊥) (n := 1) ⟨fun _ _ l _ => k.1 l, rfl, rfl⟩) C₁ C₂).imp
    fun _ t => t.mono fun _ t x hx y hy => (t x hx y hy).2
theorem Bd.gr_le {n} {s : RenamingFamily ι} (f : Fib n s) (C₁) : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C₁ j,
    a j * d1 ((S.grV ι j (n j) (s j)).f ((v ι j).f x)) ((v ι j).f ((W.L.grV ι j (n j) (s j)).f x)) ≤ C * H j := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, ha⟩ := GB.exists_eventually_size_bound W.small ι
  refine ⟨(2 * C₁ + C * (4 * c) + (8 * c + 6) * (C * (64 * c))) * card (B K), ha.mono fun j u x hx => scale₃ (K := K) (ι := ι) (j := j) ?_⟩
  obtain ⟨w, l⟩ := low' hH hx
  have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
  have t := h.d_gr C Hl j _ (n j) (s j) (m.e x) (f j) (by rwa [m.ε_e])
  obtain ⟨e', -, -, g⟩ := @cutGoal A _ _ (n j)
  have lo := u.lower C0 (Fl _) ((m.mo j).ε _ (gradedTranslateSubmodule (m.mo j).a (n j) 1 (m.e x))) (by
    rw [show (m.mo j).ε _ (gradedTranslateSubmodule (m.mo j).a (n j) 1 (m.e x)) = grS (W := A.toLeveledPartitionPartyModel) (fun p => n j p.1) 1 _ from (m.mo j).ε_gr _ _ _, m.ε_e, g]
    exact cuts_word _ w)
  have mg := marg u (hH j) C0 (Nat.le_mul_of_pos_left _ four_pos)
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left u.cH (one_pos.trans_le u.one)
  have hh : C * (2 * c * (b.H₀ j * card (ι.ι j × B K))) ≤ C * (2 * c * (H j * card (ι.ι j × B K))) := by
    gcongr; nlinarith [b.ge j, hH j]
  have p := mul_nonneg C0 (mu_nonneg (2 * card (ι.ι j × B K)))
  rw [m.ε_e] at t
  rw [d1, S.val_e, S.val_e, OrderIso.map_sup, OrderIso.map_inf, S.e_gr _ _ _ (f j), h.ev, h.ev, m.e_gr _ _ _ (f j), ← mul_sub, mul_left_comm (a j),
    mul_inv_cancel_left₀ (ι.pos j).ne']
  exact (le_sub_iff_add_le.2 t).trans (by linarith)
theorem Bd.map_le (θ : Mat (fun _ => 𝓞 K) κ ι) (C₀ C₁ : ℝ) (q : ι.Sim κ) (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) :
    ∃ C, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H ι).Low C₁ j,
      a j * rel ((v κ j).f (W.L.mp (up (θ j)) x)) (S.mp ((θ j).map (ρ j)) ((v ι j).f x)) ≤ C * H j := by
  obtain ⟨Ta, ⟨C, Hl, Fl⟩, -⟩ := HeightLimitLattices.head.2.2.2 A dg
  obtain ⟨c, hc, hc'⟩ := ((GK.eventually_size_bound_atTop W.small ι).and (GK.eventually_size_bound_atTop W.small κ)).exists
  refine ⟨(2 * |C₁| + |C₀| + c + 56 * (C * c)) * card (B K), ?_⟩
  filter_upwards [hc, hc', s, q.le] with j u u' s l x hx
  refine scale₃ (ι := κ) (j := j) ?_
  obtain ⟨tw, a₃⟩ := low' hH hx
  have e : b.H₀ j ≤ H j := (le_self_pow₀ (b.ge j) two_ne_zero).trans (hH j)
  replace u := GK.heightBound_mono u le_rfl e
  replace u' := GK.heightBound_mono u' le_rfl e
  have C0 : 0 ≤ C := zero_le_one.trans Hl.one_le
  obtain ⟨t, et, ht⟩ := GK.int_mat chartLaws_holds u u' s
  rw [← et, ← cast_integralMatrix_eq_rationalMatrix] at ht
  have g := Hl.gate _ _ _ _ _ tw (chartLaws_holds.pos _) (chartLaws_holds.pos _) ht
  have a₁ := u'.lower C0 (Fl _) _ (Arith.word_map (intCastMatrix₂ ℚ (zM (θ j))) tw)
  have a₂ := u.lower C0 (Fl _) _ (Arith.word_inf tw (Arith.word_comap (intCastMatrix₂ ℚ (zM (θ j))) Arith.word_bot))
  have a₄ := mul_le_mul_of_nonneg_left ((mu_mono (Nat.le_mul_of_pos_left _ two_pos)).trans (GK.mu2 u u')) C0
  have H0 := zero_le_one.trans u.one
  have a₅ := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₀) H0) (le_refl (c * H j)))
    (Wa.subobject_length_le_card₂ ((W.L.e x).map (intCastMatrix₂ ℚ (zM (θ j))) : A.M.Sub (κ.ι j × B K))) (sub_length_nonneg _) (add_nonneg (by positivity) u.cH)
  have a₆ : (card (ι.ι j × B K) : ℝ) ≤ 2 * card (κ.ι j × B K) := by
    rw [card_prod, card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l.2 (Nat.cast_nonneg _)
  have a₇ := mul_le_mul_of_nonneg_left a₆ (mul_nonneg C0 u.cH)
  have a₈ := mul_le_mul (le_abs_self C₁) (mul_le_mul_of_nonneg_left a₆ H0) (by positivity) (abs_nonneg _)
  have a₉ := mul_nonneg (mul_nonneg C0 u.cH) (Nat.cast_nonneg (α := ℝ) (card (κ.ι j × B K)))
  have d := h.d_map j (θ j) (m.e x) (by rwa [m.ε_e])
  rw [(Ta.int _ _ tw).1] at g
  rw [m.ε_e] at d
  rw [rel, S.val_e, S.val_e, OrderIso.map_inf, S.e_mp, h.ev, h.ev, m.e_mp, inf_eq_right.2 (h.map _ _ _), h.rl, ← mul_sub, mul_left_comm (a j),
    mul_inv_cancel_left₀ (κ.pos j).ne']
  exact d.trans (by linarith)
end
theorem sm {G : ℕ → ℝ} {r : ℕ → ℕ} {q ε : ℝ} (l : Lil b G (r ·)) (r0 : ∀ j, 0 < r j) (q0 : 0 < q) (C : ℝ) (e : 0 < ε) :
    ∀ᶠ j in (b.U : Filter ℕ), ∀ f, r j * q * f ≤ C * G j → f ≤ ε :=
  ((l.const_mul C).eventually_le_const (show C * 0 < q * ε by simpa using mul_pos q0 e)).mono fun j t f k => by
    have r' : (0 : ℝ) < r j := Nat.cast_pos.2 (r0 j)
    rw [← mul_div_assoc, div_le_iff₀ r'] at t
    exact le_of_mul_le_mul_left (k.trans (t.trans_eq (by ring))) (mul_pos r' q0)
theorem tz {G f : ℕ → ℝ} {r : ℕ → ℕ} {q C : ℝ} (l : Lil b G (r ·)) (r0 : ∀ j, 0 < r j) (q0 : 0 < q) (f0 : ∀ j, 0 ≤ f j)
    (k : ∀ᶠ j in (b.U : Filter ℕ), r j * q * f j ≤ C * G j) : Tendsto f b.U (𝓝 0) :=
  tendsto_order.2 ⟨fun _ n => .of_forall fun j => n.trans_le (f0 j), fun ε e => ((sm l r0 q0 C (half_pos e)).and k).mono fun _ t =>
    (t.1 _ t.2).trans_lt (half_lt_self e)⟩
variable {r : ℕ → ℕ} {q : ℝ} (h : Bd m S ρ v R fun j => r j * q) (hH : Bud b H) (r0 : ∀ j, 0 < r j) (q0 : 0 < q)
include h hH r0 q0
theorem Bd.fine {n : ℕ → ℝ} (n0 : ∀ j, 0 ≤ n j) (l : Lil b (fun j => H j ^ 2 * n j) (r ·)) : Fine S ρ v H n := by
  have k : ∀ (C ε : ℝ), 0 < ε → ∀ᶠ j in (b.U : Filter ℕ), ∀ f g, g ≤ f → r j * q * f ≤ C * H j → n j * g ≤ ε := fun C ε e =>
    (sm l r0 q0 |C| e).mono fun j t f g u w => (mul_le_mul_of_nonneg_left u (n0 j)).trans (t _ (by
      have o : 1 ≤ H j := (one_le_pow₀ (b.ge j)).trans (hH j)
      have := mul_le_mul_of_nonneg_left (w.trans (mul_le_mul (le_abs_self C) (le_self_pow₀ o two_ne_zero) (zero_le_one.trans o) (abs_nonneg _))) (n0 j)
      linarith))
  refine ⟨fun ι C C' ε e => ?_, fun ι κ θ C₀ C s u ε e => ?_, fun ι d s C f ε e => ?_⟩
  · obtain ⟨c, t⟩ := h.sup_le (ι := ι) hH C C'
    exact (t.and (k c ε e)).mono fun j t x hx y hy => t.2 _ _ (by rw [rel, inf_eq_right.2 ((v ι j).f.monotone.le_map_sup _ _)]; exact le_rfl) (t.1 x hx y hy)
  · obtain ⟨c, t⟩ := h.map_le hH θ C₀ C s u
    exact (t.and (k c ε e)).mono fun j t x hx => t.2 _ _ le_rfl (t.1 x hx)
  · obtain ⟨c, t⟩ := h.gr_le hH f C
    exact (t.and (k c ε e)).mono fun j t x hx => t.2 _ _ (sub_le_sub (val_mono le_sup_right) (val_mono (inf_comm _ _).le)) (t.1 x hx)
variable (l : Lil b H (r ·))
include l
theorem Bd.iso {x y} (hx : x ∈ W.K H ι) (hy : y ∈ W.K H ι) :
    dist ((um (W.L.U ι) (S.U ι) (v ι)).fil x) ((um (W.L.U ι) (S.U ι) (v ι)).fil y) = dist x y := by
  have k : ∀ x ∈ (W.g H ι).K (W.L.U ι), ∀ y ∈ (W.g H ι).K (W.L.U ι),
      val ((um (W.L.U ι) (S.U ι) (v ι)).f x ⊔ (um (W.L.U ι) (S.U ι) (v ι)).f y) = val ((identityValuationMap _).f x ⊔ (identityValuationMap _).f y) := by
    rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
    obtain ⟨c, t⟩ := h.sup_le (ι := ι) hH C C'
    have t := (tz l r0 q0 (fun j => cs_nn (v ι j) (x j) (y j)) ((t.and (hx.and hy)).mono fun j t => t.1 _ t.2.1 _ t.2.2)).congr fun j =>
      congrArg (· - _) ((v ι j).hv _)
    rw [ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
    exact (sub_eq_zero.1 (tendsto_nhds_unique (((W.L.U ι).tendsto_val (x ⊔ y)).sub ((S.U ι).tendsto_val _)) t)).symm.trans
      (congrArg _ (SupHomClass.map_sup _ _ _))
  exact le_antisymm (PeriodBoundGradedLattices.Gd.dist_le_cl _ (identityValuationMap _) (fun x a y c => (k x a y c).le) hx hy) (PeriodBoundGradedLattices.Gd.dist_le_cl (identityValuationMap _) _ (fun x a y c => (k x a y c).ge) hx hy)
theorem Bd.gr {e} {s : RenamingFamily ι} (f : Fib e s) {x} (hx : x ∈ W.K H ι) :
    (um (W.L.U ι) (S.U ι) (v ι)).fil (W.S.gr e s x) = S.gr e s ((um (W.L.U ι) (S.U ι) (v ι)).fil x) := by
  refine (fil_c _ _ _).symm.trans ((Fil.ext (funext fun c => Gw.eq_cl _ _ ?_ (hx c))).trans (fil_c _ _ _))
  rintro _ ⟨x, C, rfl, hx⟩
  obtain ⟨c, t⟩ := h.gr_le hH f C
  rw [f_c, f_c, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
  exact (eq_of_d1 (tendsto_nhds_unique ((S.U ι).tendsto_d1 _ _) (tz l r0 q0 (fun _ => d1_nonneg _ _) ((t.and hx).mono fun j t => t.1 _ t.2)))).symm
theorem Bd.dist_reduction_eq_dist_graded (c : Chain) (g : GrW S (fun j i => R j Unit (m.chn c j i)) fun j => 2 * c.n j) (pw : ∀ j U, R j (ι.ι j) (Sub.pow _ U) = (R j _ U).pow _)
    (hn : ∀ j, c.n j * b.H₀ j ≤ H j) {x y} (hx : x ∈ W.K H ι) (hy : y ∈ W.K H ι) :
    dist (g.D.red ((um (W.L.U ι) (S.U ι) (v ι)).fil x)) (g.D.red ((um (W.L.U ι) (S.U ι) (v ι)).fil y)) = dist ((W.S.Gr c ι).f x) ((W.S.Gr c ι).f y) := by
  have ch := fun j => PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (c.x j)) _ (c.pos j)
  have hc := fun j => PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)
    ⟨fun _ _ l _ => (ch j).1 l, funext fun _ => (ch j).2.1, funext fun _ => (ch j).2.2⟩
  have gv : ∀ j (x y : S.T ι j), val ((g.D.v ι j).f x ⊔ (g.D.v ι j).f y) =
      PeriodBoundGradedLattices.jt (fun i => (v ι j).f ((W.L.dsV ι j).f fun _ => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)) (2 * c.n j) x y := fun j x y => by
    have e : ∀ U, m.e ((W.L.dsV ι j).f fun _ => U) = ((m.mo j).up U).pow _ := fun U =>
      (m.mo j).inj ((m.ε_e _).trans ((W.L.lattice_directSum_eq fun _ => U).trans ((m.mo j).ε_pow _).symm))
    rw [UltrafilterModuleSystem.val_e, OrderIso.map_sup, Dg.e_v, Dg.e_v, GrW.jt, inv_mul_eq_iff_eq_mul₀ (ι.pos j).ne',
      ← PeriodBoundGradedLattices.Ov.graded_join_term_map_of_scaling S.e _ (OrderIso.map_sup _) (OrderIso.map_inf _) fun x => by
        rw [UltrafilterModuleSystem.val_e, mul_inv_cancel_left₀ (ι.pos j).ne']; rfl]
    exact congrArg (PeriodBoundGradedLattices.jt · _ _ _) (funext fun i => ((h.ev _).trans ((congrArg _ (e _)).trans (pw _ _))).symm)
  let E := (um (S.U ι) (g.S'.U ι) (g.D.v ι)).comp (um (W.L.U ι) (S.U ι) (v ι))
  have k : ∀ x ∈ (W.g H ι).K (W.L.U ι), ∀ y ∈ (W.g H ι).K (W.L.U ι), val (E.f x ⊔ E.f y) = val ((W.L.g c ι).f x ⊔ (W.L.g c ι).f y) := by
    rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
    obtain ⟨_, t⟩ := h.index_le_const_mul_height hH (fun j i => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i) (fun j => 2 * c.n j) (stp c)
      (fun j => by push_cast; linarith [hn j]) _ (fun _ _ => rfl) hc C C'
    have t := squeeze_zero_norm (fun j => (Real.norm_eq_abs _).trans_le (abs_joinSum_sub_le (v ι j) (hc j) (x j) (y j))) (by simpa only [mul_zero] using
      (tz l r0 q0 (fun j => joinColength_nonneg (v ι j) (x j) (y j)) ((t.and (hx.and hy)).mono fun j t => (t.1 _ t.2.1 _ t.2.2).1)).const_mul 2)
    rw [f_c, f_c, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ← SupHomClass.map_sup]
    exact sub_eq_zero.1 (tendsto_nhds_unique ((((g.S'.U ι).tendsto_val _).congr fun j => gv j _ _).sub (W.L.tendsto_pair_law c ι x y)) t)
  exact (congrArg₂ dist (fil_c _ _ _) (fil_c _ _ _)).symm.trans
    (le_antisymm (PeriodBoundGradedLattices.Gd.dist_le_cl E _ (fun x a y c => (k x a y c).le) hx hy) (PeriodBoundGradedLattices.Gd.dist_le_cl _ E (fun x a y c => (k x a y c).ge) hx hy))
end LowDistanceReduction

end TranscendenceDegreeOne.E
