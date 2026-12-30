import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Part01
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.Induction
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties
import Gln.AbcConjecture.Foundations.WittJets.ExactJets.Lifts.LevelFiltration
import Gln.AbcConjecture.Foundations.JetTheory.WindowJets.DigitCone
import Gln.AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings
import Gln.AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

open Filter Topology Fintype MeasureTheory
open scoped NNReal
noncomputable section
namespace PeriodBoundJetGap.Gap.Bn
open AbcFoundations HCone JetTheory
variable {A : Arith} {d : Degree A} {C : ℝ}
def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} {n : ℕ} {η l : ℝ}
    (T : Window D n η l) (h : JetTheory.Par p η l) : Tower W n l η where
  G := T.G
  q := T.q
  f := T.f
  G_zero E _ := T.G_zero E
  GIsNormalPoint := T.GWindowIsNormalPoint
  G_flat j hj := T.G_le j j le_rfl hj
  G_neg j hj E hE := by simpa using T.G_unit j hj (-1) E hE
  G_mod j hj E E' _ _ := T.G_mod j hj E E'
  G_le := T.G_le_F
  G_nrm j hj E hE := ⟨(T.G_mass j hj E hE).2, WindowTowerLifts.subGaussian_jet T (by linarith [h.p7]) hj hE⟩
  mix_normalPoint j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  mix_le j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  mix_nrm _ hj _ hα _ hE := WindowTowerLifts.mix_nrm T hj h hα hE
  q_normalPoint := T.q_normalPoint
  q_le := T.q_le
  q_nrm := T.q_nrm
  f_normalPoint := T.f_normalPoint
  f_le := T.f_le_F
  f_nrm := T.f_nrm
  Phi_subG j hj E₁ E₂ hE := (T.subG j hj 1 le_rfl E₁ E₂ hE).2.2.2
  Phi_mod j hj _ _ _ _ hE hs := WindowTowerLifts.PShift.label_linearForm_congr (y := UniformVariablePoint.mul (WindowUpperEndNNReal η l) (T.G j)) (T.q_shift j hj) hE hs
  cut_nodes _ hj _ hr _ _ hE := WindowTowerLifts.cut_nodes T hj hE h.p7 hr
  meet_near j hj ρ hρ E hE := ⟨(T.meet_near_jet j hj ρ hρ).1.inN E hE, (T.meet_near_jet j hj ρ hρ).2 E hE⟩
  prZ_line j hj ϱ hϱ E E' hE := by
    have line : ln E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [ln, Int.cast_natCast]
    exact line ▸ T.proj_shift_eq j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hϱ) E E' hE
  nodes_mix _ hj _ _ s _ _ _ hk hc hα hα₁ hE := WindowTowerLifts.nodes_mix T hj hE hk hc h hα hα₁ s
  nodes_Phi _ hj _ _ s _ _ hk hc hE := WindowTowerLifts.nodes_Phi T hj hE hk hc s

theorem site {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (c : Core W) (D : Digits c.W') {η l : ℝ} (h : JetTheory.Par p η l) :
    ∃ S : Site W 1 l η, ∀ E, Unif E → S.inc (S.T.G 1 E) = c.inc (D.band (windowIndicator η l) (dig p 0 ∘ E)) := by
  obtain ⟨L⟩ := exists_levels (D := D) h
  obtain ⟨T, -⟩ := WittJets.LevelWindow.exists_window h L 1
  refine ⟨⟨c.W', c.φ, c.lg Unit, c.g, c.F, tower T h⟩, fun E u => congrArg c.inc ?_⟩
  have := T.G_near 1 le_rfl E u
  rw [ResidueFiltrationSum, digitSum, Finset.range_one, finsetBoxSum_singleton₂, finsetBoxSum_singleton₂, show red p 0 ∘ E = fun _ => 0 from
    funext fun _ => Subsingleton.elim (α := ZMod 1) _ _, varFiltration_const, if_pos one_pos] at this
  exact near_zero.1 this

theorem small (hA : HeightLaws d C) (a₅ : ℕ) : ∃ c, SmallLifts d 1 10 1 a₅ c := by
  obtain ⟨a₄, h₅⟩ := g_five hA le_rfl one_pos a₅
  obtain ⟨a₃, h₄⟩ := g_four hA le_rfl one_pos a₄
  obtain ⟨a₂, h₃⟩ := g_three hA le_rfl one_pos a₃
  obtain ⟨a₁, h₂⟩ := g_two hA le_rfl one_pos a₂
  obtain ⟨c₂, k₂⟩ := h₂ 0
  obtain ⟨c₃, k₃⟩ := h₃ c₂
  obtain ⟨c₄, k₄⟩ := h₄ c₃
  obtain ⟨c₅, k₅⟩ := h₅ c₄
  refine ⟨c₅, k₅ (k₄ (k₃ (k₂ (smallLifts_zero hA le_rfl _))) ?_)⟩
  filter_upwards [smallLifts_zero (n := 1) hA le_rfl a₃, ev_lam_ge 1] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl (pow_le_pow_right₀ m (Nat.zero_le _)), hl⟩

theorem par_of {s : Sc} (h : s.Adm 10) {p : ℕ} (l : s.J ^ 10 ≤ p) : JetTheory.Par p s.eta s.lam := by
  have t : (10 : ℝ) ≤ s.t := by exact_mod_cast h.1
  have a := (h.mono (show 1 ≤ 10 by norm_num)).2.1
  have b := (h.mono (show 2 ≤ 10 by norm_num)).2.2
  rw [pow_one] at a
  have j : s.J ≤ p := (le_self_pow₀ (by nlinarith) (by norm_num)).trans l
  refine ⟨by exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith), pow_pos (inv_pos.2 (show 0 < s.t by linarith)) _, ?_, by linarith,
    by nlinarith⟩
  change s.t⁻¹ ^ 2 < _
  rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith

abbrev Cr (A : Arith) := ∀ p : Nat.Primes, Core (show ResData p.1 from A.res p)
theorem one (hA : HeightLaws d C) (a : ℕ) : ∃ k : ℕ, ∀ᶠ s : Sc in adm, ∀ (c : Cr A) (D : ∀ p, Digits (c p).W') (V : NameSampleSpace → ℤ), Loc V →
    (∀ p : PrimeWindow₂ 10 s.J, ∃ E, Unif E ∧ pr (fun ω => E ω ≠ rs p.1.1 V ω) ≤ 2 * s.J⁻¹ ^ 5) → (∀ ω, |(V ω : ℝ)| ≤ s.J ^ 90) →
    ∃ y, IsRat d y (s.t + 1) (s.lam ^ k) ∧ Most (s.er a) fun p : PrimeWindow₂ 10 s.J => ∀ E, Hat s E V →
      dist (A.reduceFiltration p.1 y) ((c p.1).inc ((D p.1).band (windowIndicator s.eta s.lam) E)) ≤ s.er a := by
  obtain ⟨k, h⟩ := small hA a
  refine ⟨k, ?_⟩
  filter_upwards [h, ev_adm 10, ev_J_ge 1] with s H m j c D V L f b
  choose S hS using fun p : PrimeWindow₂ 10 s.J => site (c p.1) (D p.1) (par_of m p.2.1)
  let φ := fun p : ℕ => ZMod.ringEquivCongr (pow_one p).symm
  have e : ∀ (p : ℕ) (E : NameSampleSpace → ZMod p), pr (fun ω => (φ p ∘ E) ω ≠ rs _ V ω) = pr fun ω => E ω ≠ rs p V ω := fun p E =>
    FiniteVariables.prob_congr₂ fun ω => by rw [rs, rs, ← map_intCast (φ p)]; exact (φ p).injective.ne_iff
  obtain ⟨y, hy, hl⟩ := H S V ⟨L, fun p => let ⟨E, u, k⟩ := f p; ⟨φ _ ∘ E, u.comp (balanced_equiv (φ _).toEquiv), (e _ E).trans_le k⟩⟩
    fun ω => (b ω).trans (by
      have : s.J ^ 70 ≤ s.base 1 10 := Nat.le_ceil _
      have := pow_le_pow_left₀ (by positivity) this 50
      rw [← pow_mul] at this
      have := pow_le_pow_right₀ j (show 90 ≤ 70 * 50 by norm_num)
      simp only [Sc.sz, ex]
      push_cast
      linarith)
  refine ⟨y, hy, Most.mono hl le_rfl fun p k E u => ?_⟩
  have u' := u.1.comp (balanced_equiv (φ p.1.1).toEquiv)
  refine le_trans (le_of_eq (congrArg _ (Eq.trans (congrArg (fun E => (c p.1).inc ((D p.1).band _ E)) (funext fun ω => ?_))
    (hS p _ u').symm))) (k _ ⟨u', (e _ E).trans_le u.2⟩)
  change _ = dig _ 0 (φ _ (E ω))
  rw [dig, pow_zero, Nat.div_one, ZMod.ringEquivCongr_val, ZMod.natCast_zmod_val]

theorem jetGap_lemma4 {I J : Finset Name} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : WOn I S) (le : I ⊆ J) : WOn J S :=
  PP.Word.mono (𝒰 := stepsOn LeveledPartitionParty.Plus A.F I) (𝒱 := stepsOn LeveledPartitionParty.Plus A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono_set le, e⟩) h
theorem word_on {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Word S) : ∃ I, WOn I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, WOn I S) → (∃ I, WOn I T) →
      ∃ I, WOn I S ∧ WOn I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, jetGap_lemma4 a Finset.subset_union_left, jetGap_lemma4 b Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
theorem jetGap_lemma3 {g : Ren} {I I' J : Finset Name} (h : ExchangesNames g I I') (hJ : Disjoint J (I ∪ I')) {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (w : WOn (J ∪ I) S) : WOn (J ∪ I') ((A.act.hom g).app ι S) := by
  obtain ⟨τ, hg, inv, rfl, fix⟩ := h
  have fj : ∀ n ∈ J, nameMap τ n = n := fun n a =>
    have := Finset.disjoint_left.1 hJ a
    fix n (fun k => this (Finset.mem_union_left _ k)) fun k => this (Finset.mem_union_right _ k)
  have inj : Function.Injective (nameMap τ) := Function.LeftInverse.injective inv
  have k : ∀ n, nameMap τ n ∈ J ∪ I.image (nameMap τ) ↔ n ∈ J ∪ I := fun n => by
    rw [Finset.mem_union, Finset.mem_union, inj.mem_finset_image]
    exact or_congr ⟨fun a => inj (fj _ a) ▸ a, fun a => (fj n a).symm ▸ a⟩ Iff.rfl
  have sur : Function.Surjective (nameMap τ) := Function.RightInverse.surjective inv
  refine (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
    .gen ⟨_, b, hx.move g.2, hI.move (Setoid.ext fun ω ω' => ?_) (Setoid.ext fun ω ω' => ?_), e ▸ A.act_F g x b hx⟩) w
  · rw [hg]
    refine FreshCopies.fine_iff.trans (Iff.trans ?_ (FreshCopies.fine_iff.trans sur.forall).symm)
    exact forall_congr' fun n => imp_congr (k n).symm Iff.rfl
  · rw [hg]
    refine FreshCopies.off_iff.trans (Iff.trans ?_ (FreshCopies.off_iff.trans sur.forall).symm)
    exact forall_congr' fun n => imp_congr (k n).symm.not Iff.rfl
theorem names {y : A.M.F} (h : A.Fin' y) {Γ : Type} {V : NameSampleSpace → Γ} {I : Finset Name} (hV : DependsOn V (I : Set Name)) (I' : Finset Name) :
    ∃ (g : Ren) (I'' : Finset Name), Disjoint I'' I' ∧ variableMap₂ g V = V ∧ ∀ b, WOn (I ∪ I'') ((g • y).step b) := by
  choose! J hJ using fun (S : A.M.Sub Unit) (hS : A.Word S) => word_on hS
  obtain ⟨g, I'', k, e⟩ := exists_exchange_disjoint (h.1.toFinset.biUnion J \ I) (I ∪ I')
  simp only [Finset.disjoint_union_right] at k
  have dj : Disjoint I (h.1.toFinset.biUnion J \ I ∪ I'') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, k.2.1.symm⟩
  refine ⟨g, I'', k.2.2, Renaming.varMove_eq_of_disjoint e.renaming.1 dj.symm hV, fun b => jetGap_lemma3 e dj (jetGap_lemma4 (hJ _ (h.2 b)) ?_)⟩
  rw [Finset.union_sdiff_self_eq_union]
  exact (Finset.subset_biUnion_of_mem J (h.1.mem_toFinset.2 ⟨b, rfl⟩)).trans Finset.subset_union_right

theorem steps (hA : HeightLaws d C) {y : A.M.F} {R B δ : ℝ} (h : IsRat d y R B) (δ0 : 0 < δ) :
    ∃ w, IsRat d w (R + 4 * δ) B ∧ dist w y ≤ 2 * δ ∧ ∀ b, δ * -d.deg (w.step b) ≤ B := by
  obtain ⟨w, f, m, l, n, k⟩ := h.round hA δ0 le_rfl
  refine ⟨w.ctr, (IsRat.ctr hA f m.2).mono (by linarith) l, (dist_centered_le (mass_arith A) w h.mean).1.trans n, fun b => ?_⟩
  change δ * -d.deg (w.step (b - -w.mean)) ≤ B
  generalize b - -w.mean = b
  refine le_trans ?_ l
  rw [Degree.D, ← integral_neg]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Set.Ioc (δ * (⌈b / δ⌉ - 1)) (δ * ⌈b / δ⌉)) (d.integrable_deg f).neg
    (.of_forall fun a => neg_nonneg.2 (d.nonpos _ (f.2 a))))
  rw [setIntegral_congr_fun (g := fun _ => -d.deg (w.step b)) measurableSet_Ioc fun a x => ?_, setIntegral_const,
    Real.volume_real_Ioc_of_le (by nlinarith), smul_eq_mul]
  · ring
  · change -d.deg (w.step a) = _
    rw [m.1 a, m.1 b, show ⌈a / δ⌉ = ⌈b / δ⌉ from Int.ceil_eq_iff.2 ⟨(lt_div_iff₀' δ0).2 x.1, (div_le_iff₀' δ0).2 x.2⟩]

def wl (η x : ℝ) (i : ℕ) : ℝ := x * Real.exp (i * wd η) / (1 - η / 4)
def gam (η x : ℝ) (N : ℕ) : ℝ → ℝ≥0 := ∑ i ∈ Finset.range N, windowIndicator η (wl η x i)
variable {η x : ℝ} {N p : ℕ}
theorem wd_pos (a : 0 < η) (b : η < 1 / 4) : 0 < wd η := Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
theorem wl_mem (a : 0 < η) (b : η < 1 / 4) (x0 : 0 ≤ x) (h : N * wd η ≤ Real.log 2) : ∀ i < N, x ≤ wl η x i ∧ wl η x i ≤ 4 * x := by
  intro i l
  have w := wd_pos a b
  have e₁ := Real.one_le_exp (show 0 ≤ i * wd η by positivity)
  have e₂ : Real.exp (i * wd η) ≤ 2 := (Real.le_log_iff_exp_le two_pos).1
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast l.le) w.le).trans h)
  rw [wl, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith
theorem gam_val (a : 0 < η) (b : η < 1 / 4) (x0 : 0 ≤ x) (N : ℕ) (μ) :
    gam η x N μ = 0 ∨ gam η x N μ = 1 ∧ x ≤ μ ∧ μ < x * Real.exp (N * wd η) := by
  induction N with
  | zero => exact .inl rfl
  | succ N ih =>
    have w := wd_pos a b
    have n : (1 - η / 4) ≠ 0 := by linarith
    have e₁ : lo η (wl η x N) = x * Real.exp (N * wd η) := by rw [lo, wl, div_mul_cancel₀ _ n]
    have e₂ : hi η (wl η x N) = x * Real.exp ((N + 1 : ℕ) * wd η) := by
      rw [hi, wl, Nat.cast_succ, add_one_mul, Real.exp_add _ (wd η), show Real.exp (wd η) = _ from
        Real.exp_log (div_pos (by linarith) (by linarith))]
      ring
    rw [gam, Finset.sum_range_succ, ← gam, Pi.add_apply, windowIndicator, win, e₁, e₂]
    by_cases k : μ ∈ Set.Ioo (x * Real.exp (N * wd η)) (x * Real.exp ((N + 1 : ℕ) * wd η))
    · rw [Set.indicator_of_mem k, ih.resolve_right fun z => z.2.2.not_gt k.1, zero_add]
      exact .inr ⟨rfl, (le_mul_of_one_le_right x0 (Real.one_le_exp (by positivity))).trans k.1.le, k.2⟩
    · rw [Set.indicator_of_notMem k, add_zero]
      exact ih.imp_right fun z => ⟨z.1, z.2.1, z.2.2.trans_le (by gcongr; exact Nat.le_succ _)⟩
variable [Fact p.Prime]
theorem jetGap_lemma2 : IsBoundedBorelProfile p (gam η x N) := WindowJets.isBoundedBorelProfile_sum fun _ _ => isBoundedBorelProfile_windowIndicator _ _
theorem gam_int (h : ∀ i < N, JetTheory.Par p η (wl η x i)) : ∫ μ, (gam η x N μ : ℝ) ∂logMeasure₂ p = N * wd η := by
  simp only [gam, Finset.sum_apply, NNReal.coe_sum]
  have k := fun i (l : i ∈ Finset.range N) => h i (Finset.mem_range.1 l)
  rw [integral_finset_sum _ fun i l => Integrable.of_integral_ne_zero ((k i l).integral_windowIndicator_moments.1.trans_ne (wd_pos (k i l).η0 (k i l).η4).ne'),
    Finset.sum_congr rfl fun i l => (k i l).integral_windowIndicator_moments.1]
  simp
theorem jetGap_lemma1 {W : ResData p} (c : Core W) (D : Digits c.W') {E} (u : Unif E) (N : ℕ) :
    c.inc (D.band (gam η x N) E) = JetTheory.boxSum (fun i => c.inc (D.band (windowIndicator η (wl η x i)) E)) N := by
  induction N with
  | zero => exact (congrArg c.inc (D.zero u)).trans c.inc_zero
  | succ N ih => rw [gam, Finset.sum_range_succ, ← gam, D.add jetGap_lemma2 (isBoundedBorelProfile_windowIndicator _ _) u, c.inc_box, ih, JetTheory.boxSum]

end PeriodBoundJetGap.Gap.Bn
