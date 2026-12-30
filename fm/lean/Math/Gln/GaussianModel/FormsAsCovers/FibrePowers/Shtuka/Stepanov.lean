import Gln.GaussianModel.AllRanks.Growth.Tame

noncomputable section
namespace FormsAsCovers.Powers.Shtuka
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Growth Grand.Far Filter Topology Real Finset

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {H : FarHeight (matrices L) n} {α : Type} {ν ν' ε ε' δ δ' θ s Q : ℝ}

section Products
variable (e : α → SitedFieldEmbedding (legField L n).lin H.world) (V : α → H.world.Div) {A A' : H.world.Sub Unit} {C C' : (legField L n).lin.Sub Unit}

structure Relates (θ ν ε δ : ℝ) (A : H.world.Sub Unit) (C : (legField L n).lin.Sub Unit) : Prop where
  corank : 1 - rk C ≤ ν * (1 - rk A)
  share (x) : exc (red (V x) (e x C)) (red (V x) A) ≤ ε * (1 - rk A)
  thick : Growth.Thick H C (δ * (ν * (1 - rk A))) θ

variable {e V} [IsSmall H]

theorem Relates.perm (p : ∀ x, PosDiv (V x)) (h : Relates e V θ ν ε δ A C) (g) : Relates e V θ ν ε δ (perm g A) (perm g C) :=
  ⟨by simpa using h.corank, fun x => by simpa only [SitedFieldEmbedding.map_perm, excess_red_perm (p x), Emb.rk_eq] using h.share x,
    fun c m ξ t z => by simpa only [SitedFieldEmbedding.map_perm, ← distAt_eq (posDiv_window H m.1 ξ), distAt_perm, Emb.rk_eq] using h.thick c m ξ t z⟩

omit [IsSmall H] in
theorem Relates.sup {S} (h : Relates e V θ ν ε δ A C) (h' : Relates e V θ ν' ε' δ' A' C') (a : On S A) (c : On S C) (a' : On Sᶜ A') (c' : On Sᶜ C') :
    Relates e V θ (ν * ν') (ε + ε') (δ + δ') (A ⊔ A') (C ⊔ C') := by
  have pos {K : Lin} [Tensor K] [Complete K] (X : K.Sub Unit) : 0 ≤ 1 - rk X := Count.excess_top_eq_one_sub_rk X ▸ exc_nonneg ..
  have i {K : Lin} [Tensor K] {X Y : K.Sub Unit} (x : On S X) (y : On Sᶜ Y) : Indep X Y := ⟨S, x, y⟩
  have co {K : Lin} [Tensor K] {X Y : K.Sub Unit} (x : On S X) (y : On Sᶜ Y) : 1 - rk (X ⊔ Y) = (1 - rk X) * (1 - rk Y) := by rw [(i x y).rk_sup]; ring
  refine ⟨?_, fun x => ?_, fun θ m ξ t z => ?_⟩ <;> rw [co a a']
  · rw [co c c']; linarith [mul_le_mul h.corank h'.corank (pos _) ((pos _).trans h.corank)]
  · grw [Hom.map_sup, red_sup_of_indep _ (i ((e x).on c) ((e x).on c')), excess_sup_le₂, rankExcess_red_sup _ (i ((e x).on c) a') (i a a'), sup_comm A,
      rankExcess_red_sup _ (i a ((e x).on c')).symm (i a a').symm]
    linarith [mul_le_mul_of_nonneg_left (h.share x) (pos A'), mul_le_mul_of_nonneg_left (h'.share x) (pos A)]
  have d {X X' Q : H.world.Sub Unit} (V) (x : Indep X Q) (y : Indep X' Q) : dist (red V (X ⊔ Q)) (red V (X' ⊔ Q)) = (1 - rk Q) * dist (red V X) (red V X') := by
    simp only [dist_eq_excess_add_excess, rankExcess_red_sup_sup V x y, rankExcess_red_sup_sup V y x, mul_add]
  grw [Hom.map_sup, Hom.map_sup, Hom.map_sup, dist_triangle _ (red _ (H.diag (frobOn L n (ξ + t) C) ⊔ upper H t C')),
    d _ (i (SitedFieldEmbedding.on _ c) (SitedFieldEmbedding.on _ c')) (i (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ c)) (SitedFieldEmbedding.on _ c')), sup_comm (H.diag _), sup_comm (H.diag _),
    d _ (i (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ c)) (SitedFieldEmbedding.on _ c')).symm (i (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ c)) (SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ c'))).symm]
  simp only [Emb.rk_eq]
  linarith [mul_le_mul h'.corank (h.thick θ m ξ t z) dist_nonneg ((pos _).trans h'.corank), mul_le_mul h.corank (h'.thick θ m ξ t z) dist_nonneg ((pos _).trans h.corank)]

theorem exists_relates (p : ∀ x, PosDiv (V x)) {X : ℕ → H.world.Sub Unit} (h : ∀ i, ∃ C, Relates e V θ ν ε δ (X i) C) (j : ℕ) (eq : sys ⊤ A = ∏ i ∈ range j, sys ⊤ (X i)) :
    ∃ C, Relates e V θ (ν ^ j) (j * ε) (j * δ) A C := by
  suffices ∃ A C, sys ⊤ A = ∏ i ∈ range j, sys ⊤ (X i) ∧ Relates e V θ (ν ^ j) (j * ε) (j * δ) A C by
    obtain ⟨_, _, e, r⟩ := this
    obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 (e.trans eq.symm)
    exact ⟨_, r.perm p g⟩
  clear eq
  induction j with
  | zero => exact ⟨⊥, ⊥, rfl, by simp, by simp, by simp [Growth.Thick]⟩
  | succ j ih =>
    obtain ⟨⟨A, C, eq, r⟩, C', r'⟩ := And.intro ih (h j)
    obtain ⟨S, c, ⟨a, b⟩, a', b'⟩ := Site.exists_large (((eventually_on A).and (eventually_on C)).and ((eventually_on (X j)).and (eventually_on C')))
    obtain ⟨F⟩ := Factors.nonempty Bool c
    have off {K : Lin} [Tensor K] {X : K.Sub Unit} (x : On S X) := On.mono (On.image x (F.g true)) (F.disjoint Bool.false_ne_true).subset_compl_left
    refine ⟨_, _, ?_, by simpa only [Nat.cast_succ, add_one_mul, pow_succ] using
      (r.perm p (F.g false)).sup (r'.perm p (F.g true)) (On.image a _) (On.image b _) (off a') (off b')⟩
    rw [prod_range_succ, ← eq, ← sys_perm (F.g false) ⊤ A, ← sys_perm (F.g true) ⊤ (X j), sys_mul (by simp) (On.image a _) (by simp) (off a')]; simp

end Products

variable (H) [IsSmall H] {σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)} {A B : (Sht (matrices L) n).Sub Unit} {j : ℕ}

local notation "φ" => Sht.scaling (matrices L) n

structure HasHeightBoundAfter (σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)) (B : (Sht (matrices L) n).Sub Unit) (s : ℝ) : Prop where
  comm (ξ) (X : (Sht (matrices L) n).Sub Unit) : σ (Sht.flow _ n ξ X) = Sht.flow _ n ξ (σ X)
  bdl : Bdl (H.emb (σ B))
  le : ht (H.emb (σ B)) ≤ s * (1 - rk B)

omit [IsSmall H] [NeZero n] in
theorem sys_of_run (e : sys ⊤ A = (φ).run (sys ⊤ B) Q j) : sys ⊤ (H.emb (σ A)) = ∏ i ∈ range j, sys ⊤ (H.emb (σ (Sht.flow _ n (log (Q ^ i)) B))) := by
  simpa [Scaling.run] using congr(sysMap H.emb (sysMap σ $e))

omit [IsSmall H] [NeZero n] in
variable {H} in
theorem HasHeightBoundAfter.run (h : HasHeightBoundAfter H σ B (s * Q)) (z : 0 ≤ s) (o : 1 ≤ Q) (e : sys ⊤ A = (φ).run (sys ⊤ B) Q j) : HasHeightBoundAfter H σ A (j * s * Q ^ j) := by
  have ⟨a, b⟩ := Growth.exists_prod (s := fun i => s * Q ^ (i + 1)) (fun i => by
    rw [h.comm]
    refine (ht_flow_le H h.bdl _).imp_right (·.trans ?_)
    grw [h.le, exp_log (by positivity)]; simp only [Emb.rk_eq]; exact le_of_eq (by ring)) j _ (sys_of_run H (σ := σ) e)
  refine ⟨h.comm, a, b.trans ?_⟩
  simp only [Emb.rk_eq]
  exact mul_le_mul_of_nonneg_right ((sum_le_card_nsmul _ _ (s * Q ^ j) fun i m => by gcongr; exact mem_range.1 m).trans (by simp [mul_assoc])) (Count.excess_top_eq_one_sub_rk A ▸ exc_nonneg ..)

theorem one_leg (j0 : 0 < j) : ∀ᶠ M : ℝ in atTop, ∀ {α : Type} (e : α → SitedFieldEmbedding (legField L n).lin H.world) {ζ : α → ℕ → ℝ} {σ A B Q θ ε δ}, (∀ x C, Neutral (e x C : H.world.Sub Unit)) →
    (∀ x, Pairwise fun b c => 1 ≤ |ζ x b - ζ x c|) → 1 ≤ Q → 0 ≤ δ → HasHeightBoundAfter H σ B (M * Q) → sys ⊤ A = (φ).run (sys ⊤ B) Q j →
    (∀ b, ∀ t ≥ 0, ∃ C, Relates e (fun x => window H (M ^ 8)⁻¹ (ζ x b)) θ M ε δ (H.emb (σ (Sht.flow _ n t B))) C) →
    ∃ Z, 1 - rk Z ≤ Q ^ j * M ^ (19 + j) * (1 - rk A) ∧ (∀ x, exc (e x Z) (H.emb (σ A)) ≤ (j * ε + M⁻¹) * (1 - rk A)) ∧
      Growth.Thick H Z (j * δ * (Q ^ j * M ^ (19 + j)) * (1 - rk A)) θ := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (4 * H.excess 0 * j)] with M two big α e ζ σ A B Q θ ε δ neutral far Q1 δ0 tall eq h
  have v x := windows H (θ := (M ^ 8)⁻¹) (by positivity) (by grw [← two]; norm_num) (far x)
  choose C r using fun b => exists_relates (fun x => posDiv_window H (by positivity) _) (fun i => h b _ (log_nonneg (one_le_pow₀ (n := i) Q1))) j (sys_of_run H eq)
  replace tall := tall.run (by positivity) Q1 eq
  have E := H.one_le_excess 0
  have R : 0 ≤ 1 - rk A := Count.excess_top_eq_one_sub_rk A ▸ exc_nonneg ..
  obtain ⟨l, lo, hi⟩ : ∃ l : ℕ, 2 * H.excess 0 * j * (Q ^ j * M ^ 18) ≤ l ∧ l ≤ Q ^ j * M ^ 19 := ⟨_, Nat.le_ceil _,
    (Nat.ceil_le_two_mul (by grw [← E, ← Q1, ← two, ← Nat.one_le_cast.2 j0]; norm_num)).trans (by linear_combination Q ^ j * M ^ 18 * big)⟩
  refine ⟨(range l).inf C, ?_, fun x => ((v x).excess_le_of_zeros_gt_poles (neutral x _) tall.bdl (l := l) (a := M⁻¹ * (1 - rk A)) (ε := j * ε * (1 - rk A))
    (Nat.cast_pos.1 (lo.trans_lt' (by positivity))) ?_ fun c lt => ?_).trans (add_mul ..).ge, (Growth.Thick.finsetInf fun b => (r b).thick).mono ?_ le_rfl⟩
  · grw [corank_finsetInf, sum_le_card_nsmul _ _ _ fun b _ => (r b).corank]
    simp only [Emb.rk_eq, card_range, nsmul_eq_mul]; grw [hi]; exact le_of_eq (by ring)
  · grw [tall.le, ← lo]; exact le_of_eq (by field_simp)
  · exact (excess_mono₃ ((red _).mono ((e x).mono (inf_le (mem_range.2 lt)))) le_rfl).trans (by simpa only [Emb.rk_eq] using (r c).share x)
  · simp only [Emb.rk_eq, card_range]; grw [hi]; exact le_of_eq (by ring)

omit [NeZero n] in
theorem exists_run (B : (Sht (matrices L) n).Sub Unit) (Q j) : ∃ A, sys ⊤ A = (φ).run (sys ⊤ B) Q j := by
  obtain ⟨S, c, on⟩ := exists_on B
  obtain ⟨F⟩ := Factors.nonempty (Fin j) c
  exact ⟨F.join fun i => Sht.flow _ n (log (Q ^ i.1)) B, by simp [F.sys_join fun _ => SitedFieldEmbedding.on _ on, Scaling.run, prod_range]⟩

def IsBlock (B : (Sht (matrices L) n).Sub Unit) (M ε : ℝ) : Prop := ∃ᶠ ζ in atTop, ∀ t ≥ 0, ∃ Z, (∀ M' ≥ M, Growth.Thick H Z (M * (1 - rk B) / M') (M' ^ 8)⁻¹) ∧
  1 - rk Z ≤ M * (1 - rk B) ∧ exc (red (window H (M ^ 8)⁻¹ ζ) (H.diag ((legField L n).incl Z))) (red _ (H.emb (Sht.flow _ n t B))) ≤ ε * (1 - rk B)

theorem two_legs (swap : SwapsLegs σ) (j0 : 0 < j) : ∀ᶠ M : ℝ in atTop, ∀ {B Q ε}, B ≠ ⊤ → 1 ≤ Q → M⁻¹ ≤ ε → HasHeightBoundAfter H (.id _) B (M * Q) → HasHeightBoundAfter H σ B (M * Q) → IsBlock H B M ε →
    HasRelations (Sht.consts _ n) ((φ).run (sys ⊤ B) Q (j * j)) (2 * (Q ^ 2 * M) ^ (21 + j) ^ 2) (2 * (4 * j ^ 2 * ε)) := by
  filter_upwards [eventually_forall_ge_atTop.2 (one_leg H j0), eventually_ge_atTop (j : ℝ)] with M leg big B Q ε ne Q1 small tall tall' block
  have j1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 j0
  have M1 := j1.trans big
  have ε0 : 0 < ε := small.trans_lt' (by positivity)
  obtain ⟨ζ, far, rel⟩ := exists_separated block
  obtain ⟨A, eq⟩ := exists_run B Q j
  obtain ⟨A', eq'⟩ := exists_run A (Q ^ j) j
  have o := eq ▸ (φ).over_run (over_top.2 ne) Q j
  have R := corank_pos (over_top.1 o)
  have R' := corank_pos (over_top.1 (eq' ▸ (φ).over_run o (Q ^ j) j))
  obtain ⟨M', eM⟩ : ∃ M', Q ^ j * M ^ (19 + j) * (M * M) = M' := ⟨_, rfl⟩
  have sq : M * M ≤ M' := eM ▸ le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Q1) (one_le_pow₀ M1))
  have le : M ≤ M' := (le_mul_of_one_le_left (by positivity) M1).trans sq
  have M1' := M1.trans le
  obtain ⟨Z, co, sh, thick⟩ := leg M le_rfl (fun _ : Unit => H.diag.comp (legField L n).incl) (θ := (M' ^ 8)⁻¹) (ε := ε) (δ := M'⁻¹) (ζ := fun _ => ζ) (fun _ _ => by exact H.neutral_diag _) (fun _ => far) Q1
    (by positivity) tall eq fun b t z => by
      obtain ⟨Z, a, b, c⟩ := rel b t z
      exact ⟨Z, by simpa only [Emb.rk_eq], fun _ => by simpa only [Emb.rk_eq] using! c, by simpa only [Emb.rk_eq, inv_mul_eq_div] using a M' le⟩
  obtain ⟨Z', co', sh', -⟩ := leg M' le (fun ξ => H.diag.comp (frobOn L n ξ)) (σ := σ) (θ := 0) (ε := 3 * j * ε) (fun _ _ => H.neutral_diag _) separated_sub (one_le_pow₀ Q1) le_rfl
    (have t := tall'.run (by positivity) Q1 eq; ⟨t.comm, t.bdl, by grw [t.le, big, sq]⟩) eq' fun b t z => by
      obtain ⟨C, r, e⟩ := exists_frobOn Z (t - b)
      refine ⟨C, ?_, fun ξ => ?_, by simp [Growth.Thick]⟩ <;> simp only [Emb.rk_eq]
      · grw [r, co, ← eM, ← one_le_mul_of_one_le_of_one_le M1 M1, mul_one]
      refine le_trans (le_of_eq ?_) ((swap.excess_le_add_excess_diag thick (by positivity) z (ξ - b) A).trans ?_)
      · rw [show ξ - b + t = ξ + (t - b) by ring, ← e]; rfl
      have : j * M'⁻¹ * (Q ^ j * M ^ (19 + j)) ≤ ε := by grw [big, ← small, ← eM]; exact le_of_eq (by field_simp)
      grw [this, show exc (H.diag ((legField L n).incl Z)) (H.emb A) ≤ _ from sh (), small]
      linear_combination 2 * ε * (1 - rk A) * j1
  rw [← Scaling.run_run _ (by positivity), ← eq, ← eq']
  refine (swap.hasRelations (by positivity) (by positivity) R' co' sh').mono ?_ ?_ <;> gcongr 2 * ?_
  · calc _ = Q ^ (j * (19 + 2 * j)) * M ^ ((21 + j) * (19 + j)) := by rw [← eM]; ring
      _ ≤ _ := by rw [mul_pow, ← pow_mul]; gcongr Q ^ ?_ * M ^ ?_ <;> ring_nf <;> omega
  · grw [← le, small]; linear_combination ε * one_le_pow₀ (n := 2) j1

variable {Y : FarRule L n Unit} (gives : Y.Gives A) (ne : A ≠ ⊤)
include gives ne

theorem isBlock_of_counts : ∀ᶠ m : ℝ in atTop, ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) {ξ : I → ℝ} {ν η R : ℝ}, Fintype.card I ≤ m → 0 ≤ ξ → 1 ≤ ν → m⁻¹ ≤ η → η ≤ 1 →
    (1 - rk A) ^ Fintype.card I = R → F.Counts (matrices L) ξ (ν * R) (η * R) → IsBlock H (F.join fun i => Sht.flow _ n (ξ i) A) (m ^ 5 * ν) (4 * η) := by
  obtain ⟨_, K, -, K1, box⟩ := exists_boxed Y.labels
  obtain ⟨K', K0, thick⟩ := Y.exists_thick H
  have ρ0 := corank_pos ne
  filter_upwards [eventually_forall_ge_atTop.2 ((gives.eventually_counter ne).and Y.eventually_approx), eventually_unit_le ρ0, eventually_ge_atTop 7, eventually_ge_atTop K',
    eventually_ge_atTop (4 * K * fdeg n), eventually_ge_atTop (2 * (n + 3) * (7 + 9 * n + 35) : ℝ), eventually_ge_atTop ((2 * (7 + 9 * n) + 41) / (1 - rk A))]
    with m large unit seven b1 b2 b3 b4 I _ _ F ξ ν η R card ξ0 ν1 lo η1 eR h
  have R0 : 0 < R := eR ▸ by positivity
  have m1 : 1 ≤ m := by linarith
  have η0 : 0 < η := lo.trans_lt' (by positivity)
  replace unit := unit I card
  have rank : 1 - rk (F.join fun i => Sht.flow _ n (ξ i) A) = R := by
    simpa [Count.excess_top_eq_one_sub_rk, eR, ← F.sys_join fun _ => SitedFieldEmbedding.on _ gives.on] using (φ).rank_prod_flow univ (exp <| ξ ·) (sys ⊤ A)
  rw [eR] at unit
  rw [IsBlock, rank]
  generalize eM : m ^ 5 * ν = M
  have big : m * m ≤ M := by grw [← eM, ← ν1, mul_one, ← sq]; exact pow_le_pow_right₀ m1 (by norm_num)
  have le : m ≤ M := (le_mul_of_one_le_left (by positivity) m1).trans big
  have M1 := m1.trans le
  obtain ⟨𝒞, far, eδ, ew, es⟩ := (large M le).1 m m1 (7 + 9 * n) (by grw [(div_le_iff₀' ρ0).1 b4, mul_assoc, big])
  obtain ⟨Λ, few, often⟩ := h.exists_relations H (θ := (M ^ 8)⁻¹) gives far ξ0 (by positivity) es.ge (by
      rw [Counter.step, eδ, es, ← eM]
      calc _ ≤ (ν * R + ν * R) * ((n + 3) * ((7 + 9 * n + 35) * (m ^ 5 * ν)⁻¹ * (m ^ 2 * R))) := by
            have := unit_pos I 𝒞.ρ_pos
            gcongr; linarith
        _ ≤ (m⁻¹ * R) ^ 2 := by field_simp; linarith only [b3]
        _ ≤ _ := by gcongr) (one_pos.trans_le K1) (fun x m => (box x m).width) (by positivity)
    (inv_anti₀ two_pos (by linarith [le_self_pow₀ M1 (by norm_num : 8 ≠ 0)])) (by rw [Counter.depth, eδ, ew]; field_simp; linarith)
  refine often.mono fun ζ ⟨X, g, α, old, co, sh⟩ t t0 => ?_
  have e : (legField L n).incl (univ.inf fun b => F.join fun i => Y.special (g b) (α b) (t + ξ i)) = frobOn L n t (univ.inf fun b => F.join fun i => Y.special (g b) (α b) (ξ i)) := by
    simp only [← frobOn_zero, Hom.map_finsetInf, Factors.frobOn_special, zero_add]
  refine ⟨_, fun M' l => ?_, by rw [← (legField L n).incl.rk_eq, e, Emb.rk_eq, ← eM, mul_assoc]; exact co.trans (by gcongr; linarith [le_self_pow₀ m1 (by norm_num : 5 ≠ 0)]),
    by rw [e, mul_assoc, F.map_join, F.map_join]; simpa only [Sht.flow_flow] using sh t t0⟩
  obtain ⟨E⟩ := (large M' (le.trans l)).2
  have := M1.trans l
  refine (Growth.Thick.finsetInf (ε := 7 * M'⁻¹ * Growth.unit I ((1 - rk A) * (1 + m⁻¹))) fun b θ mem x s s0 => ?_).mono ?_ le_rfl
  · have on (i) : On Y.sites (Y.special (g b) (α b) (t + ξ i)) := (legField L n).incl.on_iff.1 (Y.incl_special .. ▸ Y.on_val _ _)
    simp only [F.map_join]
    refine F.distAt_le (posDiv_window H mem.1 x) (fun i => SitedFieldEmbedding.on _ (on i)) (fun i => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ (on i))) (fun i => ?_) 𝒞.ρ_pos fun i => ?_
    · rw [Emb.rk_eq, ← (legField L n).incl.rk_eq, Y.incl_special]
      exact le_trans (by rw [eδ]; gcongr; norm_num) (((old b).2 _).corank' (by linarith [n.cast_nonneg (α := ℝ)]))
    · exact (distAt_eq (posDiv_window H mem.1 x) ..).trans_le (thick E (by positivity) (old b).1 (add_nonneg t0 (ξ0 i))
        (by field_simp; linarith) (Y.incl_special ..) θ mem x s s0)
  · grw [unit, card_fin, (le_div_iff₀ (by positivity)).2 few, ← lo, ← eM]; field_simp; nlinarith only [seven]

omit [IsSmall H] in
theorem ent_le_of_counts (fin : Sht.FiniteOnLegs A) (j0 : 0 < j) : ∀ᶠ m : ℝ in atTop, ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) {ξ : I → ℝ} {u ν η : ℝ},
    Fintype.card I ≤ m → (∀ i, ξ i ∈ Set.Icc 0 u) → 1 ≤ ν → m⁻¹ ≤ η → η ≤ 1 → F.Counts (matrices L) ξ (ν * (1 - rk A) ^ Fintype.card I) (η * (1 - rk A) ^ Fintype.card I) →
    ent (Sht.consts _ n) ((φ).run (∏ i, sys ⊤ (Sht.flow _ n (ξ i) A)) u.exp (j * j)) ≤
      2 + (21 + j) ^ 2 * (2 * u + 5 * log m + log ν) + 32 * j ^ 4 * -log (1 - rk A) * (η * Fintype.card I) := by
  obtain ⟨⟨H, _⟩, ⟨μ⟩⟩ := And.intro (exists_isSmall L n) (inferInstance : Nonempty (Mirror (matrices L) n))
  have ρ0 := corank_pos ne
  filter_upwards [isBlock_of_counts H gives ne, eventually_forall_ge_atTop.2 (two_legs H μ.swapsLegs j0), eventually_ge_atTop 1,
    eventually_ge_atTop (ht (H.emb A) / (1 - rk A)), eventually_ge_atTop (ht (H.emb (μ A)) / (1 - rk A))] with m block legs m1 b₁ b₂ I _ _ F ξ u ν η card mem ν1 lo η1 h
  have eq := F.sys_join fun i => (Sht.flow _ n (ξ i)).on gives.on
  have rank : 1 - rk (F.join fun i => Sht.flow _ n (ξ i) A) = (1 - rk A) ^ Fintype.card I := by
    simpa [Count.excess_top_eq_one_sub_rk, ← eq] using (φ).rank_prod_flow univ (exp <| ξ ·) (sys ⊤ A)
  have proper : (F.join fun i => Sht.flow _ n (ξ i) A) ≠ ⊤ := fun e => (pow_pos ρ0 _).ne (Eq.trans (by simp [e]) rank)
  have sq : m * m ≤ m ^ 5 * ν := by grw [← ν1, mul_one, ← sq]; exact pow_le_pow_right₀ m1 (by norm_num)
  have le : m ≤ m ^ 5 * ν := (le_mul_of_one_le_left (by positivity) m1).trans sq
  have Q1 := one_le_exp ((mem (Classical.arbitrary I)).1.trans (mem _).2)
  have tall {σ : SitedFieldEmbedding _ _} (comm : ∀ ξ (X : Lin.Sub _ Unit), σ (Sht.flow _ n ξ X) = Sht.flow _ n ξ (σ X)) (b : Bdl (H.emb (σ A))) (l : ht (H.emb (σ A)) / (1 - rk A) ≤ m) :
      HasHeightBoundAfter H σ (F.join fun i => Sht.flow _ n (ξ i) A) (m ^ 5 * ν * u.exp) := by
    have ⟨x, y⟩ := F.ht_le (Y := fun i => H.emb (Sht.flow _ n (ξ i) (σ A))) (H := u.exp * (m * (1 - rk A))) (fun _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ (σ.on gives.on))) (by simp) ρ0
      (fun _ => (ht_flow_le H b _).1) fun i => (ht_flow_le H b _).2.trans (by grw [(div_le_iff₀ ρ0).1 l, (mem i).2])
    refine ⟨comm, ?_, ?_⟩ <;> simp only [F.map_join, comm]
    exacts [x, by grw [y, rank, ← sq, Growth.unit, card]; exact le_of_eq (by field_simp)]
  grw [← eq, (legs _ le proper Q1 (by grw [← le, ← lo]; linarith [inv_pos.2 (one_pos.trans_le m1)]) (tall (fun _ _ => rfl) (fin H μ).1 b₁) (tall μ.swapsLegs.flow (fin H μ).2 b₂)
    (block F card (mem · |>.1) ν1 lo η1 rfl h)).ent_le ((φ).over_run (over_top.2 proper) _ _) (by grw [← Q1, ← le, ← m1]; simp)]
  simp only [Scaling.size_run, Scaling.rank_run, Sys.size_sys, Sys.rank_sys, Count.excess_top_eq_one_sub_rk, rank, show rk (⊤ : (Sht (matrices L) n).Sub Unit) = 1 by simp, one_pow, one_div]
  simp (disch := positivity) only [log_mul, log_pow, log_inv, log_exp]
  push_cast; linarith [log_le_sub_one_of_pos two_pos]

end FormsAsCovers.Powers.Shtuka
