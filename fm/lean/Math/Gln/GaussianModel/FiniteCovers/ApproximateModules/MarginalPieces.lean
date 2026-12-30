import Gln.GaussianModel.FiniteCovers.ApproximateModules.EigenvalueBound
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.PositiveFlagPairings

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Equiv Filter Topology MeasureTheory
open GaussianFoundations.Nullstellensatz.DeFinettiTheory (Pos cross)

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y y' w σ : GaussianFoundations.Flag α} {E' E Y Y' : α} {b s t : ℝ}

theorem meanOn_smul (b0 : 0 ≤ b) (Z) : (b • y).meanOn Z = b * y.meanOn Z := by simpa using pair_smul_left y (ind Z) b0

theorem meanOn_mono (top : y 0 = ⊤) : Monotone y.meanOn := fun _ _ l => by simpa using Shadow.le_meanOn_sub l (le_top.trans top.ge)

theorem induce_val (l : E' ≤ E) (Z) : (induce E' E Z).1 = on E' E Z := by simp [on, l]

theorem meanOn_induce (l : E' ≤ E) (y : GaussianFoundations.Flag α) (Z) : (y.map (induce E' E)).meanOn (induce E' E Z) = y.meanOn (on E' E Z) - y.meanOn E' :=
  (integrates_meanOn _ _).unique ((y.integrates_meanOn _).sub (y.integrates_meanOn _)) fun t => by
    simp only [Flag.map_apply, Between.rk_def, Between.val_inf, induce_val l, on_inf (on_mem l Z), rk_on (on_mem l Z).1, inf_eq_left.2 l]
    split <;> ring

theorem integrates_induce (l : E' ≤ E) (y z : GaussianFoundations.Flag α) :
    Integrates (fun t => y.meanOn (on E' E (z t)) - y.meanOn E' - if t ≤ 0 then y.meanOn E - y.meanOn E' else 0)
      (pair (y.map (induce E' E)) (z.map (induce E' E))) :=
  (integrates_pair _ _).congr (fun t => by rw [Flag.map_apply, meanOn_induce l, mean_induce l]) rfl

theorem meanOn_between (l : s ≤ t) (Z) : σ.meanOn (Z ⊓ σ s) - σ.meanOn (Z ⊓ σ t) ∈
    Icc (s * (rk (Z ⊓ σ s) - rk (Z ⊓ σ t))) (t * (rk (Z ⊓ σ s) - rk (Z ⊓ σ t))) :=
  ⟨Shadow.le_meanOn_sub (by gcongr) inf_le_right, Shadow.meanOn_sub_le_mul (by gcongr) fun _ k =>
    le_inf (inf_le_of_right_le inf_le_left) (inf_le_of_left_le (σ.antitone k.le))⟩

theorem cross_const (s : ℝ) : cross y (const s) = Real.log s * y.mean := by
  rw [cross, integral_joint_const y s fun p => p.1 * Real.log p.2]; simp [integral_mul_const, mean, mul_comm]

theorem pos_const (s0 : 0 < s) : Pos (const s : GaussianFoundations.Flag α) := ⟨s, s0, s, lawSupportedIn_Icc_iff.2 (by simp only [const_apply]; grind)⟩

theorem cross_mono (h : Pos w) (a : Pos y) (b : Pos y') (l : y ≤ y') : cross w y ≤ cross w y' := by
  rw [a.cross_eq, b.cross_eq]; exact h.pair_mono fun t => by simpa only [a.logFlag_apply, b.logFlag_apply] using l _

theorem entropy_le [CompleteSpace α] (hw : Pos w) (hy : Pos y) (hy' : Pos y') (hσ : Pos σ) {u : ℕ → ℝ} (anti : Antitone u) (u0 : ∀ i, 0 < u i) {n}
    (bot : σ (u 0) = ⊥) (top : σ (u n) = ⊤) (mean : w.mean = σ.mean) (le : ∀ t, w.meanOn (σ t) ≤ σ.meanOn (σ t)) :
    w.mean + (entropy w + cross w y + cross w y' + entropy σ) ≤
      ∑ i ∈ .range n, pair (y.map (induce (σ (u i)) (σ (u (i + 1))))) (y'.map (induce _ _)) / u (i + 1) := by
  have mono : Monotone fun i => σ (u i) := σ.antitone.comp anti
  have G := grades_chain mono bot top
  have ent {z} (h : Pos z) : ∑ i ∈ .range n, entropy (z.map (induce (σ (u i)) (σ (u (i + 1))))) = entropy z := by
    obtain ⟨_, _, _, s⟩ := h; simpa [entropy] using G.integral z (s.integrable Real.continuous_negMulLog)
  have cr {z} (h : Pos z) : cross w z ≤ ∑ i ∈ .range n, cross (w.map (induce (σ (u i)) (σ (u (i + 1))))) (z.map (induce _ _)) := by
    simpa only [h.cross_eq, (h.map _).cross_eq, h.logFlag_map, one_mul] using G.pair_le w (DeFinettiTheory.lg z)
  let φ (i) := Real.log (u i) * (w.meanOn (σ (u i)) - σ.meanOn (σ (u i)))
  have tel : ∑ i ∈ .range n, (φ (i + 1) - φ i) = 0 := by rw [Finset.sum_range_sub]; simp [φ, bot, top, mean]
  grw [cr hy, cr hy', ← ent hw, ← ent hσ, ← G.mean w, ← sub_zero (_ + _), ← tel]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have l := mono i.le_succ
  set f := induce (σ (u i)) (σ (u (i + 1)))
  have p := (hy.map f).times (hy'.map f); have c := pos_const (α := Between (σ (u i)) (σ (u (i + 1)))) (inv_pos.2 (u0 (i + 1)))
  have a := ((p.times c).gibbs (hw.map f)).1; have b := p.cross_add_le c (w.map f); have d := (hy.map f).cross_add_le (hy'.map f) (w.map f)
  have e := cross_mono (hσ.map f) (pos_const (u0 (i + 1))) (hσ.map f) fun t => by
    simp only [const_apply]; split
    exacts [le_sup_of_le_left (α := α) (le_inf (σ.antitone ‹_›) le_rfl), bot_le]
  rw [mean_times p.isWeight c.isWeight, pair_const_right, mean_times (hy.map f).isWeight (hy'.map f).isWeight] at a
  rw [cross_const, Real.log_inv] at b; rw [cross_const, DeFinettiTheory.cross_self] at e
  have := mul_nonneg (sub_nonneg.2 (Real.log_le_log (u0 _) (anti i.le_succ))) (sub_nonneg.2 (le (u i)))
  simp only [φ, show ∀ z : GaussianFoundations.Flag α, (z.map f).mean = _ from mean_induce l] at a b e ⊢
  linear_combination a + b + d + e + this
end

variable {K F : Lin} [Tensor K] [Tensor F] [Complete K] [Complete F] {κ : Type} [Fintype κ] {Q R T U : Set Site} {j : SitedFieldEmbedding K F} {M : κ → F.Sub Unit}
  {t ε c γ B : ℝ} {g : Perm Site}

theorem rk_stack {u : Label F ℝ} (w : u.IsUniform) {y : RankOneConstantFlag F} {E' E Y Z} {b : ℝ} (b0 : 0 < b) (h : u.HasIntegral (fun v => on E' E (y (v * b))) Y)
    (top : y 0 = ⊤) (bot : ∀ s > b, y s ≤ E') (o : u.Off Z) (m : Z ∈ Icc E' E) : rk (Y ⊓ Z) = rk E' + (y.meanOn Z - y.meanOn E') / b := by
  have := (((b⁻¹ • y).integrates_meanOn Z).sub ((b⁻¹ • y).integrates_meanOn E')).eq
  simp only [Flag.smul_apply _ (inv_pos.2 b0), div_inv_eq_mul, meanOn_smul (inv_pos.2 b0).le] at this
  rw [← w.integral_eq_of_vanishes (f := fun v => rk (on E' E (y (v * b)) ⊓ Z) - rk E') (fun v l => by simp [on_inf m, rk_on m.1, l.not_ge])
    (fun v l => by simp [l, top_unique (top.ge.trans (y.antitone (mul_nonpos_of_nonpos_of_nonneg l b0.le)))])
    (fun v l => by have k := bot (v * b) (by nlinarith); simp [on_inf m, rk_on m.1, k, k.trans m.1]),
    integral_sub (integrable_rk (h.inf (Label.hasIntegral_const o)).measurable) (integrable_const _), ← h.rk_inf o] at this
  simp only [integral_const, probReal_univ, one_smul] at this; linear_combination this

theorem IsBlindHiddenFromClosedField.penalty (bl : IsBlindHiddenFromClosedField j T M t ε) (lt : ε < c) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ ≤ 1) (c0 : 0 ≤ c + t * ρ) (g0 : 0 < γ) (r : R.Countable)
    (d : Disjoint R T) (f : ∀ s ∈ R, g s = s) (dg : Disjoint T (g '' T)) : ∃ w ≥ 0, ∀ {E' E Y X' X}, On R E' ∧ On R E ∧ On R X' ∧ On R X →
      On (R ∪ T) Y → Y ∈ Icc E' E → j E' ≤ X' ∧ X' ≤ X ∧ X ≤ j E → let D (Z) := ρ * (rk Z - rk E') - (rk (j Y ⊓ Z) - rk E')
      (∀ Z, On Tᶜ Z → Z ∈ Icc (j E') (j E) → 0 ≤ D Z) → ∑ k, (rk (j Y ⊓ ((M k ⊔ X') ⊓ X)) - rk E' - ρ * (rk X' - rk E')) ≤
        (c + t * ρ) * (rk X - rk X') + γ * (rk E - rk E') + w * (ρ * (rk E - rk E') - (rk (Y ⊓ perm g Y) - rk E') / ρ + D X' + D X) := by
  obtain ⟨δ, d0, h⟩ := bl.not_nearly (J := Unit) lt g0
  refine ⟨Fintype.card κ / δ, by positivity, fun {E' E Y X' X} ends o m le => ?_⟩
  intro D thin
  have z := sub_nonneg.2 (rk_mono (m.1.trans m.2))
  have x' := thin X' (On.compl ends.2.2.1 d.symm) ⟨le.1, le.2.1.trans le.2.2⟩
  have x := thin X (On.compl ends.2.2.2 d.symm) ⟨le.1.trans le.2.1, le.2.2⟩
  have e := thin (j E) (j.on (On.compl ends.2.1 d.symm)) ⟨j.mono (m.1.trans m.2), le_rfl⟩
  have y := thin (j (perm g Y)) (j.on (On.compl (On.copy o f) (d.symm.union_right dg)))
    (by rw [← On.fixed ends.1 f, ← On.fixed ends.2.1 f]; simpa only [mem_Icc, Emb.le_iff] using m)
  obtain ⟨v, ev⟩ : ∃ v, rk (Y ⊓ perm g Y) - rk E' = ρ * v := ⟨_, (mul_div_cancel₀ _ r0.ne').symm⟩
  simp only [D, ← Hom.map_inf, Emb.rk_eq, inf_eq_left.2 m.2, ev, sub_nonneg, mul_le_mul_iff_right₀ r0] at e y
  rw [ev, mul_div_cancel_left₀ _ r0.ne']
  rcases le_or_gt (δ * (rk E - rk E')) (ρ * (rk E - rk E') - v + D X' + D X) with l | l
  · grw [← l]; refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg c0 (sub_nonneg.2 (rk_mono le.2.1))) (by positivity)) ?_
    refine (Finset.sum_le_card_nsmul _ _ (rk E - rk E') fun k _ => ?_).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ]; field_simp)
    refine (sub_le_self _ (mul_nonneg r0.le (by simpa using rk_mono le.1))).trans (sub_le_sub_right ?_ _)
    exact j.rk_eq E ▸ rk_mono (inf_le_of_right_le (inf_le_of_right_le le.2.2))
  refine le_add_of_le_of_nonneg (le_of_not_ge fun k => h (fun _ => ρ) R E' E (fun _ => Y) X' X ⟨r, d, (m.1.trans m.2).lt_of_ne (by rintro rfl; linarith),
    ends, le, fun _ => o, fun _ => m, fun _ => by linarith, fun _ Z o m => ?_, fun _ _ g' f' dg' => ?_, ?_, by simpa only [Fintype.sum_unique] using k⟩)
    (mul_nonneg (by positivity) (by linarith))
  · have := thin (j Z) (j.on o) (by simpa using m)
    simp only [D, ← Hom.map_inf, Emb.rk_eq] at this; linarith
  · rw [rk_inf_copy r bl.spin d o o f' dg' f dg, ev]; nlinarith [mul_nonneg d0.le z]
  · simp only [Fintype.sum_unique, D] at *; rintro _ (rfl | rfl) <;> linarith

variable (bl : IsBlindHiddenFromClosedField j (Q ∪ U) M t ε) (oM : ∀ k, On Q (M k)) {u : Label K ℝ} (un : u.IsUniform) (ou : u.In (On U)) (lt : ε < c) (b1 : 1 ≤ B) (c0 : 0 ≤ B * c + t)
  (g0 : 0 < γ) (r : R.Countable) (d : Disjoint R (Q ∪ U)) (QU : Disjoint Q U) (f : ∀ s ∈ R, g s = s) (dg : Disjoint (Q ∪ U) (g '' (Q ∪ U)))
include bl oM un ou lt b1 c0 g0 r d QU f dg

theorem IsBlindHiddenFromClosedField.piece : ∃ C ≥ 0, ∀ {σ y : RankOneConstantFlag K}, Pos y → (∀ s, On (R ∪ Q) (y s)) → shadow R y = σ → y ≤ B • σ → ∀ {s s' X' X}, 0 < s → s' ≤ s →
    On R X' → On R X → j (σ s) ≤ X' ∧ X' ≤ X ∧ X ≤ j (σ s') →
      let b := (img j.toEmb y).meanOn; let N (Z : F.Sub Unit) := s * (rk Z - rk (σ s)); let L (Z) := b Z - b (j (σ s))
      ∑ k, (L ((M k ⊔ X') ⊓ X) - N X') ≤ (B * c + t) * (N X - N X') + γ * N (j (σ s')) + C * (N (j (σ s')) -
        pair (y.map (induce (σ s) (σ s'))) ((img (perm g) y).map (induce _ _)) / s + (N X' - L X') + (N X - L X)) := by
  have b0 : 0 < B := by linarith
  obtain ⟨C, C0, pen⟩ := bl.penalty lt (inv_pos.2 b0) (inv_le_one_of_one_le₀ b1) (by convert div_nonneg c0 b0.le using 1; field_simp) (div_pos g0 b0) r d f dg
  refine ⟨C, C0, fun {σ y} hy oy sh dom s s' X' X s0 l x' x le => ?_⟩
  intro b
  let a := (img j.toEmb σ).meanOn
  obtain ⟨lo, lo0, hi, sy⟩ := id hy
  have oσ := sh ▸ shadow_on sy R; have is := sh ▸ isShadow_shadow sy R
  have ba {Z} (o : On (Q ∪ U)ᶜ Z) : b Z ≤ a Z := by
    simpa only [shadow_img sy, sh] using meanOn_le_shadow (T := R) (sy.map (.ofEmb j.toEmb)) (fun s => j.on (oy s)) o (by grind)
  have mj (z : RankOneConstantFlag K) (Z) : (img j.toEmb z).meanOn (j Z) = z.meanOn Z := (Map.isEmb_ofEmb j.toEmb).meanOn z Z
  have l' := σ.antitone l
  have oA (v) : On (R ∪ Q) (on (σ s) (σ s') (y v)) := Class.sup _ (Class.inf _ (oy _) (On.inl (oσ _))) (On.inl (oσ _))
  obtain ⟨Y, h⟩ : ∃ Y, u.HasIntegral (fun v => on (σ s) (σ s') (y (v * (B * s)))) Y :=
    ⟨_, Label.hasIntegral_of_antitone (fun _ _ _ => on_mono (by gcongr)) fun v => ou.off (by sites [oA (v * (B * s))])⟩
  have oY : On (R ∪ (Q ∪ U)) Y := h.mem_of_ae (On.closed _) (ou.subset (by grind)) (.of_forall fun v => On.mono (oA _) (by grind))
  have off (v) : u.HasIntegral (fun _ => σ v) (σ v) := Label.hasIntegral_on ou (by sites [oσ v])
  have m : Y ∈ Icc (σ s) (σ s') := ⟨((off s).le_iff h).2 (.of_forall fun _ => (on_mem l' _).1), (h.le_iff (off s')).2 (.of_forall fun _ => (on_mem l' _).2)⟩
  have top := hy.isWeight.eq_top le_rfl
  have bot (v) (k : v > B * s) : y v ≤ σ s := (dom v).trans ((Flag.smul_apply _ b0 _).trans_le (σ.antitone ((le_div_iff₀' b0).2 k.le)))
  have rF {Z} (o : On (Q ∪ U)ᶜ Z ∨ On (R ∪ Q) Z) (m : Z ∈ Icc (j (σ s)) (j (σ s'))) : rk (j Y ⊓ Z) = rk (σ s) + (b Z - b (j (σ s))) / (B * s) := by
    simpa using rk_stack (un.image j.toEmb) (y := img j.toEmb y) (mul_pos b0 s0) ((h.image j).congr (by simp [on])) (by simp [top]) (by simpa using bot)
      ((ou.emb j).off (by rcases o with o | o <;> sites)) m
  have Rg : Disjoint R (g '' (Q ∪ U)) := by rw [← Site.image_of_fix f]; exact (disjoint_image_iff g.injective).2 d
  have rG : rk (Y ⊓ perm g Y) = rk (σ s) + pair (y.map (induce (σ s) (σ s'))) ((img (perm g) y).map (induce _ _)) / (B * s) / (B * s) := by
    rw [image_union] at Rg dg
    rw [inf_comm, rk_stack (un.image (perm g)) (y := img (perm g) y) (mul_pos b0 s0) ((h.copy g).congr (by simp [on, On.fixed (oσ _) f])) (by simp [top])
      (by rw [← On.fixed (oσ s) f]; simpa using bot) ((ou.copy g).off (On.compl oY (by simp_all [disjoint_comm]))) m, div_eq_inv_mul (pair _ _)]
    congr 2
    refine ((integrates_meanOn _ _).sub (integrates_meanOn _ _)).unique ((integrates_induce l' _ _).mul _) fun v => ?_
    have p := rk_stack un (mul_pos b0 s0) h top bot (ou.off (On.compl (oσ s') (d.symm.mono_left subset_union_right))) ⟨l', le_rfl⟩
    have q := rk_stack un (mul_pos b0 s0) h top bot (Z := on (σ s) (σ s') (img (perm g) y v)) (ou.off (On.compl (T := R ∪ g '' Q)
      (Class.sup _ (Class.inf _ (On.copy (oy v) f) (On.inl (oσ _))) (On.inl (oσ _)))
      (.union_right (d.symm.mono_left subset_union_right) (dg.mono subset_union_right subset_union_left)))) (on_mem l' _)
    rw [inf_eq_left.2 m.2] at p; rw [inf_comm, on_inf m, rk_on m.1] at q
    split; exacts [by linear_combination q - p, by linear_combination q]
  have := mul_le_mul_of_nonneg_left (pen ⟨oσ s, oσ s', x', x⟩ oY m le fun Z o m => by
    have := Shadow.meanOn_sub_le_mul (y := img j.toEmb σ) (s := s) m.1 fun _ k => inf_le_of_left_le (j.mono (σ.antitone k.le))
    rw [mj, ← is.eq, ← mj, j.rk_eq] at this
    beta_reduce; grw [rF (.inl o) m, ba o, show a Z - b _ ≤ _ from this]; apply le_of_eq; field_simp; ring) (mul_pos b0 s0).le
  rw [Finset.mul_sum, rG] at this
  simp only [rF (.inr (On.inl x')) ⟨le.1, le.2.1.trans le.2.2⟩, rF (.inr (On.inl x)) ⟨le.1.trans le.2.1, le.2.2⟩] at this
  intro N L; convert this using 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [rF (.inr (Class.inf _ (Class.sup _ (On.inr (oM k)) (On.inl x')) (On.inl x)))
      ⟨le_inf (le_sup_of_le_right le.1) (le.1.trans le.2.1), inf_le_of_right_le le.2.2⟩]
    simp only [N, L]; field_simp; ring
  · simp only [N, L, j.rk_eq]; field_simp; ring

theorem IsBlindHiddenFromClosedField.condition : ∃ C, ∀ {σ y w : RankOneConstantFlag K} {X' X}, Pos y → Pos w → y.mean = 1 → w.mean = 1 → (∀ s, On (R ∪ Q) (y s)) → shadow R y = σ → y ≤ B • σ →
    (∀ s, w.meanOn (σ s) ≤ σ.meanOn (σ s)) → On R X' → On R X → X' ≤ X → let a := (img j.toEmb σ).meanOn; let b := (img j.toEmb y).meanOn
      ∑ k, (b ((M k ⊔ X') ⊓ X) - a X') ≤ (B * c + t) * (a X - a X') + γ +
        C * (a X' - b X' + (a X - b X) - (entropy w + cross w y + cross w (img (perm g) y) + entropy σ)) := by
  obtain ⟨C, C0, piece⟩ := bl.piece oM un ou lt b1 c0 g0 r d QU f dg
  refine ⟨C, fun {σ y w X' X} hy hw my mw oy sh dom low x' x le => ?_⟩
  intro a b
  obtain ⟨lo, lo0, hi, sy⟩ := id hy
  have sσ := sh ▸ lawSupportedIn_shadow sy R; have oσ := sh ▸ shadow_on sy R; have is := sh ▸ isShadow_shadow sy R
  let Ψ (q : ℝ) (E : F.Sub Unit) := (B * c + t) * (q * a (X ⊓ E) - a (X' ⊓ E)) + γ * q * a E +
    C * (q * a E + (q * a (X' ⊓ E) - b (X' ⊓ E)) + (q * a (X ⊓ E) - b (X ⊓ E))) - ∑ k, (b ((M k ⊔ X') ⊓ X ⊓ E) - q * a (X' ⊓ E))
  suffices ∀ q > 1, C / q * (1 + (entropy w + cross w y + cross w (img (perm g) y) + entropy σ)) ≤ Ψ q ⊤ by
    have k : C / 1 * _ ≤ Ψ 1 ⊤ := le_of_tendsto_of_tendsto (b := 𝓝[>] (1 : ℝ))
      (((tendsto_const_nhds.div tendsto_id one_ne_zero).mul_const _).mono_left nhdsWithin_le_nhds)
      (Continuous.continuousWithinAt (f := (Ψ · ⊤)) (by fun_prop)) (eventually_nhdsWithin_of_forall this)
    have one : a ⊤ = 1 := by simp only [a, meanOn_top, (Map.isEmb_ofEmb j.toEmb).mean, is.mean_eq, my]
    simp only [Ψ, inf_top_eq, one_mul, one] at k; linear_combination k
  intro q q1
  have q0 : 0 < q := by linarith
  let s (i : ℕ) := (|hi| + 1) / q ^ i
  have s0 (i) : 0 < s i := by positivity
  have anti : Antitone s := fun _ _ l => by simp only [s]; gcongr; exact q1.le
  obtain ⟨n, l⟩ := ((tendsto_pow_atTop_atTop_of_one_lt q1).const_div_atTop (|hi| + 1)).eventually_le_const lo0 |>.exists
  have top : σ (s n) = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 sσ).1.ge.trans (σ.antitone l))
  have bot : σ (s 0) = ⊥ := (lawSupportedIn_Icc_iff.1 sσ).2 _ (by simp only [s, pow_zero, div_one]; linarith [le_abs_self hi])
  have tel : ∑ i ∈ .range n, (Ψ q (j (σ (s (i + 1)))) - Ψ q (j (σ (s i)))) = Ψ q ⊤ := by
    rw [Finset.sum_range_sub fun i => Ψ q (j (σ (s i))), top, bot]; simp [Ψ, a, b]
  grw [← mw, entropy_le hw hy (hy.map _) ⟨lo, lo0, hi, sσ⟩ anti s0 bot top (by rw [is.mean_eq, my, mw]) low, Finset.mul_sum, ← tel]
  refine Finset.sum_le_sum fun i _ => ?_
  have l := anti i.le_succ; have jl := j.mono (σ.antitone l)
  have e : s i = q * s (i + 1) := by simp only [s]; field_simp; ring
  have oo {X} (x : On R X) : On R (on (j (σ (s i))) (j (σ (s (i + 1)))) X) := Class.sup _ (Class.inf _ x (j.on (oσ _))) (j.on (oσ _))
  have P := piece hy oy sh dom (s0 i) l (oo x') (oo x) ⟨(on_mem jl _).1, on_mono le, (on_mem jl _).2⟩
  have N (Z) : s i * (rk (on (j (σ (s i))) (j (σ (s (i + 1)))) Z) - rk (σ (s i))) ∈
      Icc (a (Z ⊓ j (σ (s (i + 1)))) - a (Z ⊓ j (σ (s i)))) (q * (a (Z ⊓ j (σ (s (i + 1)))) - a (Z ⊓ j (σ (s i))))) := by
    have := meanOn_between (σ := img j.toEmb σ) l Z
    rw [rk_on jl, j.rk_eq, add_sub_cancel_left]
    exact ⟨this.2, le_of_eq_of_le (by rw [← mul_assoc, ← e]; rfl) (mul_le_mul_of_nonneg_left this.1 q0.le)⟩
  have L (Z) : b (Z ⊓ j (σ (s (i + 1)))) + b (j (σ (s i))) ≤ b (on (j (σ (s i))) (j (σ (s (i + 1)))) Z) + b (Z ⊓ j (σ (s i))) := by
    simpa only [b, on, inf_assoc, inf_eq_right.2 jl] using Shadow.meanOn_add_le (img j.toEmb y) (Z ⊓ j (σ (s (i + 1)))) (j (σ (s i)))
  have T := (N ⊤).2; rw [on, top_inf_eq, top_inf_eq, sup_eq_left.2 jl] at T
  have k := le_trans (Finset.sum_le_sum (f := fun k => (b ((M k ⊔ X') ⊓ X ⊓ j (σ (s (i + 1)))) - q * a (X' ⊓ j (σ (s (i + 1))))) -
    (b ((M k ⊔ X') ⊓ X ⊓ j (σ (s i))) - q * a (X' ⊓ j (σ (s i))))) fun k _ => by
      have : b _ ≤ b _ := meanOn_mono ((hy.map _).isWeight.eq_top le_rfl)
        (on_layer (E' := j (σ (s i))) (X := X) (On.indep x' (bl.lies k) d) (On.indep (j.on (oσ (s (i + 1)))) (bl.lies k) d))
      linarith [L ((M k ⊔ X') ⊓ X), (N X').2]) P
  rw [Finset.sum_sub_distrib] at k
  rw [div_mul_div_comm, ← e]
  simp only [Ψ] at k ⊢
  linear_combination k + (B * c + t) * (N X).2 + (B * c + t) * (N X').1 + γ * T + C * T + C * (N X').2 + C * (N X).2 + C * L X' + C * L X

end FiniteCoverTheory.ApproximateModules
