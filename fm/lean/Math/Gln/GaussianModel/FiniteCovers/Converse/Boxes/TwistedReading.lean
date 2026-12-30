import Gln.GaussianModel.FiniteCovers.Converse.Boxes.BoxSaturation
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.RootsOfUnity

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology Real Entropy
open DivisibilityMarkings.Fan (cyc)
open Integers (PrimePlace window)

theorem exists_diagonal {α : Type*} {P : ℝ → ℕ → α → Prop} (mono : Monotone P) (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ a, P ε n a) :
    ∃ a : ℕ → α, ∀ ε > 0, ∀ᶠ n in atTop, P ε n (a n) := by
  classical
  let Q (n k : ℕ) := ∃ a, P (1 / (k + 1)) n a
  obtain ⟨a, k⟩ := ((h (1 / ((0 : ℕ) + 1)) (by simp)).mono fun n h => Nat.findGreatest_spec (P := Q n) n.zero_le h).choice
  refine ⟨a, fun ε p => ?_⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt p
  filter_upwards [k, h (1 / (j + 1)) (by positivity), eventually_ge_atTop j] with n k q le
  exact mono (le_trans (by gcongr; exact Nat.le_findGreatest le q) l.le) _ _ k

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {K : Coords S.T.galois S.T.InClass} (X : CoverModelData K)

theorem places_mem {I : Type*} {l : Filter I} {n : I → ℕ} :
    ∀ᶠ x in places S.D l n, log x.2.1 ∈ Ico (span (n x.1)) (span (n x.1) + 1) ∧ S.T.InClass x.2.1 (S.T.θ x.2) :=
  mostly_of_ae (.of_forall fun _ => Marks.ae_window fun p m => (Packets.ae_inClass S.T p).mono fun _ h => ⟨m, h⟩)

theorem tendsto_places {I : Type*} {l : Filter I} {n : I → ℕ} (t : Tendsto n l atTop) :
    Tendsto (fun a => (n a.1, a.2)) (places S.D l n) (places S.D atTop id) := tendsto_iff_eventually.2 fun _ h => (eventually_mostly.1 h).comp t

theorem exists_section {F : (ℕ × Z) × PrimePlace L → ℝ} (h : Small (places S.D (most 0) Prod.fst) F) :
    ∃ z : ℕ → unitBand Z 0, Small (places S.D atTop id) fun a => F ((a.1, z a.1), a.2) := by
  obtain ⟨z, best⟩ := exists_diagonal (P := fun ε n (z : unitBand Z 0) => window S.D 1 (span n) {ω | ¬F ((n, z), ω) ≤ ε} ≤ .ofReal ε)
    (fun _ _ l _ _ h => le_trans (measure_mono fun _ => mt (le_trans · l)) (le_trans h (ENNReal.ofReal_le_ofReal l))) fun ε q =>
      (exists_of_mostly (U := fun _ => unitBand Z 0) ((eventually_mostly.1 (h ε q)).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 q))) one_pos
        (by simp [Measure.real])).mono fun _ ⟨z, m, h⟩ => ⟨⟨z, m⟩, h⟩
  refine ⟨z, fun ε q => eventually_mostly.2 ((ENNReal.tendsto_toReal_zero_iff).1 (Small.tendsto (fun δ r => (best _ (lt_min q r)).mono fun i h => ?_) (by simp)))⟩
  exact ENNReal.toReal_le_of_le_ofReal r.le (le_trans (measure_mono fun _ => mt (le_trans · (min_le_left ε δ))) (h.trans (ENNReal.ofReal_le_ofReal (min_le_right ..))))

theorem dist_twistedReading_aut_smul (τ : Aut L) (ω) (y z : L.SubspaceFlag) : dist (rd S.D ω (τ • y)) (rd S.D ω (τ • z)) = dist (rd S.D ω y) (rd S.D ω z) := by
  have e (y : L.SubspaceFlag) (t) : rd S.D ω (τ • y) t = τ • rd S.D ω y t := (Aut.smul_redAt τ (y t)).symm
  rw [← (integrates_dist ..).2, ← (integrates_dist ..).2]; simp only [e, Aut.dist_loc_smul]

variable (K) in
abbrev Word (n : ℕ) := K.Ω n → ZMod (2 ^ ((2 * K.m + 1) * n))

def CoverModelData.mark (n : ℕ) (u : ZMod (2 ^ ((2 * K.m + 1) * n))) (x : Word K n) : L.SubspaceFlag := scaled n ((X.M n).flag fun v => lead n (u * x v))

theorem ent_lead_le {Ω : Type} [Fintype Ω] {N} (n) (x : Ω → ZMod (2 ^ N)) : ent (fun v => lead n (x v)) ≤ 1 * n :=
  (ent_le_of_mem (s := .range (2 ^ n)) fun v => by simpa using (top n (x v)).val_lt).trans_eq (by simp [logb_pow])

theorem CoverModelData.norm_mark (n u x) : ‖X.mark n u x‖ ≤ 1 := le_of_sq_le_sq (by
  rw [mark, norm_scaled_sq, Model.norm_flag, sq_sqrt (ent_nonneg _), one_pow]; exact div_le_of_le_mul₀ n.cast_nonneg zero_le_one (ent_lead_le ..)) zero_le_one

theorem CoverModelData.ent_le {n} {α : Type} (k : K.Ω n → α) : ent k ≤ 2 * K.s * (4 * K.m + 1) * n :=
  ((ent_mono (k' := id) fun _ _ => congrArg k).trans (ent_le_card _)).trans_eq (by simp [logb_mul, logb_pow]; ring)

theorem CoverModelData.modest : ∃ B, ∀ (n r) {α : Type} (k : K.Ω n → α), Modest B r (scaled n ((X.M n).flag k)) ∧ Modest B r (scaled n ((X.M n).neg k)) := by
  obtain ⟨A, h⟩ : ∃ A, ∀ (n) {α : Type} (k : K.Ω n → α), (scaled n ((X.M n).flag k)).MomentLE A ∧ (scaled n ((X.M n).neg k)).MomentLE A :=
    ⟨_, fun n _ k => ⟨momentLE_gauss (Model.law_flag ..) (ent_nonneg _) (ent_le k),
      momentLE_gauss (Model.law_neg ..) (given_nonneg ..) ((given_le_ent ..).trans (ent_le _))⟩⟩
  obtain ⟨B, a, b⟩ := (((tendsto_pow_atTop four_ne_zero).eventually_ge_atTop A).and (eventually_ge_atTop √(max A 0 + 1))).exists
  have key {y : L.SubspaceFlag} {r} (c : y.In S.ConstW) (m : y.MomentLE A) : Modest B r y :=
    ⟨m.mono a, (le_sqrt_of_sq_le (Averages.sq_norm_le m)).trans b, (height_eq_zero.2 (neutral_of_const S c)).trans_le bot_le⟩
  exact ⟨B, fun n _ _ k => ⟨key (const_flag S _ k n) (h n k).1, key (const_neg S _ k n) (h n k).2⟩⟩

structure IsTwist (Ξ : ∀ n, Word K n → L.SubspaceFlag) : Prop where
  mean (n x) : (Ξ n x).mean = 0
  modest : ∃ B, ∀ n x, Modest B (1 - mild n) (Ξ n x)
  norm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖Ξ n x‖ ^ 2 ≤ 1 + ε
  leans : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ {n} {x : Word K n} {y a}, Uniform x → y.In S.ConstW → (∀ u : Units _, a ≤ pair (X.mark n u.1 x) y) → c n * a ≤ pair (Ξ n x) y
  on {n} {x : Word K n} (τ : Aut L) {U} : Uniform x → (∀ u, (τ • X.mark n u x).In (On U ·)) → (τ • Ξ n x).In (On U ·)
  fits {I : Type} {l : Filter I} {n : I → ℕ} {x : ∀ i, Word K (n i)} : Tendsto n l atTop → (∀ i, Uniform (x i)) →
    Small (places S.D l n) fun a => d2 (rd S.D a.2 (Ξ _ (x a.1))) (rd S.D a.2 (X.mark _ (a.2.1.1 ^ K.m : ℕ) (x a.1)))

variable {X} in
theorem IsTwist.total {Ξ} (h : IsTwist X Ξ) (ε : ℝ) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ x, Uniform x → 1 - pair (Ξ n x) (scaled n ((X.M n).total 1)) ≤ ε := by
  obtain ⟨c, t, l⟩ := h.leans
  filter_upwards [t.eventually (le_mem_nhds (sub_lt_self 1 p)), eventually_gt_atTop 0] with n a b x u
  refine sub_le_comm.1 ((a.trans (mul_one _).ge).trans (l u (const_scaled S (fun t => ⟨(X.M n).const_total 1 t, (X.M n).on_total 1 t⟩) _) fun g => ?_))
  rw [CoverModelData.mark, pair_scaled, Model.pair_flag_total, ent_lead_mul u (Nat.le_mul_of_pos_left _ (by simp)), mul_div_cancel_right₀ _ (by positivity)]

namespace CoverModelData

def cyclic (w : C(GalQ, ℝ)) (n : ℕ) (x : Word K n) : Z → L.SubspaceFlag :=
  marks S (X.M n) n w (span n + 3 * √n) fun ζ v => lead n ((cyc _ (S.T.galois ζ)).1 ^ K.m * x v)

theorem cyclic_eq (w n x ζ) : X.cyclic w n x ζ = offsetWeight S w (span n + 3 * √n) ζ • X.mark n ((cyc _ (S.T.galois ζ)).1 ^ K.m) x := rfl

theorem measurable_cyclic (n) (x : Word K n) : Measurable fun ζ v => lead n ((cyc _ (S.T.galois ζ)).1 ^ K.m * x v) :=
  ((continuous_of_discreteTopology (f := fun (u : (ZMod (2 ^ ((2 * K.m + 1) * n)))ˣ) v => lead n (u.1 ^ K.m * x v))).comp
    ((continuous_of_continuousAt_one (cyc _) (tendsto_const_nhds.congr' (eventually_of_mem ((DivisibilityMarkings.Fan.isOpen_ker_cyc _).mem_nhds (one_mem _))
      fun _ m => (map_one _).trans (Eq.symm m)))).comp S.T.galois.continuous)).measurable

variable {w : C(GalQ, ℝ)} (p : 0 ≤ w) (one : ∫ ζ, offsetWeight S w 0 ζ = 1)
include p

theorem norm_cyclic (n x t z) : ‖S.T.avg (X.cyclic w n x) t z‖ ≤ S.T.total (offsetWeight S w (span n + 3 * √n)) z :=
  have m : Marked (X.cyclic w n x) := marked_marks S _ (measurable_cyclic n x) ..
  (S.T.norm_avg_le m ..).trans (S.T.total_mono m.norm (confined_tentFunction ..) (fun ζ => by
    have := offsetWeight_nonneg S p (span n + 3 * √n) ζ
    grw [cyclic_eq, Flag.norm_smul _ this, norm_mark, mul_one]) _)

include one in
theorem cyclic_low {ε : ℝ} (q : 0 < ε) : ∀ᶠ n in atTop, ∀ x t z, Uniform x → |Z.pos z + span n| ≤ 1 →
    d2 (S.T.avg (X.cyclic w n x) t z) (X.mark n ((cyc _ (S.T.galois z⁻¹)).1 ^ K.m) x) ^ 2 ≤ ε ^ 2 + 2 * (1 + ε) * ε := by
  obtain ⟨A, mild⟩ := exists_mild (9 * exp (K.m * 2)) (K.m * 3)
  filter_upwards [mild, blind_eventually_neg_le_pair_scaled S.G 1 A q, eventually_total S w q, tendsto_root.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with n mild blind total two pos x t z u near
  have ⟨z₁, z₂⟩ := _root_.abs_le.1 near
  have le : n ≤ (2 * K.m + 1) * n := Nat.le_mul_of_pos_left _ (by simp)
  have a := le_pair_marks S (X.M n) (n := n) (a := 1 - ε) (o := span n + 3 * √n) (z := z) (y := X.mark n ((cyc _ (S.T.galois z⁻¹)).1 ^ K.m) x)
    (measurable_cyclic n x) p (const_flag S _ _ n) t fun P θ i j => by
      rw [Z.pos_mul, Z.pos_inv, Packets.pos_of_inClass i, _root_.abs_le] at j
      have e := ent_lead_mul u le (cyc _ (S.T.galois (θ * z⁻¹)) ^ K.m)
      have b := blind (X.M n) (k' := fun v => lead n ((cyc _ (S.T.galois z⁻¹)).1 ^ K.m * x v)) (e.trans (one_mul _).symm).le (by
        simp only [map_mul, Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, mul_assoc, ← Nat.cast_pow,
          DivisibilityMarkings.Fan.cyc_frob P.2 (fun e => by rw [e] at j; push_cast at j; linarith [log_le_self zero_le_two]) (Packets.isFrobMod_of_inClass i)]
        refine (given_mul _ le _).trans (le_trans (by simp) (mild (2 * (2 * (P ^ K.m : ℕ)) + 5) (by positivity) ?_))
        have u : (1 : ℝ) ≤ P := mod_cast P.2.pos
        grw [mul_assoc, ← exp_add, mul_assoc, ← mul_add, ← show log P ≤ 2 + 3 * √n by linarith, exp_nat_mul, exp_log (by positivity)]
        push_cast; linarith [one_le_pow₀ (n := K.m) u])
      rw [pair_scaled, Model.pair_flag_neg, e, sub_div, div_self (by positivity), Units.val_pow_eq_pow_val] at b
      rw [mark, pair_scaled]; linarith
  have b := one ▸ total (span n + 3 * √n) z (by linarith)
  have c := Flag.norm_nonneg (S.T.avg (X.cyclic w n x) t z)
  have d := Flag.norm_nonneg (X.mark n ((cyc _ (S.T.galois z⁻¹)).1 ^ K.m) x)
  grw [d2_sq, X.norm_cyclic p, norm_mark, cyclic, ← a]
  nlinarith [_root_.abs_le.1 b]

variable {x₀ : ∀ n, Word K n} (u₀ : ∀ n, Uniform (x₀ n))
include one u₀

theorem small_low {I : Type*} {l : Filter I} (n : I → ℕ) (z : I → Z) (t : I → ℝ) (a : Tendsto n l atTop) (b : ∀ᶠ i in l, |Z.pos (z i) + span (n i)| ≤ 1) :
    Small l fun i => d2 (S.T.avg (X.cyclic w _ (x₀ (n i))) (t i) (z i)) (X.mark _ ((cyc _ (S.T.galois (z i)⁻¹)).1 ^ K.m) (x₀ (n i))) :=
  .of_sq (.of_forall (e := fun ε => ε ^ 2 + 2 * (1 + ε) * ε) fun _ q => ((a.eventually (X.cyclic_low p one q.1)).and b).mono fun _ h => h.1 _ _ _ (u₀ _) h.2)

variable [S.Laws] {H : ℕ → Subgroup GalQ} {m : ℕ → Z → L.SubspaceFlag} (eq : ∀ n, X.cyclic w n (x₀ n) = m n) (F : Family S X.q H (fun n => span n + 3 * √n) m)
include eq F

theorem cyclic_near : Small (most 0) fun x => d2 (avg S m mild x) (avg S m strong x) := by
  have A {t t'} (a : t = mild ∨ t = strong) (b : t' = mild ∨ t' = strong) := F.alike_pair (ξ := (-span ·)) (ξ' := 0) (t := t) (t' := t') F fun x e n => by
    have : -span n ≤ x n := by obtain rfl | rfl := e <;> simp [span_nonneg]
    have r := sqrt_nonneg n
    obtain rfl | rfl := a <;> obtain rfl | rfl := b <;> clear * - this r <;> grind
  have l (t : ℕ → ℝ) := X.small_low p one u₀ (l := most (-span ·)) Prod.fst Prod.snd (t ·.1) tendsto_mostly (most_mem.mono fun x ⟨a, b⟩ => by clear * - a b; grind)
  simp only [eq] at l
  have s := ((l mild).add (l strong)).mono fun x => (d2_triangle ..).trans_eq (congrArg _ (d2_comm ..))
  refine .of_sq (((((A (.inl rfl) (.inl rfl)).sub (A (.inl rfl) (.inr rfl))).sub ((A (.inl rfl) (.inr rfl)).sub (A (.inr rfl) (.inr rfl)))).small
    ((s.mul ((s 1 one_pos).mono fun _ h => ⟨d2_nonneg .., h⟩)).mono fun x => ?_)).mono fun x => ?_)
  all_goals simp only [← sq, d2_sq, Pi.sub_apply, pair_self]; linarith

theorem cyclic_mark_approx_avg : Small (places S.D (most 0) Prod.fst) fun a : (ℕ × Z) × _ => dist (rd S.D a.2 (avg S m mild a.1))
    (rd S.D a.2 (X.mark _ ((cyc _ (S.T.galois (S.T.θ a.2 * a.1.2⁻¹))).1 ^ K.m) (x₀ a.1.1))) := by
  have l := X.small_low p one u₀ (l := places S.D (most (Z := Z) 0) Prod.fst) (·.1.1) (fun a => a.1.2 * (S.T.θ a.2)⁻¹) (strong ·.1.1)
    (Tendsto.comp (g := Prod.fst) tendsto_mostly tendsto_mostly) (by
      filter_upwards [tendsto_mostly.eventually most_mem, places_mem] with a ⟨u, v⟩ ⟨⟨x, y⟩, _⟩
      simp only [Z.pos_mul, Z.pos_inv, S.T.pos_θ, Pi.zero_apply] at u v ⊢; clear * - u v x y; grind)
  simp only [eq, mul_inv_rev, inv_inv] at l
  refine ((((X.cyclic_near p one u₀ eq F).comp tendsto_mostly).add (F.agree fun n => by linarith [sqrt_nonneg n])).add l).mono fun a => ?_
  refine (dist_le_d2 ..).trans ?_
  rw [rk_top, Nat.card_unique, Nat.cast_one, sqrt_one, one_mul]
  exact (d2_triangle ..).trans (add_le_add ((d2_triangle ..).trans (add_le_add ((spec S.D a.2).d2_le ..) le_rfl)) ((spec S.D a.2).d2_le ..))

theorem exists_point : ∃ z : ℕ → unitBand Z 0, Small (places S.D atTop id) fun a => dist (rd S.D a.2 (S.T.avg (m a.1) (mild a.1) (z a.1)))
    (rd S.D a.2 (X.mark _ ((cyc _ (S.T.galois (S.T.θ a.2 * (z a.1).1⁻¹))).1 ^ K.m) (x₀ a.1))) :=
  (exists_section (X.cyclic_mark_approx_avg p one u₀ eq F) :)

omit p one u₀ eq F in
theorem exists_twist : ∃ Ξ, IsTwist X Ξ := by
  obtain ⟨w, p, -, same, one⟩ := exists_weight S isClopen_univ univ_nonempty
  have ⟨x₀, u₀⟩ : ∃ x : ∀ n, Word K n, ∀ n, Uniform (x n) := ⟨_, fun n => uniform_top (K.primitive 1) 0 (by gcongr; norm_num)⟩
  have F : Family S X.q (fun n => (cyc ((2 * K.m + 1) * n)).ker) (fun n => span n + 3 * √n) fun n => X.cyclic w n (x₀ n) :=
    family S X.M p (fun n => measurable_cyclic n _) (fun _ _ => ent_lead_le ..) ((eventually_cast (2 * K.m + 2)).mono fun n l =>
      ⟨DivisibilityMarkings.Fan.tame_ker (by push_cast; nlinarith [K.m.cast_nonneg (α := ℝ), sq_nonneg (n : ℝ)]), fun _ _ _ => same _ _ .rfl⟩)
        (.of_forall fun n => ⟨∅, .empty, by simp, fun ζ _ _ u _ e => by simp only [map_mul, MonoidHom.mem_ker.1 e, mul_one]⟩)
  obtain ⟨z, best⟩ := X.exists_point p one u₀ (fun _ => rfl) F
  choose! γ gate using fun n (x : Word K n) (u : Uniform x) => exists_perm_comp_eq_of_uniform (X := fun v => (cyc _ (S.T.galois (z n).1⁻¹) ^ K.m).mulLeft (x₀ n v))
    (fun g => (u₀ n fun y => g (Units.mulLeft _ y)).trans (uniform_equiv _ g)) u
  have move {n} {x : Word K n} (u : Uniform x) (ζ) : (X.M n).gate (γ n x) • X.mark n ((cyc _ (S.T.galois (ζ * (z n).1⁻¹))).1 ^ K.m) (x₀ n) =
      X.mark n ((cyc _ (S.T.galois ζ)).1 ^ K.m) x := by
    simp only [mark, scaled, aut_smul, Model.gate_smul_flag_eq_flag_comp_symm, ← gate n x u _, map_mul, Units.val_mul, mul_pow, mul_assoc, Units.mulLeft_apply, Units.val_pow_eq_pow_val]
  have moved {n} {x : Word K n} (u : Uniform x) (ζ) := move u (ζ * z n)
  simp only [mul_inv_cancel_right] at moved
  obtain ⟨B, b⟩ := F.bounded
  replace b (n x) := ((b n (mild n) (z n)).mono (r' := 1 - mild n) (by linarith [(z n).2.2])).aut ((X.M n).gate (γ n x))
  have total : Tendsto (fun n : ℕ => S.T.total (offsetWeight S w (span n + 3 * √n)) (z n)) atTop (𝓝 1) := Metric.nhds_basis_closedBall.tendsto_right_iff.2
    fun ε q => (eventually_total S w q).mono fun n h => one ▸ h _ _ (by linarith [root_le_offset n, (z n).2.1])
  refine ⟨fun n x => (X.M n).gate (γ n x) • S.T.avg (X.cyclic w n (x₀ n)) (mild n) (z n), fun _ _ => (mean_aut ..).trans (F.mean_eq ..), ⟨B, b⟩, fun ε q => ?_,
    ⟨_, total, fun {n x y a} u c h => ?_⟩, fun {n x} τ U u h => ?_, fun {I l n x} t u => ?_⟩
  · filter_upwards [(total.pow 2).eventually (ge_mem_nhds (show 1 ^ 2 < 1 + ε by simpa))] with n h x
    exact (pow_le_pow_left₀ (Flag.norm_nonneg _) ((norm_aut ..).trans_le (X.norm_cyclic p ..)) 2).trans h
  · rw [← smul_inv_smul ((X.M n).gate (γ n x)) y, pair_aut]
    refine le_pair_marks S _ (measurable_cyclic n _) p (fun t => ?_) _ fun _ θ _ _ => ?_
    · rw [← map_inv]; exact ⟨In.aut (fun t => (c t).1) (Model.const_graph_gate ..) t, In.aut (fun t => (c t).2) ((X.M n).on_sites_graph_gate₂ _) t⟩
    · rw [← pair_aut ((X.M n).gate (γ n x)), smul_inv_smul, ← mark, moved u, ← Units.val_pow_eq_pow_val]; exact h _
  · rw [← mul_smul, ← S.T.avg_aut (F.marked n)]
    refine S.T.on_avg ((F.marked n).aut _) _ _ fun ζ => ?_
    simp only [cyclic_eq, aut_smul, mul_smul, moved u]; exact (h _).smul (isLat_class _) _
  obtain ⟨B', b'⟩ := X.modest
  refine small_d2 S.D (fun _ => b ..) (fun _ => (b' _ 0 _).1) ((best.comp (tendsto_places t)).of_le ?_)
  filter_upwards [places_mem, (t.comp tendsto_mostly).eventually (eventually_cast 1)] with a ⟨⟨l, _⟩, i⟩ big
  rw [Nat.cast_pow, ← DivisibilityMarkings.Fan.cyc_frob a.2.1.2 (fun e => ?_) (Packets.isFrobMod_of_inClass i), ← move (u _), dist_twistedReading_aut_smul]
  rw [e, span] at l; push_cast at l
  nlinarith only [l, log_lt_log two_pos (y := 4) (by norm_num), log_pos one_lt_two, show (1 : ℝ) ≤ n a.1 from big]

end CoverModelData
end FiniteCoverTheory.Converse.Boxes
