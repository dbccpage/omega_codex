import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.BlockLaws
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.Rounding
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
theorem within_box {L : Type} [RkLat L] {x y : Fil L} {R R' : ℝ} (h : x.Within R) (h' : y.Within R') : (x ⊞₂ y).Within (R + R') := by
  refine ⟨fun c l => ?_, fun c l => ?_⟩ <;> rw [Fil.box_step]
  · exact top_unique (le_iInf₂ fun c' k => le_iSup_of_le (-R) (by rw [h.1 _ le_rfl, h'.1 _ (by linarith [Set.mem_Iio.1 k]), inf_idem]))
  · refine bot_unique (iInf₂_le_of_le ((c + (R + R')) / 2) (Set.mem_Iio.2 (by linarith)) (iSup_le fun a => ?_))
    rcases le_or_gt a R with k | k
    · rw [h'.2 _ (by linarith)]; exact inf_le_right
    · rw [h.2 _ k]; exact inf_le_left
theorem within_fil_of_within {L L' : Type} [RkLat L] [RkLat L'] (e : LengthPreservingMonotoneMap L L') {x : Fil L} {R : ℝ} (h : x.Within R) : (e.fil x).Within R :=
  ⟨fun a l => (congrArg e.f (h.1 a l)).trans e.ht, fun a l => (congrArg e.f (h.2 a l)).trans (Fil.map_bot_of_val _ e.hv)⟩
theorem within_geo {L : Type} [RkLat L] {x y : Fil L} {R : ℝ} {a b : ℝ≥0} (e : (a : ℝ) + b = 1) (h : x.Within R) (h' : y.Within R) :
    (a • x ⊞₂ b • y).Within R := by
  have := within_box (h.smul a) (h'.smul b)
  rwa [← add_mul, e, one_mul] at this
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {R : ℝ}
theorem within_g (g : Ren) {x : W.M.F} (h : x.Within R) : (g • x).Within R :=
  ⟨fun a l => (congrArg ((W.act.hom g).app Unit) (h.1 a l)).trans (PP.Hom.app_top _), fun a l => (congrArg ((W.act.hom g).app Unit) (h.2 a l)).trans (PP.Hom.app_bot _)⟩
theorem within_directSum {z : ι → W.M.F} (h : ∀ a, (z a).Within R) : (ds z).Within R :=
  ⟨fun a l => funext fun _ => by rw [directSum_step, funext fun i => (h i).1 a l]; exact HarderNarasimhan.directSumSub_top,
    fun a l => funext fun _ => by rw [directSum_step, funext fun i => (h i).2 a l]; exact HarderNarasimhan.directSumSub_bot⟩
theorem within_op {θ : Matrix κ ι K} (b : Bij θ) {x : IndexedFiltrationSpace W ι} (h : x.Within R) : (op θ x).Within R :=
  let ⟨e, _, _, k⟩ := exists_map_inducing_operator (W := W) b; k ▸ within_fil_of_within e h
theorem within_gr [LinearOrder ι] {x : IndexedFiltrationSpace W ι} (h : x.Within R) (s) : (gr x s).Within R :=
  have := within_fil_of_within grV h
  ⟨fun a l => (gr_step _ _ _).trans (congrFun (this.1 a l) s), fun a l => (gr_step _ _ _).trans (congrFun (this.2 a l) s)⟩
theorem Bij.two [DecidableEq ι] {t : Matrix ι ι K} (h : Bij t) : Bij t⁻¹ ∧ (∀ x : IndexedFiltrationSpace W ι, op t (op t⁻¹ x) = x) ∧ ∀ x : IndexedFiltrationSpace W ι, op t⁻¹ (op t x) = x := by
  obtain ⟨s, a, b⟩ := h.inv
  have T := basicLawsStatement_holds K W
  have B := bij_of b a
  rw [inv_eq_left_inv a]
  exact ⟨B, fun x => by rw [← T.op_mul _ _ h B, b, T.op_one], fun x => by rw [← T.op_mul _ _ B h, a, T.op_one]⟩
theorem dist_directSum_renaming_smul (g : ι → Ren) (x y : W.M.F) : dist (ds fun a => g a • x) (ds fun a => g a • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_directSum]
  simp only [_root_.dist_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 card_ne_zero)
end
section
variable {𝒬 : Finset Nat.Primes} {k : Type} [Fintype k] {f g : Nat.Primes → k → ℝ}
theorem ex_mono (h : ∀ q ∈ 𝒬, ∀ i, f q i ≤ g q i) : MeanOverPrimesAndTests 𝒬 f ≤ MeanOverPrimesAndTests 𝒬 g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun q a => Finset.sum_le_sum fun i _ => h q a i) (by positivity)
theorem ex_add : MeanOverPrimesAndTests 𝒬 (fun q i => f q i + g q i) = MeanOverPrimesAndTests 𝒬 f + MeanOverPrimesAndTests 𝒬 g := by simp only [MeanOverPrimesAndTests, Finset.sum_add_distrib, add_div]
theorem ex_mul (c : ℝ) : MeanOverPrimesAndTests 𝒬 (fun q i => c * f q i) = c * MeanOverPrimesAndTests 𝒬 f := by simp only [MeanOverPrimesAndTests, ← Finset.mul_sum, mul_div_assoc]
theorem ex_sum {σ : Type} [Fintype σ] (f : σ → Nat.Primes → k → ℝ) : MeanOverPrimesAndTests 𝒬 (fun q i => ∑ s, f s q i) = ∑ s, MeanOverPrimesAndTests 𝒬 (f s) := by
  simp only [MeanOverPrimesAndTests, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ (α := σ))]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
variable [Nonempty k] (h0 : (0 : ℝ) < 𝒬.card)
include h0
theorem ex_const (c : ℝ) : MeanOverPrimesAndTests 𝒬 (fun _ (_ : k) => c) = c := by
  have : (0 : ℝ) < card k := Nat.cast_pos.2 card_pos
  simp only [MeanOverPrimesAndTests, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
theorem ex_mk {M e : ℝ} {f : Nat.Primes → ℝ} (h : HasTotalWeightAtMost M f) (p : ∀ q, 0 ≤ f q) (l : 2 * M ≤ e * 𝒬.card) : MeanOverPrimesAndTests 𝒬 (fun q (_ : k) => f q) ≤ e := by
  have : (0 : ℝ) < card k := Nat.cast_pos.2 card_pos
  have s : ∑ q ∈ 𝒬, f q ≤ 2 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h 𝒬) zero_le_two)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ q.1 by exact_mod_cast q.2.two_le)
    nlinarith [p q, Real.log_two_gt_d9]
  simp only [MeanOverPrimesAndTests, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [div_le_iff₀ (by positivity)]; nlinarith
end
theorem sq_tri {a d e l : ℝ} (l0 : 0 < l) (a0 : 0 ≤ a) (h : a ≤ d + e) : a ^ 2 ≤ (1 + l) * d ^ 2 + (1 + 1 / l) * e ^ 2 := by
  have : 2 * d * e ≤ l * d ^ 2 + 1 / l * e ^ 2 := by
    have := div_nonneg (sq_nonneg (l * d - e)) l0.le
    rw [show (l * d - e) ^ 2 / l = l * d ^ 2 + 1 / l * e ^ 2 - 2 * d * e by field_simp; ring] at this
    linarith
  nlinarith [pow_le_pow_left₀ a0 h 2]
theorem near_min {X : Type} (L : ℕ → X → Prop) (Ψ : X → ℝ) (p : ∀ x, 0 ≤ Ψ x) {P : X} (hP : L 0 P) {N : ℕ} {e : ℝ} (e0 : 0 ≤ e) (l : Ψ P < N * e) :
    ∃ n < N, ∃ u, L n u ∧ Ψ u ≤ Ψ P ∧ ∀ u', L (n + 1) u' → Ψ u ≤ Ψ u' + e := by
  by_contra! h
  have : ∀ n ≤ N, ∃ u, L n u ∧ Ψ u ≤ Ψ P - n * e := fun n => n.rec (fun _ => ⟨P, hP, by simp⟩) fun n ih k => by
    obtain ⟨u, a, b⟩ := ih (Nat.le_of_succ_le k)
    obtain ⟨u', c, d⟩ := h n k u a (b.trans (sub_le_self _ (by positivity)))
    exact ⟨u', c, by push_cast; linarith⟩
  obtain ⟨u, -, b⟩ := this N le_rfl
  linarith [p u]

variable {A : Arith} {dg : Degree A} {C : ℕ} (kt : HeightReductionLaws dg C) {𝒬 : Finset Nat.Primes} {I : Finset Name} {H h S r : ℝ}
theorem IsLowFamily.mono {ι : Type} [Fintype ι] [Nonempty ι] {x : IndexedFiltrationSpace A.toLeveledPartitionPartyModel ι} {h' : ℝ} (a : IsLowFamily dg I h S x) (l : h ≤ h') : IsLowFamily dg I h' S x :=
  ⟨a.1, a.2.1, fun c => ⟨(a.2.2 c).1, (a.2.2 c).2.trans (by gcongr)⟩⟩
include kt
theorem move (m : TwoPresentations 𝒬 I H) {q₀} (ne : q₀ ∈ 𝒬) {u : A.M.F} (S2 : 2 ≤ S) (H1 : 1 ≤ H) (Hh : H ≤ h) (lo : Lo dg I h S u) (w : u.Within r) :
    ∃ (y : Fin (m.n + 1) → A.M.F) (η : Fin (m.n + 1) → ℝ) (f₁ f₂ f₃ : Nat.Primes → ℝ), ∑ s, η s ≤ S ^ (5 * C) * h * (m.n + 1) ∧
      (∀ s, 0 ≤ η s ∧ Lo dg I (η s) (S ^ 2) (y s) ∧ (y s).Within r) ∧ HasTotalWeightAtMost (S ^ (5 * C) * h) (fun q => f₁ q ^ 2) ∧ HasTotalWeightAtMost (S ^ (5 * C) * h) (fun q => f₂ q ^ 2) ∧
      HasTotalWeightAtMost (S ^ (5 * C) * h) f₃ ∧ (∀ q, 0 ≤ f₃ q) ∧ ∀ q ∈ 𝒬, ∀ z, ∃ a d, 0 ≤ a ∧ ∑ s, dist (A.reduceFiltration q (y s)) z ^ 2 = a ^ 2 * (m.n + 1) ∧ a ≤ d + f₁ q + f₂ q ∧
        d ^ 2 ≤ (dist (A.reduceFiltration q u) z ^ 2 + (dist (A.reduceFiltration q u) z + m.d z) ^ 2) / 2 - m.d u ^ 2 / 4 + f₃ q := by
  have S1 : 1 ≤ S := by linarith
  have h1 : 1 ≤ h := H1.trans Hh
  have up : ∀ i j, i ≤ j → S ^ i * h ≤ S ^ j * h := fun i j l => by gcongr
  have ge : ∀ i, h ≤ S ^ i * h := fun i => le_mul_of_one_le_left (by linarith) (one_le_pow₀ S1)
  have cs : ∀ i, C * (S ^ i * h) ≤ S ^ (i + C) * h := fun i => by
    have : (C : ℝ) ≤ S ^ C := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two S2 C)
    rw [pow_add, mul_comm (S ^ i) (S ^ C), mul_assoc]; gcongr
  have l2 : Real.log (card (Fin (m.n + 1))) ^ 2 ≤ h := by simpa using m.ent.1.trans Hh
  have l1 : Real.log (card (Fin (m.n + 1))) ≤ h := by nlinarith [sq_nonneg (Real.log (card (Fin (m.n + 1))) - 1)]
  have en : ∀ e i, Ent (S ^ i * h) (m.t e) := fun e i a b => (m.ent.2 e a b).trans (Real.exp_le_exp.2 (Hh.trans (ge i)))
  have bq : ∀ e, Bij (intCastMatrix₂ ℚ (m.t e)) := fun e => (kt.rd_op q₀ _ (m.bij e _ ne)).1
  let a : Bool → IndexedFiltrationSpace A.toLeveledPartitionPartyModel _ := fun e => op (intCastMatrix₂ ℚ (m.t e))⁻¹ (ds fun s => m.g e s • u)
  have la : ∀ e, IsLowFamily dg I (S ^ C * h) S ((1 / 2 : ℝ≥0) • a e) := fun e => kt.lowFamily_smul _ _ _ _ _ S2 (by norm_num)
    (((kt.lo_op I (S ^ 0 * h) S _ _ (l1.trans (ge _)) (h1.trans (ge _)) (en e 0) (bq e)).2 (by
      rw [(bq e).two.2.1]; exact (kt.low_directSum _ _ _ _ _ (m.ren e) lo).mono (ge _))).mono ((cs 0).trans_eq (by rw [zero_add])))
  obtain ⟨b₁, b₂, b₃⟩ := kt.lowFamily_box _ _ _ _ _ S2 (l1.trans (ge _)) (h1.trans (ge _)) (la true) (la false)
  rw [← mul_assoc, ← pow_add] at b₁ b₂ b₃
  obtain ⟨⟨η, c₁, c₂⟩, c₃⟩ := kt.lo_gr _ _ _ _ (by nlinarith) (l2.trans (ge _)) (h1.trans (ge _))
    (((kt.lo_op I _ _ _ _ (l1.trans (ge _)) (h1.trans (ge _)) (en true _) (bq true)).1 b₁).mono (cs _))
  rw [← mul_assoc, ← pow_mul, ← pow_add, show 2 * C + (C + C + C) = 5 * C by ring] at c₁ c₃
  set x := op (intCastMatrix₂ ℚ (m.t true)) ((1 / 2 : ℝ≥0) • a true ⊞₂ (1 / 2 : ℝ≥0) • a false)
  have wa : ∀ e, (a e).Within r := fun e => within_op ((bq e).two (W := A.toLeveledPartitionPartyModel)).1 (within_directSum fun _ => within_g _ w)
  refine ⟨fun s => (m.g true s)⁻¹ • gr x s, η, _, _, _, by simpa using c₁, fun s => ⟨(c₂ s).1, kt.lo_rn _ _ _ _ _ (m.ren _ s).inv (c₂ s).2,
    within_g _ (within_gr (within_op (bq _) (within_geo (by norm_num) (wa _) (wa _))) s)⟩, fun Q => (b₂ Q).trans (up _ _ (by omega)), c₃,
    fun Q => (b₃ Q).trans (up _ _ (by omega)), fun q => ?_, fun q hq z => ?_⟩
  · obtain ⟨e, -, k⟩ := kt.reduction_eq_filtrationMap q (Fin (m.n + 1))
    exact sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (k ▸ (e.lip.dist_le_mul _ _).trans_eq (by simp)) 2)
  have T := basicLawsStatement_holds _ (A.res q)
  have b := fun e => (m.bij e q hq).two (W := A.res q)
  obtain ⟨e, -, k⟩ := kt.reduction_eq_filtrationMap q (Fin (m.n + 1))
  have ra : ∀ e, rd q (a e) = op (intCastMatrix₂ _ (m.t e))⁻¹ (ds fun s => m.g e s • A.reduceFiltration q u) := fun e => by
    rw [← (b e).2.2 (rd q (a e)), ← (kt.rd_op q _ (m.bij e q hq)).2, (bq e).two.2.1, kt.reduction_directSum₂]; simp only [kt.red_rn]
  let Z := fun e => op (intCastMatrix₂ (Kbar q) (m.t e))⁻¹ (ds fun s => m.g e s • z)
  have dz : ∀ e, dist (Z e) (rd q (a e)) = dist (A.reduceFiltration q u) z := fun e => by rw [ra, (T.op_iso _ (b e).1).1.dist_eq, dist_directSum_renaming_smul, dist_comm]
  have sm : ∀ c x, rd q (c • x) = (c : ℝ≥0) • rd q x := fun c x => by rw [k, e.smul]
  refine ⟨dist (ds fun s => A.reduceFiltration q (gr x s)) (ds fun s => m.g true s • z), dist (Z true) (Hadamard.mid (rd q (a true)) (rd q (a false))), dist_nonneg, ?_, ?_, ?_⟩
  · rw [dist_sq_directSum, Fintype.card_fin, Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]
    exact Finset.sum_congr rfl fun s _ => by rw [kt.red_rn, ← _root_.dist_smul (m.g true s), smul_inv_smul]
  · have g := (T.gr_lip (rd q x) (ds fun s => m.g true s • z)).1
    rw [T.graded_directSum] at g
    refine (dist_triangle _ (ds (gr (rd q x))) _).trans ((add_comm _ _).trans_le (add_le_add (g.trans ?_) le_rfl))
    rw [(kt.rd_op q _ (m.bij _ q hq)).2, ← (b true).2.1 (ds _), (T.op_iso _ (m.bij _ q hq)).1.dist_eq, mid_eq_box, smul_box, ← sm, ← sm, dist_comm]
    exact dist_triangle_right _ _ _
  · have c := Hadamard.dist_midpoint_sq_le₂ (rd q (a true)) (rd q (a false)) (Z true)
    have t := pow_le_pow_left₀ dist_nonneg (dist_triangle (Z true) (Z false) (rd q (a false))) 2
    rw [dz, add_comm (dist _ _)] at t
    rw [dz] at c
    simp only [sm, HCone.dist_smul]
    change _ ≤ (_ + (_ + dist (Z true) (Z false)) ^ 2) / 2 - dist (a true) (a false) ^ 2 / 4 + _
    push_cast; linarith

end JetModuleSystems.U
