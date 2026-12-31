import Gln.GaussianModel.AllRanks.GeneratingSeries.LevelRaising
import Gln.GaussianModel.AllRanks.GeneratingSeries.Closed

noncomputable section

namespace Grand.Series

open Limit Tube Label Filter Topology 𝔸
open Grand.Cusp (detNorm)
open Zeta (theta face)
open Zero (Space pullTest level_pullTest mapSlices chartTest value term upTo faces SparseFaces straight)
open scoped SchwartzMap

variable {n k M : ℕ} [HasField n] {P : Type} [Setting n P] [NeZero n] [NeZero M] {B B' : Space P} {ℓ : Fin 2 → ℕ} {Ψ : Test (Fin n × Fin (k + 1)) ℂ}
  {h : 3 ≤ (Window.sym M).size} {f : Bool} {φ : 𝓢(Euc (Fin n), ℝ)}

theorem exists_truncateDivisorAt_eq {U : Chart n (.sym M)} {D : P → ℝ} (s : U.Supports D) : ∃ C, truncateDivisorAt U C D = fun p => (D p : ℂ) :=
  s.le.elim fun C l => ⟨‖C‖₊, funext fun p => congrArg Complex.ofReal <|
    have := abs_le.1 ((l p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (U.time_nonneg _)))
    (congrArg _ (min_eq_left this.2)).trans (max_eq_right this.1)⟩

theorem Base.snoc (b : Base M ℓ Ψ) (f φ) : Base M ℓ (snocTest Ψ (lastFn f φ M)) :=
  ⟨b.1.snoc (Test.toComplex (lastFn f φ M)) fun _ => rfl, b.dvd, b.field, level_snocTest b.level (level_lastFn f φ M)⟩

theorem face_of_limit (U : Chart n (.sym M)) (T : 𝓢(Euc (Fin n × Fin (k + 1 + 1)), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin (k + 1 + 1)), B)) {𝓕} (a : Auto 𝓕)
    (lim : ∀ γ (M' : ℕ) (L : ℕ → ℕ) [NeZero M'] [∀ i : ℕ, NeZero (L i)], RamanujanBound.Cusp.compArch γ = 1 → M ∣ M' → (spin U γ (pullTest U.datum Ψ)).level ∣ M' →
      Tendsto L atTop atTop → (∀ i, 2 ≤ L i / (8 * U.height)) → (∀ i, M' ∣ L i) → Tendsto (fun i => torsOf f U.datum •
        B.incl (theta (mapSlices T (snocTest (spin U γ (pullTest U.datum Ψ)) (lastFn f φ (L i)))).mat 1)) atTop (𝓝 (𝓕 γ))) (γ) :
    B.incl (theta (face f (straight U (mapSlices T (pullTest U.datum (snocTest Ψ (lastFn f φ M))))).mat) γ) = 𝓕 γ := by
  obtain ⟨G, q⟩ := Zeta.exists_face f (straight U (mapSlices T (pullTest U.datum (snocTest Ψ (lastFn f φ M)))))
  refine Auto.ext (q ▸ (auto_theta G).map B.incl.continuous) a (fun γ r => ?_) γ
  let L (i : ℕ) := M * (spin U γ (pullTest U.datum Ψ)).level * (i + ⌈16 * U.height⌉₊ + 1)
  have le (i) : i + ⌈16 * U.height⌉₊ + 1 ≤ L i := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  have ne : ∀ i, NeZero (L i) := fun i => .of_pos ((Nat.succ_pos _).trans_le (le i))
  have top : Tendsto L atTop atTop := tendsto_atTop_mono (fun i => by have := le i; simp only [id]; omega) tendsto_id
  refine tendsto_nhds_unique ((B.incl.continuous.tendsto _).comp (tendsto_face f φ T U U.datum Ψ r top))
    ((lim γ (M * (spin U γ (pullTest U.datum Ψ)).level) L r (dvd_mul_right _ _) (dvd_mul_left _ _) top (fun i => ?_) fun _ => dvd_mul_right _ _).congr
      fun _ => (map_smul ..).symm)
  exact (le_div_iff₀ (mul_pos (by norm_num) U.box.height_pos)).2 (by linarith [Nat.ceil_le.1 (show ⌈16 * U.height⌉₊ ≤ L i by have := le i; omega)])

theorem hasSum_faces {ι : Type} {F : ℤ × ι → Test (Fin n × Fin (k + 1)) B} (f γ) (s : SparseFaces F) :
    HasSum (fun a : {a : ℤ × ι // a.1 < 0} => B.incl (theta (face f (F a).mat) γ)) (B.incl (faces f F γ)) := by
  have := ((s (e := Subtype.val (p := fun a : ℤ × ι => a.1 < 0)) 0 Subtype.val_injective (fun a => le_of_lt a.2) f).summable γ).of_norm.hasSum
  rw [faces, Zeta.thetas]
  exact B.incl.hasSum this

namespace Serves

variable (σ : Serves B Ψ h) (σ' : Serves B' (snocTest Ψ (lastFn f φ M)) h) (b : Base M ℓ Ψ)
include b

theorem upTo_eq (τ : Serves B' Ψ h) (j γ) : B.incl (upTo σ.F σ.Z j γ) = B'.incl (upTo τ.F τ.Z j γ) :=
  (σ.hasSum_upTo b j γ).unique ((τ.hasSum_upTo b j γ).congr_fun fun a => by
    rw [incl_term, incl_term, σ.incl_Z, τ.incl_Z, (σ.isMain a).auto.ext (τ.isMain a).auto fun _ r => ((σ.isMain a).finite b r).trans ((τ.isMain a).finite b r).symm])

theorem sparseFaces : SparseFaces σ'.F ∧ SparseFaces σ'.Z := by
  have reg (i X) (z : (snocTest Ψ (lastFn f φ M)).mat X ≠ 0) : RegularAt (ℓ i) (X.submatrix id Fin.castSucc) := b.regular i _ (left_ne_zero_of_mul z)
  have c := b.snoc f φ
  refine ⟨σ'.uniform_F.sparseFaces fun a z => ?_, σ'.uniform_Z.sparseFaces fun a z => ?_⟩
  · have l := not_not.1 (mt σ'.F0_eq_zero_of_not_alive z)
    exact ⟨l.stepMeetsChart_of_alive h, l.oneLeg b.field, Zero.regular_face c.1 c.level (l.oneLeg b.field) reg _⟩
  · have l := not_not.1 (mt σ'.Z0_eq_zero_of_not_alive z)
    exact ⟨l.stepMeetsChart_of_alive h, l.oneLeg b.field, fun u X v p q => (congrArg (σ'.L a) (Zero.regular_face c.1 c.level (l.oneLeg b.field) reg _ u X v p q)).trans (map_zero _)⟩

theorem face_F {a C} {D : P → ℝ} {t : Tame D} (clip : truncateDivisorAt (.of h a.2) C D = weightedExceptionalDivisor (.of h a.2) a.1 (hodgeMass f φ)) {𝓖}
    (m : (restricted k C t (a.1 + 1)).IsMain Ψ (.of h a.2) 𝓖) (γ) :
    B'.incl (theta (face f (σ'.F a).mat) γ) = cls (hodgeFun (.of h a.2) f φ a.1) * B.incl (theta (σ.F a).mat γ) + 𝓖 γ := by
  have solves (y) : (weightedDivisorKind (k + 1) P a.1).Solves (.of h a.2) B' (snocMap f φ ((pullTest a.2.2.1 Ψ).slice y)) := by
    have := (σ'.solves a (adjoin (y, 0))).smul (torsOf f a.2.2.1 * probe (ι := Fin n) f M 0 0)⁻¹
    rwa [slice_pull_snoc f φ _ Ψ (by simp), front_adjoin_eq_fst, back_adjoin, inv_smul_smul₀] at this
    cases f <;> simp [torsOf, probe_false_eq_indicator_lattice, probe_true_eq_indicator_lattice_inv, NeZero.ne M, Nat.card_pos.ne']
  refine face_of_limit (.of h a.2) _ (((σ.isMain a).auto.mul _).add m.auto) (fun γ M' L _ _ r base l top large dv => ?_) γ
  rw [(σ.isMain a).eq r base l, m.eq r base l]
  refine (tendsto_hodge f φ a.1 top l large dv t clip base).congr fun i => congrArg _
    (Kind.theta_main (.inl ⟨fun _ => a.1, rfl⟩) (fun y => ?_) (base.trans (dv i)) (level_snocTest (l.trans (dv i)) (level_lastFn f φ _))).symm
  rw [slice_snoc, slice_spin r]
  exact (solves _).smul _

theorem face_Z (a γ) : B'.incl (theta (face f (σ'.Z a).mat) γ) = (fdeg n : ℂ)⁻¹ • (cls (z : P → ℝ) * (cls (value (.of h a.2) (theta (chartTest (.of h a.2) Ψ).mat γ) *
    (value (.of h a.2) (hodgeJet f φ (.of h a.2)) * weightedExceptionalDivisor (.of h a.2) a.1 1)) * powers (k + 1) P (.of h a.2) a.1)) := by
  refine face_of_limit (Ψ := Ψ) (φ := φ) (.of h a.2) ((SchwartzMap.postcompCLM (σ'.L a)).toLinearMap ∘ₗ Zero.nearMap 2 (Zero.anchor (Chart.of h a.2).box))
    ((((auto_label (acts_of (Zero.isLabel_value _ _) (supports_jump (.of h a.2) a.1)) Ψ).map (continuous_mul_const _)).mul _).map (continuous_const_smul (fdeg n : ℂ)⁻¹))
    (fun γ M' L _ _ r _ l top large dv => ?_) γ
  rw [theta_chartTest r]
  refine ((((tendsto_label P f φ a.1 top l large dv).mul_const _).const_mul _).const_smul _).congr fun i => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_comm, ← σ'.incl, Θ, ← congrFun (Zero.theta_push _ _) 1]
  rfl

theorem face_log (a γ) : B'.incl (theta (face f (σ'.Z a).mat) γ) = (φ 0 / fdeg n : ℂ) • (cls (if f then z' else z : P → ℝ) * B.incl (term σ.F σ.Z a γ)) := by
  rw [σ'.face_Z b, div_eq_inv_mul, mul_smul]
  refine congrArg _ ?_
  rw [σ.mul_term b, Kind.S, ← mul_assoc, ← mul_assoc (cls _), ← smul_mul_assoc, ← mul_smul_comm, ← cls_const_mul]
  · generalize Chart.of h a.2 = U
    have l (w) := acts_of (Zero.isLabel_value (P := P) U w)
    have s := (l (theta (chartTest U Ψ).mat γ) (supports_jump U a.1)).mul (φ 0 : ℂ)
    have s' := l (theta (chartTest U Ψ).mat γ) (l (hodgeJet f φ U) (supports_jump U a.1))
    have e (p : P) (o : z p = 0) : (value U (theta (chartTest U Ψ).mat γ) * (value U (hodgeJet f φ U) * weightedExceptionalDivisor U a.1 1) : P → ℂ) p =
        (bif f then ((U.ball (chain p)).density : ℂ) else 1) * (φ 0 * (value U (theta (chartTest U Ψ).mat γ) * weightedExceptionalDivisor U a.1 1 : P → ℂ) p) := by
      by_cases m : chain p ∈ U.patch
      · simp only [Pi.mul_apply, value_hodgeJet f φ ⟨m, o⟩]; ring
      · simp [weightedExceptionalDivisor, U.E_of_notMem m]
    refine congrArg (· * _) ?_
    cases f
    exacts [avoid_congr (z_mem_avoid _) s' s fun p o => (e p o).trans (one_mul _), (Chart.z'_mul s s'.tame e).symm]
  · cases f
    exacts [z_mem_avoid _, livesOn_z'.mono fun p o t => by_contra fun q => (mirror_z_pos (Chart.inTube (Chart.mem_patch _ t)) (z_pos q)).ne' o]

theorem face_term (a γ) : B'.incl (theta (face f (σ'.F a).mat) γ) - (Real.log (detNorm γ) : ℂ) • B'.incl (theta (face f (σ'.Z a).mat) γ) =
    cls (hodgeFun (.of h a.2) f φ a.1) * B.incl (term σ.F σ.Z a γ) + cls (weightedExceptionalDivisor (.of h a.2) a.1 (hodgeMass f φ)) * B.incl (upTo σ.F σ.Z (a.1 + 1) γ) := by
  by_cases alive : HasChainStep (.of h a.2) a.1
  swap
  · simp [term, σ.F_eq_zero_of_not_alive alive, σ.Z_eq_zero_of_not_alive alive, σ'.F_eq_zero_of_not_alive alive, σ'.Z_eq_zero_of_not_alive alive, weightedExceptionalDivisor_of_not_alive alive, theta, face, Test.mat]
  have s := supports_hodgeMass (P := P) (.of h a.2) f φ a.1
  obtain ⟨C, clip : _ = weightedExceptionalDivisor (.of h a.2) a.1 (hodgeMass f φ)⟩ := exists_truncateDivisorAt_eq s.re
  obtain ⟨_, _, m⟩ := exists_restricted (.of h a.2) C s.re.tame (a.1 + 1) Ψ
  rw [← clip, σ.restrict b (adapted_and_adapted_succ_of_live h (alive.stepMeetsChart_of_alive h)).2 m, σ.face_F σ' b clip m, σ'.face_Z b, σ.term_eq, powers_succ, smul_smul,
    ← div_eq_mul_inv, ← logDet]
  simp only [Kind.logPart, labAt, weightedDivisorKind, restricted, clip, Algebra.smul_def]
  generalize Chart.of h a.2 = U at s
  have l (w) := acts_of (Zero.isLabel_value (P := P) U w)
  have u := (slant_hodge f φ a.1 U).kill (z_mem_avoid _) (l (theta (chartTest U Ψ).mat γ) (supports_jump U a.1))
  have v := avoid_congr (z_mem_avoid _) (l (theta (chartTest U Ψ).mat γ) s) (l (theta (chartTest U Ψ).mat γ) (l (hodgeJet f φ U) (supports_jump U a.1)))
    fun p o => congrArg (_ * ·) (eAt_hodge f φ a.1 U o)
  rw [mul_left_comm (value U (hodgeJet f φ U))] at u
  linear_combination algebraMap ℂ (Class P) (logDet γ) * (powers k P U a.1 * u + xCls P U (a.1 + 1) ^ k * v)

theorem hodge (γ) : B'.incl (faces f σ'.Z γ) = (φ 0 / fdeg n : ℂ) • (cls (if f then z' else z : P → ℝ) * B.incl (upTo σ.F σ.Z 0 γ)) ∧
    Tendsto (fun R => cls (hodgeIn (.sym M) f φ 0 R) * B.incl (upTo σ.F σ.Z 0 γ)) atTop (𝓝 (B'.incl (faces f σ'.F γ - Real.log (detNorm γ) • faces f σ'.Z γ))) := by
  have sum {F} := hasSum_faces (B := B') (ι := Index n (.sym M)) (F := F) f γ
  refine ⟨(sum (σ'.sparseFaces b).2).unique ((((σ.hasSum_upTo b 0 γ).mul_left _).const_smul _).congr_fun fun a => σ.face_log σ' b a γ), ?_⟩
  rw [← (σ.hasSum_upTo b 0 γ).tsum_eq, ← Complex.coe_smul, map_sub, map_smul]
  refine leibniz h (fun a z => (adapted_and_adapted_succ_of_live h (HasChainStep.stepMeetsChart_of_alive h (by_contra fun d => z ?_))).1) (σ.negligible b γ) (fun a D z => ?_)
    (((sum (σ'.sparseFaces b).1).sub ((sum (σ'.sparseFaces b).2).const_smul _)).congr_fun fun a => by rw [σ.face_term σ' b, (σ.hasSum_upTo b _ γ).tsum_eq])
  · simp [term, σ.F_eq_zero_of_not_alive d, σ.Z_eq_zero_of_not_alive d, theta, Test.mat]
  · rw [σ.mul_term b (cls_mem_avoid fun p t _ => z p (Chart.mem_patch _ t)), Kind.S, ← mul_assoc, cls_mul_cls_eq_zero, zero_mul]
    exact fun p => (em _).imp (z p) fun m => by simp [weightedDivisorKind, weightedExceptionalDivisor, Chart.E_of_notMem _ m]

theorem local_restrict (i j) (D : P → ℝ) (A : (Chart.of h i).Adapted j) (s : (Chart.of h i).Supports D) : ∃ (B' : Space P) (G : Test (Fin n × Fin (k + 1)) B'), ∀ γ,
    cls D * B.incl (upTo σ.F σ.Z j γ) = B'.incl (theta G.mat γ) - (Real.log (detNorm γ) / fdeg n : ℂ) •
      (cls (z (P := P)) * cls (fun p => value (.of h i) (theta (chartTest (.of h i) Ψ).mat γ) p * D p) * cls (xFun (.of h i) j) ^ k) := by
  obtain ⟨C, clip⟩ := exists_truncateDivisorAt_eq s
  obtain ⟨B', G, m⟩ := exists_restricted (.of h i) C s.tame j Ψ
  exact ⟨B', G, fun γ => by simpa only [Kind.logPart, restricted, clip, cls_ofReal, mul_assoc] using! σ.restrict b A m γ⟩

theorem flux_congr_of_supported_divisors (i j γ W) (X Y : Class P)
    (e : ∀ D : P → ℂ, (Chart.of h i).Supports D → cls D * X = cls (z (P := P)) * cls (fun p => value (.of h i) W p * D p) * Y) :
    X * B.incl (theta (σ.F (j, i)).mat γ) = X * (cls (fun p : P => value (.of h i) (theta (chartTest (.of h i) Ψ).mat γ) p * Zero.jump (.of h i) j p) *
      ∑ a ∈ Finset.range (k + 1), cls (xFun (.of h i) (j + 1)) ^ a * cls (xFun (.of h i) j) ^ (k - a)) := by
  rw [σ.mul_main b (a := (j, i)) e]
  simp only [← eAt_one, Kind.S, weightedDivisorKind, powers_eq]; rfl

omit b in
theorem local_log (i j γ) : ∃ (w : P → ℂ) (Y : Class P),
    B.incl (theta (σ.Z (j, i)).mat γ) = cls (z (P := P)) * cls (fun p => w p * Zero.jump (.of h i) j p) * Y :=
  ⟨labAt (.of h i) Ψ γ, (fdeg n : ℂ)⁻¹ • powers k P (.of h i) j, by simp only [σ.incl_Z, ← eAt_one, mul_assoc, mul_smul_comm]; rfl⟩

end Serves

instance hasSeries {n : ℕ} [I : HasField n] (P : Type) [S : Setting n P] : Zero.HasSeries P where
  out {M} _ h ℓ Ψ adm dvd level field := by
    have := HasField.neZero n
    obtain ⟨E, r, pos, mul⟩ := I
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
    let I : HasField n := ⟨E, k + 1, pos, mul⟩
    have b : Base (k := k + 1) M ℓ Ψ := ⟨adm, dvd, field, level⟩
    obtain ⟨B, ⟨σ⟩⟩ := (allOrders_serves P h b).exists
    refine ⟨fun γ => B.incl (upTo σ.F σ.Z 0 γ), (allOrders_serves P h b).mono fun _ ⟨τ⟩ => ⟨τ.F, τ.Z, τ.closed b, τ.upTo_eq b σ 0⟩,
      ⟨B, σ.F, σ.Z, fun i => xFun (.of h i), ⟨fun i j A => ⟨tame_xFun _ j, fun p s => by rw [xFun_sharp s, clamp_eq A]⟩, σ.local_log, σ.local_restrict b,
        σ.flux_congr_of_supported_divisors b⟩, σ.closed b, fun _ => rfl⟩, fun f φ => ?_⟩
    obtain ⟨B', ⟨σ'⟩⟩ := (allOrders_serves P h (b.snoc f φ)).exists
    exact ⟨B', σ'.F, σ'.Z, _, σ'.closed (b.snoc f φ), (σ'.sparseFaces b).1, (σ'.sparseFaces b).2, standsIn_hodgeIn M P f φ, σ.hodge σ' b⟩

end Grand.Series
