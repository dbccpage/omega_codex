import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.ShiftOperators.IteratedShiftLinear

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIteratedShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem derivBound_of_order_le {N N' : ℕ} {f : GL (Fin n) 𝕜 → ℂ} {B : ℝ} (hN : N ≤ N') (h : PBk N' f B) : PBk N f B := fun w hw => h w (hw.trans hN)

theorem derivBound_sum_smul {ι : Type} [Fintype ι] {N : ℕ} (a : ι → ℂ) (h : ι → GL (Fin n) 𝕜 → ℂ) (hs : ∀ i, Sm (h i)) (K b : ι → ℝ) (ha : ∀ i, ‖a i‖ ≤ K i)
    (hb : ∀ i, PBk N (h i) (b i)) : PBk N (∑ i, a i • h i) (∑ i, K i * b i) := fun w hw x hx => by
  rw [(Sm_sum_and_wdk_sum_smul Finset.univ a h hs).2 w, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul (ha i) (hb i w hw x hx) (norm_nonneg _) ((norm_nonneg _).trans (ha i))

theorem kap_sh (lst : ExponentListShiftRules) (M : List CharacterEntry) (e : CharacterEntry) : kap 𝕜 n (sh1 M n e) = rA 𝕜 (M.getD n 0 + e) - n / 2 := by
  rw [kap, (lst n M 0 0 e 0).2.2.2.1]

theorem kap_near (lst : ExponentListShiftRules) {L M : List CharacterEntry} {R : ℝ} (h : IsNearExponentList (n + 1) L R M) (e : CharacterEntry) : ‖kap 𝕜 n (sh1 M n e) - kap 𝕜 n (sh1 L n e)‖ ≤ R := by
  obtain ⟨h1, h2⟩ := h n (Nat.lt_succ_self n)
  rw [kap_sh lst, kap_sh lst]
  have : rA 𝕜 (M.getD n 0 + e) - n / 2 - (rA 𝕜 (L.getD n 0 + e) - n / 2) = (M.getD n 0).2 - (L.getD n 0).2 := by
    unfold rA
    simp only [Prod.fst_add, Prod.snd_add, h1]
    ring
  rw [this]; exact h2

theorem pol_bd (q : Polynomial ℂ) (z0 : ℂ) (R : ℝ) : ∃ K : ℝ, ∀ z, ‖z - z0‖ ≤ R → ‖q.eval z‖ ≤ K := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z0 R).exists_bound_of_continuousOn (f := fun z => q.eval z) q.continuous.continuousOn
  exact ⟨C, fun z hz => hC z (by rwa [Metric.mem_closedBall, dist_eq_norm])⟩

variable {ι : Type} [Fintype ι] (w : ι → List (Fin (n + 1) × Fin (n + 1))) (k : ι → Fin (n + 1)) (p : ι → Polynomial ℂ)

theorem exists_derivBound_shiftOperator (vE : PartitionOfUnityLeibnizRule) (opb : DerivativeProductNormBound) (N : ℕ) (z0 : ℂ) (R : ℝ) : ∃ C : ℝ, ∀ κ, ‖κ - z0‖ ≤ R → ∀ h : GL (Fin (n + 1)) 𝕜 → ℂ, Sm h → ∀ B,
    PBk (N + ∑ i, (w i).length) h B → PBk N (PolynomialDifferentialOperatorSum w k p κ h) (C * B) := by
  choose Ci hCi using fun i => opb 𝕜 n (w i) (k i) N
  choose Ki hKi using fun i => pol_bd (p i) z0 R
  refine ⟨∑ i, Ki i * Ci i, fun κ hκ h hh B hB => ?_⟩
  have := derivBound_sum_smul (N := N) (fun i => (p i).eval κ) (fun i => holomorphicFieldWord (w i) fun g => ub (k i) g * h g) (fun i => Sm_wdh_of_Sm (Sm_ub_mul_of_Sm vE hh _) _) Ki (fun i => Ci i * B)
    (fun i => hKi i κ hκ) (fun i => hCi i h hh B (derivBound_of_order_le (Nat.add_le_add_left (Finset.single_le_sum (f := fun i => (w i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) N) hB))
  rw [Finset.sum_mul]
  simp only [mul_assoc]
  exact this

theorem bd (vE : PartitionOfUnityLeibnizRule) (opb : DerivativeProductNormBound) (lst : ExponentListShiftRules) {γ : ℂ} (hS : IsExponentLoweringOperator γ w k p 𝕜) (L : List CharacterEntry) (A : ℕ) (R : ℝ) (N : ℕ) :
    ∃ (C : ℝ) (N' : ℕ), ∀ M, IsNearExponentList (n + 1) L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) M, ∀ B, PBk N' f B → PBk N (LoweringIterate w k p M A f) (C * B) := by
  induction A generalizing N with
  | zero => exact ⟨1, N, fun M _ f _ B hB => by rw [one_mul]; exact hB⟩
  | succ A ih =>
    obtain ⟨C1, h1⟩ := exists_derivBound_shiftOperator (𝕜 := 𝕜) w k p vE opb N (kap 𝕜 n (sh1 L n (-((A + 1 : ℕ) : ℤ) • tau 𝕜))) R
    obtain ⟨C', N', h⟩ := ih (N + ∑ i, (w i).length)
    refine ⟨C1 * C', N', fun M hM f hf B hB => ?_⟩
    rw [Sit_succ, mul_assoc]
    exact h1 _ (kap_near lst hM _) _ (mem w k p lst hS M A hf).1 _ (h M hM f hf B hB)

theorem hs_zero (hs : JacquetFunctionals.St_hs) {F : ℂ → GL (Fin n) 𝕜 → ℂ} (hF : HS F) : HS (fun _ : ℂ => (0 : GL (Fin n) 𝕜 → ℂ)) := by
  have := (hs 𝕜 n F F (fun _ => -1) hF hF (differentiable_const _)).1
  simpa using this

theorem holomorphicSection_holomorphicFieldWord (hs : JacquetFunctionals.St_hs) {F : ℂ → GL (Fin n) 𝕜 → ℂ} (hF : HS F) (u : List (Fin n × Fin n)) : HS fun s => holomorphicFieldWord u (F s) := by
  induction u with
  | nil => exact hF
  | cons q u ih => exact (hs 𝕜 n _ _ (fun _ => 0) ih ih (differentiable_const _)).2.2.1 q.1 q.2

theorem hs_sum (hs : JacquetFunctionals.St_hs) {κ : Type} (S : Finset κ) (a : κ → ℂ → ℂ) (H : κ → ℂ → GL (Fin n) 𝕜 → ℂ) (ha : ∀ i, Differentiable ℂ (a i)) (hH : ∀ i, HS (H i))
    (h0 : HS (fun _ : ℂ => (0 : GL (Fin n) 𝕜 → ℂ))) : HS fun s => ∑ i ∈ S, a i s • H i s := by
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hs 𝕜 n _ _ _ (hH i) ih (ha i)).1

theorem kap_diff (lst : ExponentListShiftRules) (L : List CharacterEntry) (v : Fin (n + 1) → ℂ) (e : CharacterEntry) : Differentiable ℂ fun s : ℂ => kap 𝕜 n (sh1 (auxiliaryItem₄ L (s • v)) n e) := by
  have : ∀ s : ℂ, kap 𝕜 n (sh1 (auxiliaryItem₄ L (s • v)) n e) = rA 𝕜 (((L.getD n 0).1, (L.getD n 0).2 + s * v (Fin.last n)) + e) - n / 2 := fun s => by
    have h := (lst (n + 1) L (s • v) 0 0 0).2.1 (Fin.last n)
    rw [Fin.val_last] at h
    rw [kap_sh lst, h]; rfl
  simp only [this]
  unfold rA
  simp only [Prod.fst_add, Prod.snd_add]
  fun_prop

theorem hol (vE : PartitionOfUnityLeibnizRule) (hs : JacquetFunctionals.St_hs) (lst : ExponentListShiftRules) (L : List CharacterEntry) (A : ℕ) (v : Fin (n + 1) → ℂ) (F : ℂ → GL (Fin (n + 1)) 𝕜 → ℂ) (hF : HS F) :
    HS fun s => LoweringIterate w k p (auxiliaryItem₄ L (s • v)) A (F s) := by
  induction A with
  | zero => exact hF
  | succ A ih =>
    simp only [Sit_succ, PolynomialDifferentialOperatorSum]
    refine hs_sum hs Finset.univ (fun i s => (p i).eval (kap 𝕜 n (sh1 (auxiliaryItem₄ L (s • v)) n (-((A + 1 : ℕ) : ℤ) • tau 𝕜))))
      (fun i s => holomorphicFieldWord (w i) fun g => ub (k i) g * LoweringIterate w k p (auxiliaryItem₄ L (s • v)) A (F s) g) (fun i => (p i).differentiable.comp (kap_diff lst L v _))
      (fun i => holomorphicSection_holomorphicFieldWord hs ?_ _) (hs_zero hs hF)
    exact (hs 𝕜 (n + 1) _ _ (fun _ => 0) ih ih (differentiable_const _)).2.2.2.2 (ub (k i)) ((vE 𝕜 n _ (hF.2 0)).1 (k i)).2

theorem main : St_k1 → InducedSpaceStability → PartitionOfUnityLeibnizRule → DerivativeProductNormBound → JacquetFunctionals.St_hs → ExponentListShiftRules → LoweringOperatorIterate := by
  intro _ _ vE opb hs lst 𝕜 _ n γ ι _ w k p hS L A
  exact ⟨fun f hf => mem w k p lst hS L A hf, fun f f' hf hf' a => lin w k p vE lst hS L A hf hf' a, fun R N => bd w k p vE opb lst hS L A R N,
    fun v F hF _ => hol w k p vE hs lst L A v F hF⟩

end GeneralLinearForms.Proofs₂.JacquetIteratedShift
