import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.BlockMatrixRules
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.CharacterMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.CoefficientBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (kl_of kl_inv conj_kl un)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i n : ℕ}

theorem kl_nhd (hB : AdeleComponentProperties k) (t : v.adicCompletion k) (ht : t ≠ 0) : PrincipalCongruenceSubgroup₉ v n t ∈ 𝓝 (1 : GL (Fin n) (v.adicCompletion k)) := by
  have hr : 0 < min 1 ‖t‖ := lt_min one_pos (norm_pos_iff.2 ht)
  have h1 : ∀ a b, ∀ᶠ X : GL (Fin n) (v.adicCompletion k) in 𝓝 1, ‖(X.val - 1) a b‖ < min 1 ‖t‖ := by
    intro a b
    have c : Continuous fun X : GL (Fin n) (v.adicCompletion k) => ‖(X.val - 1) a b‖ :=
      ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
    exact (c.tendsto 1).eventually_lt_const (by simpa using hr)
  have h2 : ∀ a b, ∀ᶠ X : GL (Fin n) (v.adicCompletion k) in 𝓝 1, ‖(X⁻¹.val - 1) a b‖ < min 1 ‖t‖ := by
    intro a b
    have c : Continuous fun X : GL (Fin n) (v.adicCompletion k) => ‖(X⁻¹.val - 1) a b‖ :=
      (((Units.continuous_val.comp continuous_inv).sub continuous_const).matrix_elem a b).norm
    exact (c.tendsto 1).eventually_lt_const (by simpa using hr)
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (h1 a), eventually_all.2 fun a => eventually_all.2 (h2 a)] with X hX hX'
  exact kl_of hB t X _ (min_le_left _ _) (min_le_right _ _) (fun a b => (hX a b).le) (fun a b => (hX' a b).le)

theorem continuous_of_Lj_id (hB : AdeleComponentProperties k) {t : v.adicCompletion k} (ht : t ≠ 0) {F : GL (Fin n) (v.adicCompletion k) → ℂ}
    (h : HasLevelAlong v (MonoidHom.id _) t F) : Continuous F := by
  refine ((IsLocallyConstant.iff_eventually_eq F).2 fun g => ?_).continuous
  have c : Tendsto (fun x : GL (Fin n) (v.adicCompletion k) => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
    have := (continuous_const_mul g⁻¹).tendsto g
    rwa [inv_mul_cancel] at this
  filter_upwards [c (kl_nhd hB t ht)] with x hx
  have := h _ hx g
  simpa using this

theorem chr_cont {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (h : Chr χ ρ) : Continuous χ := by
  refine ((IsLocallyConstant.iff_eventually_eq χ).2 fun x => ?_).continuous
  filter_upwards [Metric.ball_mem_nhds x h.pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, h.add, h.one (y - x) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hy).le), mul_one]

theorem sup_cont : Continuous fun y : GL (Fin n) (v.adicCompletion k) => SymmetricFunctions.sup 0 y := by
  unfold SymmetricFunctions.sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem a b
  · exact continuous_const

theorem continuous_unipotentCharacter₂ {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ) :
    Continuous (psN (n := n) v c) := (chr_cont h).comp sup_cont

theorem unipotentCharacter_mul₂ (hm : St_mat) {c : k} {ρ : ℝ} (h : Chr (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ)
    {y y' : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (hy' : Uni y') : psN v c (y * y') = psN v c y * psN v c y' := by
  unfold psN; rw [(hm _ n).sup 0 y y' hy hy']; exact h.add _ _

theorem unipotentCharacter_ne_zero (c : k) (y : GL (Fin n) (v.adicCompletion k)) : psN v c y ≠ 0 := by
  intro e; have := GeneralLinearForms.Proofs₂.TestFunctionDecay.norm_psi (algebraMap k _ c * ev v (SymmetricFunctions.sup 0 y)); unfold psN at e; rw [e] at this; simp at this

theorem conj_unipotentCharacter_mul_self (c : k) (y : GL (Fin n) (v.adicCompletion k)) : conj (psN v c y) * psN v c y = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold psN; rw [GeneralLinearForms.Proofs₂.TestFunctionDecay.norm_psi]; simp

theorem unipotentCharacter_lowerEmbedding (c : k) (y : GL (Fin i) (v.adicCompletion k)) : psN v c (io y) = psN v c y := by
  unfold psN; rw [superdiagonalSum_lowerEmbedding]

theorem big (hq : 2 ≤ q v) (B : ℝ) : ∃ r₀ : ℤ, 0 ≤ r₀ ∧ ∀ r ≥ r₀, ∀ e : ℤ, 1 ≤ e → B ≤ (q v : ℝ) ^ (r * e) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (by linarith : (1 : ℝ) < q v)
  refine ⟨N, by positivity, fun r hr e he => ?_⟩
  have h0 : (0 : ℤ) ≤ N := by positivity
  have : (N : ℤ) ≤ r * e := hr.le.trans (le_mul_of_one_le_right (h0.trans hr) he)
  calc B ≤ (q v : ℝ) ^ (N : ℤ) := by rw [zpow_natCast]; exact hN.le
    _ ≤ _ := zpow_le_zpow_right₀ (by linarith) this

theorem lowerEmbedding_mem_boundedUnipotent (hq : 2 ≤ q v) {r : ℤ} {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} {J' : Subgroup (GL (Fin i) (v.adicCompletion k))}
    (hJ : IsNr v r J) (hJ' : IsNr v r J') {y : GL (Fin i) (v.adicCompletion k)} (hy : y ∈ J') : io y ∈ J := by
  obtain ⟨h1, h2⟩ := (hJ' y).1 hy
  refine (hJ _).2 ⟨uni_io_of_uni h1, fun a b hab => ?_⟩
  induction b using Fin.cases with
  | zero => simp at hab
  | succ s' =>
    induction a using Fin.cases with
    | zero => rw [io_val_zero_succ, norm_zero]; exact zpow_nonneg (by linarith) _
    | succ s =>
      rw [io_val_succ_succ]
      have := h2 s s' (by simpa using hab)
      have e : ((s'.succ.val : ℤ) - (s.succ.val : ℤ)) = (s'.val : ℤ) - s.val := by simp
      rwa [e]

theorem uni_mem (hq : 2 ≤ q v) {r : ℤ} {J : Subgroup (GL (Fin (i + 1)) (v.adicCompletion k))} (hJ : IsNr v r J) (x : Blk (i + 1) 1 → v.adicCompletion k) :
    uni x ∈ J ↔ ∀ p, ‖x p‖ ≤ (q v : ℝ) ^ (r * (p.1.2.val : ℤ)) := by
  rw [hJ]
  constructor
  · rintro ⟨-, h⟩ p
    have hp : p.1.1 < p.1.2 := by have := p.2.1; have := p.2.2; exact Fin.lt_def.2 (by omega)
    have := h p.1.1 p.1.2 hp
    rw [uni_apply, if_neg hp.ne, zero_add, blk_apply, dif_pos p.2] at this
    have e : (p.1.1.val : ℤ) = 0 := by have := p.2.1; omega
    rwa [e, sub_zero] at this
  · intro h
    refine ⟨uni_uni x, fun a b hab => ?_⟩
    rw [uni_apply, if_neg hab.ne, zero_add, blk_apply]
    split_ifs with hh
    · have := h ⟨(a, b), hh⟩
      have e : (a.val : ℤ) = 0 := by have := hh.1; omega
      rwa [e, sub_zero]
    · rw [norm_zero]; exact zpow_nonneg (by linarith) _

theorem levelsAndContinuity_congruence_aux (hB : AdeleComponentProperties k) {t t' : v.adicCompletion k} {A : ℝ} (hA : 1 ≤ A) (h1 : A * ‖t‖ * A ≤ 1) (h2 : A * ‖t‖ * A ≤ ‖t'‖)
    {κ : GL (Fin i) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v i t) (x : Blk (i + 1) 1 → v.adicCompletion k) (hx : ∀ p, ‖x p‖ ≤ A) :
    (uni x)⁻¹ * io κ * uni x ∈ PrincipalCongruenceSubgroup₉ v (i + 1) t' := by
  have key : ∀ X : GL (Fin i) (v.adicCompletion k), (∀ a b, ‖(X.val - 1) a b‖ ≤ ‖t‖) → ∀ a b, ‖((io X).val - 1) a b‖ ≤ ‖t‖ := by
    intro X hX a b
    rw [Matrix.sub_apply]
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => simp [io_val_zero_zero]
      | succ s' => simp [io_val_zero_succ, (Fin.succ_ne_zero _).symm]
    | succ s =>
      induction b using Fin.cases with
      | zero => simp [io_val_succ_zero, Fin.succ_ne_zero]
      | succ s' =>
        have := hX s s'
        rw [Matrix.sub_apply] at this
        rw [io_val_succ_succ]
        simpa [Matrix.one_apply] using this
  have e : (uni x : GL (Fin (i + 1)) (v.adicCompletion k)) = un (blk x) (blk_mul x x) := Units.ext rfl
  rw [e]
  refine conj_kl hB t' _ _ (io κ) A ‖t‖ hA (norm_nonneg _) (fun a b => ?_) (key κ hκ.2) ?_ h1 h2
  · rw [blk_apply]; split_ifs
    · exact hx _
    · rw [norm_zero]; linarith
  · rw [← lowerEmbedding_inv]; exact key _ (kl_inv hB t κ hκ)

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
