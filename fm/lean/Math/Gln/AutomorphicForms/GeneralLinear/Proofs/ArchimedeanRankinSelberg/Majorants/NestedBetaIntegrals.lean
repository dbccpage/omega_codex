import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.UnipotentConvergence

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.NestedBetaIntegralMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜]

def T {n : ℕ} (x : Fin n → 𝕜) (j : Fin n) : ℝ := 1 + ∑ k : Fin n, if k ≤ j then ‖x k‖ ^ 2 else 0
def A {n : ℕ} (x : Fin n → 𝕜) : ℝ := 1 + ∑ k : Fin n, ‖x k‖ ^ 2

lemma T_pos {n : ℕ} (x : Fin n → 𝕜) (j : Fin n) : 0 < T x j := by
  have : 0 ≤ ∑ k : Fin n, if k ≤ j then ‖x k‖ ^ 2 else 0 := Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
  unfold T; linarith
lemma A_pos {n : ℕ} (x : Fin n → 𝕜) : 0 < A x := by unfold A; positivity
lemma T_cont {n : ℕ} (j : Fin n) : Continuous fun x : Fin n → 𝕜 => T x j := by
  unfold T
  refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
  split_ifs <;> fun_prop
lemma A_cont {n : ℕ} : Continuous fun x : Fin n → 𝕜 => A x := by unfold A; fun_prop

lemma T_cs {n : ℕ} (x : Fin (n + 1) → 𝕜) (j : Fin n) : T x j.castSucc = T (fun k => x k.castSucc) j := by
  unfold T
  rw [Fin.sum_univ_castSucc]
  simp
lemma A_cs {n : ℕ} (x : Fin (n + 1) → 𝕜) : A x = A (fun k => x k.castSucc) + ‖x (Fin.last n)‖ ^ 2 := by
  unfold A
  rw [Fin.sum_univ_castSucc]; ring
lemma T_last {n : ℕ} (x : Fin (n + 1) → 𝕜) : T x (Fin.last n) = A x := by
  unfold T A
  simp [Fin.le_last]

lemma sub_sum {n : ℕ} (p : Fin n → Prop) {D : DecidablePred p} {F : Fintype {k : Fin n // p k}} (f : Fin n → ℝ) : ∑ k : {k : Fin n // p k}, f k.1 = ∑ k : Fin n, if p k then f k else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

lemma Q (hb : St_beta) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) : ∀ (n : ℕ) (c : Fin n → ℝ) (e : ℝ),
    (∀ j : Fin n, (∑ k : Fin n, if j ≤ k then c k else 0) + e < -((n : ℝ) - j.val) * (dd 𝕜 : ℝ) / 2) →
    Integrable (fun x : Fin n → 𝕜 => (∏ j : Fin n, T x j ^ c j) * A x ^ e) (Measure.pi fun _ => μ) := by
  intro n
  induction n with
  | zero =>
    intro c e _
    have : (fun x : Fin 0 → 𝕜 => (∏ j : Fin 0, T x j ^ c j) * A x ^ e) = fun _ => 1 := by
      funext x; simp [A]
    rw [this, Measure.pi_of_empty]
    exact integrable_const _
  | succ n ih =>
    intro c e h
    set s := c (Fin.last n) + e with hs
    have h1 : s < -(dd 𝕜 : ℝ) / 2 := by
      have := h (Fin.last n)
      rw [Fin.sum_univ_castSucc] at this
      simp [Fin.last_le_iff, Fin.castSucc_ne_last] at this
      rw [hs]; linarith
    obtain ⟨K, hK, hA⟩ := hb 𝕜 μ hμ s h1
    have I := ih (fun j => c j.castSucc) (s + (dd 𝕜 : ℝ) / 2) (fun j => by
      have := h j.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simp [Fin.le_last] at this
      rw [hs]; linarith)
    let P : (Fin n → 𝕜) → ℝ := fun x => ∏ j : Fin n, T x j ^ c j.castSucc
    have hP : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (T_pos x j).le _
    have hPc : Continuous P := continuous_finsetProd _ fun j _ => (T_cont j).rpow_const fun x => Or.inl (T_pos x j).ne'
    let H : 𝕜 × (Fin n → 𝕜) → ℝ := fun p => P p.2 * (A p.2 + ‖p.1‖ ^ 2) ^ s
    have hpos : ∀ p : 𝕜 × (Fin n → 𝕜), 0 < A p.2 + ‖p.1‖ ^ 2 := fun p => by have := A_pos p.2; positivity
    have hHc : Continuous H := (hPc.comp continuous_snd).mul
      (((A_cont.comp continuous_snd).add (by fun_prop)).rpow_const fun p => Or.inl (hpos p).ne')
    have hH : Integrable H (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      rw [integrable_prod_iff' hHc.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun x => (hA _ (A_pos x)).1.const_mul (P x), ?_⟩
      have e1 : (fun x : Fin n → 𝕜 => ∫ y, ‖H (y, x)‖ ∂μ) = fun x => K * (P x * A x ^ (s + (dd 𝕜 : ℝ) / 2)) := by
        funext x
        have : ∀ y : 𝕜, ‖H (y, x)‖ = P x * (A x + ‖y‖ ^ 2) ^ s := fun y =>
          Real.norm_of_nonneg (mul_nonneg (hP x) (Real.rpow_nonneg (hpos (y, x)).le _))
        simp only [this]
        rw [integral_const_mul, (hA _ (A_pos x)).2]; ring
      rw [e1]; exact I.const_mul K
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
    have e2 : (fun x : Fin (n + 1) → 𝕜 => (∏ j : Fin (n + 1), T x j ^ c j) * A x ^ e) = H ∘ MeasurableEquiv.piFinSuccAbove (fun _ => 𝕜) (Fin.last n) := by
      funext x
      show _ = (∏ j : Fin n, T (fun k => x ((Fin.last n).succAbove k)) j ^ c j.castSucc) * (A (fun k => x ((Fin.last n).succAbove k)) + ‖x (Fin.last n)‖ ^ 2) ^ s
      simp only [Fin.succAbove_last]
      rw [Fin.prod_univ_castSucc, T_last, ← A_cs, hs, Real.rpow_add (A_pos x), mul_assoc]
      simp only [T_cs]
    rw [e2]
    exact (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hH

theorem main : St_beta → St_nest := by
  intro hb 𝕜 _ _ _ μ hμ n c h
  have q := Q hb μ hμ n c 0 (fun j => by
    rw [add_zero]; exact (sub_sum (fun k => j ≤ k) c).symm.trans_lt (h j))
  simp only [Real.rpow_zero, mul_one] at q
  have e : (fun x : Fin n → 𝕜 => ∏ j : Fin n, (1 + ∑ k : {k : Fin n // k ≤ j}, ‖x k.1‖ ^ 2) ^ c j) = fun x => ∏ j : Fin n, T x j ^ c j := by
    funext x
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold T
    exact congrArg (fun t => (1 + t) ^ c j) (sub_sum (fun k => k ≤ j) (fun k => ‖x k‖ ^ 2))
  rw [e]; exact q

end GeneralLinearForms.Proofs₂.NestedBetaIntegralMajorant
