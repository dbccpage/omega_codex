import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet

namespace GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem diagonal_mem_integralGroup_of_norm_one (hc : St_cmp) (hm : St_mat) (u : Pl k) (i : ℕ) {x : (u.adicCompletion k)ˣ} (hx : ‖x.val‖ = 1) : (blockScalarDiagonal i x : GL (Fin m) _) ∈ KO u m := by
  rw [(hm _ m).dg.2.2.1]
  refine diagonal_mem_maximalCompact hc u _ fun j => ?_
  split_ifs
  · exact hx
  · simp

theorem term_zero [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (hm : St_mat) (u : Pl k) (ϖ : (u.adicCompletion k)ˣ) (χ : (Ad k)ˣ →* ℂ)
    (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (W' : GL (Fin m) (u.adicCompletion k) → ℂ) (N C : ℤ)
    (hN : ∀ (l : Fin (m + 1) → ℤ) (i : ℕ) (x : (u.adicCompletion k)ˣ), ‖x.val‖ = 1 → (∀ a b : Fin (m + 1), a.val + 1 = i → b.val = i → N ≤ l a - l b) →
      ∀ κ ∈ KO u (m + 1), W (blockScalarDiagonal i x * (dg (fun j => ϖ ^ l j) * κ)) = W (dg (fun j => ϖ ^ l j) * κ))
    (hN' : ∀ (l : Fin m → ℤ) (i : ℕ) (x : (u.adicCompletion k)ˣ), ‖x.val‖ = 1 → (∀ a b : Fin m, a.val + 1 = i → b.val = i → N ≤ l a - l b) →
      ∀ κ ∈ KO u m, W' (blockScalarDiagonal i x * (dg (fun j => ϖ ^ l j) * κ)) = W' (dg (fun j => ϖ ^ l j) * κ))
    (hC : ∀ (l : Fin (m + 1) → ℤ), ∀ κ ∈ KO u (m + 1), W (dg (fun j => ϖ ^ l j) * κ) ≠ 0 → ∀ i j : Fin (m + 1), i.val + 1 = j.val → -C ≤ l i - l j)
    (hR : Ram u m χ) (l : Fin m → ℤ) (s : ℂ) (hne : mK u (fun κ => lf u W W' (cu χ u) s (dg (fun j => ϖ ^ l j) * κ)) ≠ 0)
    (a b : Fin (m + 1)) (hab : a.val + 1 = b.val) : -C ≤ ex l a - ex l b ∧ ex l a - ex l b < N := by
  constructor
  · by_contra hlt
    refine hne (compactMean_eq_zero hc u fun κ hκ => ?_)
    have : W (up m.le_succ (dg (fun j => ϖ ^ l j) * κ)) = 0 := by
      by_contra h0
      rw [map_mul, upperLeftEmbedding_diagonal_zpow hm] at h0
      exact hlt (hC _ _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ) h0 a b hab)
    unfold lf; rw [this]; simp
  · by_contra hge
    rw [not_lt] at hge
    have hbm : b.val ≤ m := by omega
    obtain ⟨x, hx, hx1⟩ := hR b.val (by omega) hbm
    refine hne (compactMean_eq_zero_of_eigenvalue_ne_one hc u (diagonal_mem_integralGroup_of_norm_one hc hm u b.val hx) hx1 fun κ hκ => ?_)
    have e : dg (fun j => ϖ ^ l j) * (blockScalarDiagonal b.val x * κ) = blockScalarDiagonal b.val x * (dg (fun j => ϖ ^ l j) * κ) := by
      rw [← mul_assoc, diagonal_mul_single_entry_comm hm, mul_assoc]
    have e1 : W (up m.le_succ (blockScalarDiagonal b.val x * (dg (fun j => ϖ ^ l j) * κ))) = W (up m.le_succ (dg (fun j => ϖ ^ l j) * κ)) := by
      rw [map_mul, map_mul, upperLeftEmbedding_partialScalar hm hbm, upperLeftEmbedding_diagonal_zpow hm]
      refine hN (ex l) b.val x hx (fun a' b' ha' hb' => ?_) _ (upperLeftEmbedding_mem_maximalCompact hc hm u hκ)
      have h1 : a' = a := Fin.ext (by omega)
      have h2 : b' = b := Fin.ext hb'
      rw [h1, h2]; exact hge
    have e2 : W' (blockScalarDiagonal b.val x * (dg (fun j => ϖ ^ l j) * κ)) = W' (dg (fun j => ϖ ^ l j) * κ) := by
      refine hN' l b.val x hx (fun a' b' ha' hb' => ?_) _ hκ
      have h1 : ex l a = l a' := by
        have : a.val < m := by omega
        simp only [ex, this, dif_pos]; congr 1; exact Fin.ext (by simp; omega)
      have h2 : ex l b = l b' := by
        have : b.val < m := by omega
        simp only [ex, this, dif_pos]; congr 1; exact Fin.ext (by simp; omega)
      rw [← h1, ← h2]; exact hge
    unfold lf
    have e3 : GeneralLinearGroup.det (blockScalarDiagonal b.val x * (dg (fun j => ϖ ^ l j) * κ)) = x ^ b.val * GeneralLinearGroup.det (dg (fun j => ϖ ^ l j) * κ) := by
      rw [map_mul, det_partialScalar₃ hm hbm]
    rw [e, e1, e2, e3, localCharacter_pow_mul hm, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, hx, one_pow, one_mul]
    ring

theorem differentiable_compactMean [AdeleTopologyProperties k] (hb : St_bas) (hc : St_cmp) (u : Pl k) (W : GL (Fin (m + 1)) (u.adicCompletion k) → ℂ) (W' : GL (Fin m) (u.adicCompletion k) → ℂ)
    (ξ : (u.adicCompletion k)ˣ → ℂ) (g : GL (Fin m) (u.adicCompletion k)) : Differentiable ℂ fun s => mK u (fun κ => lf u W W' ξ s (g * κ)) := by
  have : (fun s => mK u (fun κ => lf u W W' ξ s (g * κ))) = fun s : ℂ =>
      mK u (fun κ => W (up m.le_succ (g * κ)) * W' (g * κ) * ξ (GeneralLinearGroup.det (g * κ))) * (‖(GeneralLinearGroup.det g).val‖ : ℂ) ^ (s - 1 / 2) := by
    funext s
    rw [← compactMean_mul_const]
    refine compactMean_congr hc u fun κ hκ => ?_
    unfold lf
    have e3 : ‖(GeneralLinearGroup.det (g * κ)).val‖ = ‖(GeneralLinearGroup.det g).val‖ := by
      rw [map_mul, Units.val_mul, norm_mul, norm_det_eq_one_of_mem_maximalCompact₆ hb u hκ, mul_one]
    rw [e3]
  rw [this]
  refine (differentiable_const _).mul ((differentiable_id.sub_const _).const_cpow (Or.inl ?_))
  exact_mod_cast norm_ne_zero_iff.2 (Units.ne_zero _)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.LocalIwasawaDecomposition₃ → LocalWhittakerSupport → TranslatesPreserveLocalWhittaker → RamifiedTwistLocalIntegralEntire := by
  intro hb hc hp _ hm _ hi hw ha k _ _ _ u m c ϖ sh sh' χ μ μ' hc0 _ hϖ hW hS hW' hS' _ hR
  obtain ⟨N1, hN1⟩ := keyB hb hc hp hm hi u c hϖ hW hS μ
  obtain ⟨N2, hN2⟩ := keyB hb hc hp hm hi u (-c) hϖ hW' hS' μ'
  have a1 := ha k u (m + 1) c 1 sh μ one_ne_zero
  obtain ⟨t', ht', _, hsm⟩ := a1.2.2 (fun κ hκ _ g => hS κ hκ g)
  obtain ⟨C, hC⟩ := hw k u (m + 1) c ϖ t' (act μ sh) hc0 hϖ ht' (a1.1 hW) hsm
  have tz := term_zero hb hc hm u ϖ χ (act μ sh) (act μ' sh') (max N1 N2) C
    (fun l i x hx hl => hN1 l i x hx fun a b h1 h2 => (le_max_left _ _).trans (hl a b h1 h2))
    (fun l i x hx hl => hN2 l i x hx fun a b h1 h2 => (le_max_right _ _).trans (hl a b h1 h2)) hC hR
  have hf := box_fin m (max |C| |max N1 N2|)
  refine ⟨fun s => ∑ l ∈ hf.toFinset, (q u : ℂ) ^ twoRhoPairing l * mK u fun κ => lf u (act μ sh) (act μ' sh') (cu χ u) s (dg (fun j => ϖ ^ l j) * κ), ?_, fun s => ?_⟩
  · exact Differentiable.fun_sum fun l _ => (differentiable_const _).mul (differentiable_compactMean hb hc u _ _ _ _)
  · unfold LocalTorusSeries
    refine tsum_eq_sum fun l hl => ?_
    by_contra h0
    refine hl (hf.mem_toFinset.2 fun a b hab => ?_)
    obtain ⟨h1, h2⟩ := tz l s (right_ne_zero_of_mul h0) a b hab
    rw [abs_le]
    have h3 := le_abs_self C
    have h4 := le_abs_self (max N1 N2)
    have h5 := le_max_left |C| |max N1 N2|
    have h6 := le_max_right |C| |max N1 N2|
    constructor <;> linarith

end GeneralLinearForms.Proofs₂.TorusLaurentExpansion
