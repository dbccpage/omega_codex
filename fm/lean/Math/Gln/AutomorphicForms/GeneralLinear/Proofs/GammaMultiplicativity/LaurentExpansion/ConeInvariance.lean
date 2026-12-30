import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet

namespace GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem q_gt (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem nrm_unif (hb : St_bas) (u : Pl k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) : ‖ϖ.val‖ = (q u)⁻¹ := by
  have := (((hb k).nrm u ϖ.val).2.1 1).1 hϖ
  rw [this, _root_.zpow_neg, zpow_one]

theorem diagonal_mem_maximalCompact (hc : St_cmp) (u : Pl k) (δ : Fin n → (u.adicCompletion k)ˣ) (h : ∀ j, ‖(δ j).val‖ = 1) : dg δ ∈ KO u n := by
  rw [(hc k n).ko]
  intro a b
  have h1 : (dg δ : GL (Fin n) (u.adicCompletion k)).val = diagonal fun i => (δ i).val := rfl
  have h2 : (dg δ : GL (Fin n) (u.adicCompletion k)).inv = diagonal fun i => ((δ i)⁻¹ : (u.adicCompletion k)ˣ).val := rfl
  rw [h1, h2, diagonal_apply, diagonal_apply]
  split_ifs
  · rw [Units.val_inv_eq_inv_val, norm_inv, h]; simp
  · simp

theorem step (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (u : Pl k) (c : k)
    {sh : GL (Fin n) (u.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType u c sh) (hS : Sph u sh) (κ y Y x1 : GL (Fin n) (u.adicCompletion k))
    (τ T : Fin n → (u.adicCompletion k)ˣ) (hY : Uni Y) (hx1 : x1 ∈ KO u n) (e : κ * y = Y * dg T * x1)
    (i : ℕ) (x : (u.adicCompletion k)ˣ) (hx : ‖x.val‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) (hC : ‖algebraMap k (u.adicCompletion k) c‖ * ε ≤ 1)
    (h : ∀ a b : Fin n, a.val + 1 = i → b.val = i → ‖(τ a).val * Y.val a b * ((τ b)⁻¹ : (u.adicCompletion k)ˣ).val‖ ≤ ε) :
    sh (blockScalarDiagonal i x * (dg τ * κ) * y) = sh (dg τ * κ * y) := by
  have hd : dg (fun j : Fin n => if j.val < i then x else 1) ∈ KO u n := diagonal_mem_maximalCompact hc u _ fun j => by
    split_ifs
    · exact hx
    · simp
  have l1 : blockScalarDiagonal i x * (dg τ * κ) * y = dg (fun j : Fin n => if j.val < i then x else 1) * dg τ * Y * dg T * x1 := by
    rw [((hm _ n).dg.2.2.1 i x), mul_assoc, mul_assoc, e]; simp only [mul_assoc]
  have l2 : dg τ * κ * y = dg τ * Y * dg T * x1 := by
    rw [mul_assoc, e]; simp only [mul_assoc]
  have hs := psi_close hb hp u c _ _ (le_trans (mul_le_mul_of_nonneg_left (sup_close (hb k) u τ Y i x hx hε h) (norm_nonneg _)) hC)
  rw [l1, l2, hS x1 hx1, hS x1 hx1, move hm, diagonal_mul_mul_diagonal_eq_conj_mul τ T Y]
  rw [hW _ (dg τ * dg T) (unipotent_diagonal_conj₂ τ hY), hW _ (dg τ * dg T * _) (unipotent_diagonal_conj₂ _ hY), hS _ hd, hs]

theorem keyA (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) (u : Pl k) (c : k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ)
    {sh : GL (Fin n) (u.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType u c sh) (hS : Sph u sh) (y : GL (Fin n) (u.adicCompletion k)) :
    ∃ N : ℤ, ∀ (l : Fin n → ℤ) (i : ℕ) (x : (u.adicCompletion k)ˣ), ‖x.val‖ = 1 → (∀ a b : Fin n, a.val + 1 = i → b.val = i → N ≤ l a - l b) →
      ∀ κ ∈ KO u n, sh (blockScalarDiagonal i x * (dg (fun j => ϖ ^ l j) * κ) * y) = sh (dg (fun j => ϖ ^ l j) * κ * y) := by
  have hq := q_gt u
  have w0 : 0 < ‖ϖ.val‖ := by rw [nrm_unif hb u hϖ]; positivity
  have w1 : ‖ϖ.val‖ < 1 := by rw [nrm_unif hb u hϖ]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨C, hC⟩ : ∃ C, C = ‖algebraMap k (u.adicCompletion k) c‖ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = localMatrixSize u y * localMatrixSize u y := ⟨_, rfl⟩
  have B0 : 0 ≤ B := hB ▸ mul_self_nonneg _
  have C0 : 0 ≤ C := hC ▸ norm_nonneg _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (C * B + 1) by positivity) w1
  have hN' : C * (‖ϖ.val‖ ^ N * B) ≤ 1 := by
    have : ‖ϖ.val‖ ^ N * (C * B + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hN
    have h3 : 0 ≤ ‖ϖ.val‖ ^ N := by positivity
    nlinarith
  refine ⟨N, fun l i x hx hl κ hκ => ?_⟩
  obtain ⟨L, ⟨Y, x1, hY, hx1, e⟩, _⟩ := hi k u n ϖ hϖ (κ * y)
  refine step hb hc hp hm u c hW hS κ y Y x1 _ _ hY hx1 e i x hx (ε := ‖ϖ.val‖ ^ N * B) (by positivity) (hC ▸ hN') fun a b ha hb' => ?_
  have hy := norm_unipotent_entry_le_localMatrixSize_sq hb hc hm u κ y Y x1 _ hκ hx1 hY e a b
  rw [← hB] at hy
  have h5 : ‖(ϖ ^ l a : (u.adicCompletion k)ˣ).val‖ * ‖((ϖ ^ l b)⁻¹ : (u.adicCompletion k)ˣ).val‖ ≤ ‖ϖ.val‖ ^ N := by
    rw [← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow, ← zpow_add₀ w0.ne', ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ w0 w1.le (by have := hl a b ha hb'; omega)
  rw [norm_mul, norm_mul]
  calc _ = (‖(ϖ ^ l a : (u.adicCompletion k)ˣ).val‖ * ‖((ϖ ^ l b)⁻¹ : (u.adicCompletion k)ˣ).val‖) * ‖Y.val a b‖ := by ring
    _ ≤ _ := mul_le_mul h5 hy (norm_nonneg _) (by positivity)

theorem keyB (hb : St_bas) (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hi : LocalIwasawaDecomposition₃) (u : Pl k) (c : k) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ)
    {sh : GL (Fin n) (u.adicCompletion k) → ℂ} (hW : IsLocalWhittakerType u c sh) (hS : Sph u sh) (μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ) :
    ∃ N : ℤ, ∀ (l : Fin n → ℤ) (i : ℕ) (x : (u.adicCompletion k)ˣ), ‖x.val‖ = 1 → (∀ a b : Fin n, a.val + 1 = i → b.val = i → N ≤ l a - l b) →
      ∀ κ ∈ KO u n, act μ sh (blockScalarDiagonal i x * (dg (fun j => ϖ ^ l j) * κ)) = act μ sh (dg (fun j => ϖ ^ l j) * κ) := by
  choose N hN using keyA hb hc hp hm hi u c hϖ hW hS
  obtain ⟨M, hM⟩ := (μ.support.image N).exists_le
  refine ⟨M, fun l i x hx hl κ hκ => ?_⟩
  unfold act
  refine Finsupp.sum_congr fun y hy => ?_
  rw [hN y l i x hx (fun a b ha hb' => (hM _ (Finset.mem_image_of_mem N hy)).trans (hl a b ha hb')) κ hκ]

end GeneralLinearForms.Proofs₂.TorusLaurentExpansion
