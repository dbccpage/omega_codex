import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.PieriSequences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_gwY
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.GodementJacquet.SimpleRootNorms

theorem gS2 (hB : ConverseTheoremPreliminaries.St_base) (hsh : SymmetricFunctions.ShintaniFormula₂) (hsim : ConverseTheoremPreliminaries.St_sim) (hpb : ConverseTheoremPreliminaries.PieriSolutionBound) (huq : SymmetricFunctions.PieriFunctionUniqueness) (n : ℕ) :
    ∃ r : ℕ, ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (a : Multiset ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ),
      a.card = n → (∀ z ∈ a, (q v ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q v ^ 2) → GodementJacquet.Sph v a W → IsLocallyGaugeBounded v W r 1 ‖W 1‖ := by
  obtain ⟨c, hc⟩ := hpb n
  refine ⟨2 * c + n, ?_⟩
  intro k _ _ v a W hcard hbnd hS
  obtain ⟨⟨D, hD, hDv⟩, hS3, hK, hS4⟩ := hS
  have B := hB.bas k
  have hps := hB.psi k
  obtain ⟨⟨lp, fp, hlf⟩, -, -⟩ := hsim k
  have hq2 : 2 ≤ q v := by
    obtain ⟨hp, hf, hqe, -⟩ := hlf v
    rw [hqe]
    have h2 : (2 : ℝ) ≤ lp v := by exact_mod_cast hp.two_le
    calc (2 : ℝ) ≤ lp v := h2
      _ ≤ (lp v : ℝ) ^ fp v := le_self_pow₀ (by linarith) hf.ne'
  have hq1 : 1 < q v := by linarith
  have hq0 : 0 < q v := by linarith
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have h0a : (0 : ℂ) ∉ a := fun h => by
    have h1 := (hbnd 0 h).1
    rw [norm_zero] at h1
    have : 0 < (q v ^ 2)⁻¹ := inv_pos.2 (pow_pos hq0 2)
    linarith
  have hpa : a.prod ≠ 0 := Multiset.prod_ne_zero h0a
  obtain ⟨ι, hι, -⟩ := GeneralLinearForms.Proofs₂.MirabolicFactorization.exists_nonUnitalRingHom_jFin_eq_emb v n
  have hp0 : psi (0 : Ad k) = 1 := by
    have := hps.2.2.2.1 0
    rwa [map_zero] at this
  let ψl : AddChar (v.adicCompletion k) ℂ :=
    { toFun := fun x => psi (ev v x)
      map_zero_eq_one' := by rw [← hι, map_zero, hp0]
      map_add_eq_mul' := fun x y => by rw [← hι, map_add, hps.1, hι, hι] }
  have hψ : ∀ x, ψl x = psi (ev v x) := fun _ => rfl
  have hDv0 : pv v D.val ≠ 0 := by
    intro h; rw [h, norm_zero] at hDv; exact zero_ne_one hDv
  have hev : ∀ z, psi (D.val * ev v z) = psi (ev v (pv v D.val * z)) := fun z => by
    rw [GeneralLinearForms.Proofs₂.MirabolicFactorization.ev_mul B]
  have s1 : ∀ x ∈ v.adicCompletionIntegers k, ψl x = 1 := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := (B.nrm v x).1.2 hx
    have h := (hD.2.2 v 1).2 (by simp) ((pv v D.val)⁻¹ * x)
      (by rw [norm_mul, norm_inv, hDv, inv_one, one_mul]; exact hx1)
    rw [one_mul, hev, ← mul_assoc, mul_inv_cancel₀ hDv0, one_mul] at h
    rw [hψ]; exact h
  have s2 : ∃ x ∈ v.adicCompletionIntegers k, ψl (x / ϖ) ≠ 1 := by
    by_contra H
    push Not at H
    have h1 : ‖(ϖ.val)⁻¹‖ ≤ 1 := (hD.2.2 v (ϖ.val)⁻¹).1 fun x hx => by
      rw [hev, show pv v D.val * ((ϖ.val)⁻¹ * x) = (pv v D.val * x) / ϖ.val by ring, ← hψ]
      exact H _ ((B.nrm v _).1.1 (by rw [norm_mul, hDv, one_mul]; exact hx))
    have h2 : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((B.nrm v ϖ.val).2.1 1).1 hϖ
    rw [norm_inv, h2, _root_.zpow_neg_one, inv_inv] at h1
    linarith
  have s3 : ∀ y g, Uni y → W (y * g) = ψl (sup 0 y) * W g := fun y g hy => by
    rw [hψ]; exact hS3 y g hy
  have s4 := hS4 ϖ hϖ
  have hP := hsh k v n ϖ ψl W a hϖ s1 s2 hcard hpa s3 hK s4
  have hs0 : (fun l : Fin n → ℤ => W (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l) 0 = W 1 := by
    have h0 : (dg fun j : Fin n => ϖ ^ (0 : Fin n → ℤ) j) = 1 := by
      rw [← GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_one₃]; congr 1
    have hr : twoRhoPairing (0 : Fin n → ℤ) = 0 := by simp [twoRhoPairing]
    simp only [h0, hr, zpow_zero, mul_one]
  have hbd := norm_pieriSequence_le (Q := q v) (c := 2 * c) huq (fun s hs h0 l => by
    have := hc (q v ^ 2) a s (by nlinarith) hbnd hs h0 l
    rwa [← pow_mul, ← mul_assoc] at this) _ hP
  have hsq : (0 : ℝ) < √(q v) := Real.sqrt_pos.2 hq0
  have hnz : ∀ m : ℤ, ‖(√(q v) : ℂ) ^ m‖ = √(q v) ^ m := fun m => by
    rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hsq.le]
  intro y t o hy ho
  choose l e he ht using fun j => dec B hϖ hq1 (t j)
  have htn : ∀ j, ‖(t j).val‖ = q v ^ (-l j) := fun j => by rw [ht j]; exact norm_uniformiser_zpow_mul B hϖ _ _ (he j)
  have hdt : dg t = dg (fun j => ϖ ^ l j) * dg e := by
    rw [← GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_mul₇]; congr 1; funext j; exact ht j
  have hek : dg e * o ∈ KO v n := (KO v n).mul_mem (GeneralLinearForms.Proofs₂.MirabolicFactorization.diagonalUnits_mem_maximalCompact (hB.cmp k n) v e he) ho
  have hWe : W (y * dg t * o) = ψl (sup 0 y) * W (dg fun j => ϖ ^ l j) := by
    rw [mul_assoc, s3 _ _ hy, hdt, mul_assoc, hK _ hek]
  have hψ1 : ‖ψl (sup 0 y)‖ = 1 := hps.2.1 _
  have hsqc : ((√(q v) : ℂ) ^ twoRhoPairing l) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hsq.ne')
  have hw : ‖W (dg fun j => ϖ ^ l j)‖ ≤ ‖W 1‖ * q v ^ (2 * c * ∑ j, (l j).natAbs) * q v ^ (n * ∑ j, (l j).natAbs) := by
    have h1 : ‖W (dg fun j => ϖ ^ l j) * (√(q v) : ℂ) ^ twoRhoPairing l‖ ≤ ‖W 1‖ * q v ^ (2 * c * ∑ j, (l j).natAbs) :=
      (hbd l).trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖ * q v ^ (2 * c * ∑ j, (l j).natAbs)) hs0))
    rw [norm_mul, hnz] at h1
    have h2 : √(q v) ^ (-twoRhoPairing l) ≤ q v ^ (n * ∑ j, (l j).natAbs) := sq_le hq1.le _ _ (rho_le l)
    have h3 : ‖W (dg fun j => ϖ ^ l j)‖ = ‖W (dg fun j => ϖ ^ l j)‖ * √(q v) ^ twoRhoPairing l * √(q v) ^ (-twoRhoPairing l) := by
      rw [mul_assoc, ← zpow_add₀ hsq.ne', add_neg_cancel, zpow_zero, mul_one]
    rw [h3]
    exact mul_le_mul h1 h2 (zpow_nonneg hsq.le _) (mul_nonneg (norm_nonneg _) (pow_nonneg hq0.le _))
  refine ⟨?_, ?_⟩
  · rw [hWe, norm_mul, hψ1, one_mul, torusHeight_eq_pow_sum_natAbs hq1.le t l htn]
    calc _ ≤ _ := hw
      _ = _ := by rw [mul_assoc, ← pow_add, ← pow_mul]; congr 2; ring
  · intro hne i hi
    have hne' : W (dg fun j => ϖ ^ l j) ≠ 0 := by
      rw [hWe] at hne; exact right_ne_zero_of_mul hne
    have hanti : Antitone l := by
      by_contra hna
      have h0 := hP.zero l hna
      beta_reduce at h0
      exact hne' ((mul_eq_zero.1 h0).resolve_right hsqc)
    rw [norm_simpleRoot_eq_zpow hq0 t l htn i hi]
    apply zpow_le_one_of_nonpos₀ hq1.le
    have : l ⟨i.val + 1, hi⟩ ≤ l i := hanti (by rw [Fin.le_iff_val_le_val]; exact Nat.le_succ _)
    linarith

end GeneralLinearForms.Proofs₂.GammaPoleCount_gwY
