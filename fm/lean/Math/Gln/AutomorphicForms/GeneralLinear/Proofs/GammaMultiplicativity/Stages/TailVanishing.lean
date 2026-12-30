import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Stages.GeometricSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaVanishingCase
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem tail (hser : St_ser) (hf : TruncatedOperatorFiniteSum) (hq : 1 < q v) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (ht : t ≠ 0)
    {Ψ : Mx n (v.adicCompletion k) → ℂ} (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) (hRs : RecurrencesAndSeparation.IsFiniteSumOfRaySeries v ϖ t fun Λ s => LocalGodementJacquetZeta μ (MonoidHom.id _) Ψ Λ s 1) :
    ∃ (N : ℕ) (ν : Fin N → GL (Fin n) (v.adicCompletion k) →₀ ℂ), (∀ i, AveragesToDiagonalUnitFixed v t (ν i)) ∧ ∀ Λ : GL (Fin n) (v.adicCompletion k) → ℂ,
      (∀ y g, Uni y → Λ (y * g) = psi (ev v (sup 0 y)) * Λ g) → HasLevelAlong v (MonoidHom.id _) t Λ → ∀ J : ℕ, (∀ i, ∀ j ≥ J, act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j)) = 0) →
      ∃ e₁ : ℤ, ∀ e > e₁, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) Λ 1 = 0 := by
  obtain ⟨N, m, ν, N', m', ν', σ, hFix, hR⟩ := hRs
  refine ⟨N, ν, hFix, fun Λ hty hlv J hJ => ⟨∑ i, |m i| + J + ∑ i, |m' i|, fun e he => ?_⟩⟩
  have s1 : ∀ i, |m i| ≤ ∑ i, |m i| := fun i => Finset.single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have s2 : ∀ i, |m' i| ≤ ∑ i, |m' i| := fun i => Finset.single_le_sum (f := fun i => |m' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have p1 : 0 ≤ ∑ i, |m i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p2 : 0 ≤ ∑ i, |m' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨S₀, hS₀⟩ := Io_cutD_congr hf μ ht e hΨ 1
  obtain ⟨S, hS⟩ : ∃ S : Finset (GL (Fin n) (v.adicCompletion k)), S = S₀ ∪ Finset.univ.biUnion fun i => (ν i).support.image fun x => blockScalarDiagonal 1 (ϖ ^ (e - m i).toNat) * x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ s ∈ S, ‖Λ s‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have heq : ∀ s ∈ S, tr B Λ s = Λ s := by rw [hB]; exact tr_eq Λ S
  have hlv' := truncation_level B hlv
  have hWT : IsBoundedWhittakerType v (tr B Λ) := ⟨truncation_unipotent_equivariant B hty, B, tr_bd hB0 Λ⟩
  rw [← hS₀ Λ (tr B Λ) hlv hlv' fun s hs => heq s (by rw [hS]; exact Finset.mem_union_left _ hs)]
  obtain ⟨⟨e₀, he₀⟩, hsum⟩ := hser k v n μ _ (MonoidHom.id _) (tr B Λ) t B ht hlv' (tr_bd hB0 Λ) Ψ hΨ
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = exp (((n : ℂ) + 1) / 2 * Real.log (q v)) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by rw [hw]; exact exp_ne_zero _
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((√(q v) : ℝ) : ℂ) ^ (n - 1) := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = max σ (((n : ℝ) + 1) / 2) := ⟨_, rfl⟩
  have hco := coef (fun e => w ^ e * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) (tr B Λ) 1) e₀ (fun e he => by rw [he₀ e he]; simp [LocalMatrixIntegral]) m
    (fun i j => c ^ j * act (ν i) (tr B Λ) (blockScalarDiagonal 1 (ϖ ^ j))) m' (fun i => act (ν' i) (tr B Λ) 1) (min (Real.exp (-σ' * Real.log (q v))) (‖c‖ + 1)⁻¹)
    (lt_min (Real.exp_pos _) (by positivity))
    (fun X _ hXr i => summable_geometric_mul_bounded X c (by
      have h1 : ‖X‖ < (‖c‖ + 1)⁻¹ := lt_of_lt_of_le hXr (min_le_right _ _)
      have h2 : ‖X‖ * (‖c‖ + 1) < 1 := by rwa [lt_inv_comm₀ (by positivity) (by positivity), ← one_div, lt_div_iff₀ (by positivity), mul_comm] at h1 <;> positivity
      nlinarith [norm_nonneg X, norm_nonneg c]) _ _ (fun j => act_bd (ν i) (tr_bd hB0 Λ) (blockScalarDiagonal 1 (ϖ ^ j))))
    (fun X hX hXr => by
      obtain ⟨s, hs1, hs2, hs3⟩ := sX (q v) hq σ' X hX (lt_of_lt_of_le hXr (min_le_left _ _))
      have h1 := hsum s 1 (le_trans (by rw [hσ']; exact le_max_right _ _) hs1.le)
      have h2 := hR (tr B Λ) hWT hlv' s (lt_of_le_of_lt (by rw [hσ']; exact le_max_left _ _) hs1)
      simp only [qs, hs2] at h2
      rw [h2] at h1
      have ef : (fun e : ℤ => X ^ e * (w ^ e * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) (tr B Λ) 1)) =
          fun e : ℤ => exp (-(s - (n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e Ψ) (tr B Λ) 1 := by
        funext e; rw [hs3, ← hw, mul_assoc]
      rw [ef]
      convert h1 using 6 with i _ j
      rw [hc, ← pow_mul, mul_comm (n - 1) j])
  have h3 := hco e
  have t1 : ∑ i, (if m i ≤ e then c ^ (e - m i).toNat * act (ν i) (tr B Λ) (blockScalarDiagonal 1 (ϖ ^ (e - m i).toNat)) else 0) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [act_congr (ν i) _ fun x hx => heq _ (by
      rw [hS]; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩)),
      hJ i _ (by have := s1 i; have := le_abs_self (m i); omega)]
    simp
  have t2 : ∑ i, (if m' i = e then act (ν' i) (tr B Λ) 1 else 0) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [if_neg]; have := s2 i; have := le_abs_self (m' i); omega
  rw [t1, t2, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left (zpow_ne_zero _ hw0)

end GeneralLinearForms.Proofs₂.GammaVanishingCase
