import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.ZetaCommutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}

theorem aeval_lT_ct_mul_right (D : G k (i + l)) (Q : Polynomial ℂ) (Φ : G k (i + l) → ℂ) (κ g : G k (i + l)) :
    Polynomial.aeval (lT D) Q (ct i Φ) (g * κ) = Polynomial.aeval (lT D) Q (ct i fun h => Φ (h * κ)) g := by
  rw [aeval_apply, aeval_apply]; refine Finset.sum_congr rfl fun q _ => ?_; rw [← mul_assoc, ct_right_translate]

theorem fin_L (hct : ConstantTermModerateGrowth) (𝒜 : Submodule ℂ (G k (i + l) → ℂ)) (hmg : ∀ Φ ∈ 𝒜, ∃ r, HasModerateGrowthOfOrder r Φ)
    (hq : ∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow (i + l) Φ) (D : G k (i + l)) (Q : Polynomial ℂ) {X : Type} (Ks : Set X) (e : X → G k (i + l))
    (hJ : ∀ κ ∈ Ks, ∀ Φ ∈ 𝒜, (fun g => Φ (g * e κ)) ∈ 𝒜) (Φ : 𝒜)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ κ ∈ Ks, F = fun g => Φ.1 (g * e κ)})) :
    FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ κ ∈ Ks, F = fun g => PolynomialConstantTermMap hct 𝒜 hmg hq (lT D) Q Φ (g * e κ)}) := by
  have hle : Submodule.span ℂ {F | ∃ κ ∈ Ks, F = fun g => Φ.1 (g * e κ)} ≤ 𝒜 :=
    Submodule.span_le.2 (by rintro F ⟨κ, hκ, rfl⟩; exact hJ κ hκ Φ.1 Φ.2)
  haveI := hfin
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ((PolynomialConstantTermMap hct 𝒜 hmg hq (lT D) Q).comp (Submodule.inclusion hle)))
    (Submodule.span_le.2 ?_)
  rintro F ⟨κ, hκ, rfl⟩
  refine ⟨⟨_, Submodule.subset_span ⟨κ, hκ, rfl⟩⟩, ?_⟩
  funext g; exact (aeval_lT_ct_mul_right D Q Φ.1 (e κ) g).symm

variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) (Ts : ∀ n, Set (Mx n K → ℂ))

theorem rel_L (hH : AdelicHeightRules k (i + l)) (hct : ConstantTermModerateGrowth) (j : GL (Fin (i + l)) K →* G k (i + l))
    (𝒜 : Submodule ℂ (G k (i + l) → ℂ)) (hmg : ∀ Φ ∈ 𝒜, ∃ r, HasModerateGrowthOfOrder r Φ) (hq : ∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow (i + l) Φ)
    (D : G k (i + l)) (Q : Polynomial ℂ) (ℬ : Submodule ℂ (G k (i + l) → ℂ))
    (hℬ : ∀ Φ : 𝒜, PolynomialConstantTermMap hct 𝒜 hmg hq (lT D) Q Φ ∈ ℬ)
    (hZ : ∀ r, ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ Ψ ∈ Ts (i + l), ∀ Φ, HasModerateGrowthOfOrder r Φ → HasModerateGrowthOfOrder r (LocalGodementJacquetZeta μ j Ψ Φ s) ∧
      ct i (LocalGodementJacquetZeta μ j Ψ Φ s) = LocalGodementJacquetZeta μ j Ψ (ct i Φ) s ∧
      ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder r Φ' → LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s)
    {s₀ : ℂ} {m : ℕ} {h : ℂ → ℂ} (Φ : 𝒜) (hrel : Rel μ Ts j 𝒜 s₀ m h Φ) :
    Rel μ Ts j ℬ s₀ m h (PolynomialConstantTermMap hct 𝒜 hmg hq (lT D) Q Φ) := by
  classical
  obtain ⟨ι, ι', hι, hι', a, Ψ, Φs, t, Φ's, σ, h1, h2, hsum, heq⟩ := hrel
  choose R hRr using fun r => hmg _ (h1 r).2.2
  choose σz hσz using fun r => hZ (R r)
  let L := PolynomialConstantTermMap hct 𝒜 hmg hq (lT D) Q
  refine ⟨ι, ι', hι, hι', a, Ψ, fun r => L ⟨Φs r, (h1 r).2.2⟩, t, fun r => L ⟨Φ's r, (h2 r).2⟩,
    |σ| + ∑ r, |σz r|, fun r => ⟨(h1 r).1, (h1 r).2.1, hℬ _⟩, fun r => ⟨(h2 r).1, hℬ _⟩, ?_, ?_⟩
  · simp_rw [← map_smul, ← map_sum]
    congr 1; apply Subtype.ext; simp only [Submodule.coe_sum, Submodule.coe_smul]; exact hsum
  · intro s hs g
    have hσ : σ < s.re := lt_of_le_of_lt ((le_abs_self σ).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => abs_nonneg _))) hs
    have hσr : ∀ r, σz r < s.re := fun r => lt_of_le_of_lt ((le_abs_self _).trans
      ((Finset.single_le_sum (fun r _ => abs_nonneg (σz r)) (Finset.mem_univ r)).trans
        (le_add_of_nonneg_left (abs_nonneg σ)))) hs
    have hk : ∀ r, LocalGodementJacquetZeta μ j (Ψ r) (L ⟨Φs r, (h1 r).2.2⟩) s =
        Polynomial.aeval (lT D) Q (ct i (LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s)) := fun r => by
      have hz := hσz r s (hσr r) (Ψ r) (h1 r).2.1
      show LocalGodementJacquetZeta μ j (Ψ r) (Polynomial.aeval (lT D) Q (ct i (Φs r))) s = _
      rw [localGodementJacquetZeta_aeval_lT μ hH j (Ψ r) s (fun Φ hΦ => (hz Φ hΦ).2.2) D Q
        (hct k i l (R r) (Φs r) (hRr r) (hq _ (h1 r).2.2)).1, ← (hz (Φs r) (hRr r)).2.1]
    have hZr : ∀ r, (∃ R', HasModerateGrowthOfOrder R' (LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s)) ∧ IsInvariantRationalUnipotentFromRow (i + l) (LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s) := fun r =>
      ⟨⟨R r, (hσz r s (hσr r) (Ψ r) (h1 r).2.1 (Φs r) (hRr r)).1⟩, invQ_localGodementJacquetZeta μ j (Ψ r) s (hq _ (h1 r).2.2)⟩
    have hPr : ∀ r, (∃ R', HasModerateGrowthOfOrder R' (Φ's r)) ∧ IsInvariantRationalUnipotentFromRow (i + l) (Φ's r) := fun r => ⟨hmg _ (h2 r).2, hq _ (h2 r).2⟩
    have hfun : (∑ r, ((s - s₀) ^ m * a r s) • LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s) = ∑ r, (h s * t r s) • Φ's r := by
      funext g'
      have := heq s hσ g'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum] at this
      simpa only [mul_assoc] using this
    calc (s - s₀) ^ m * ∑ r, a r s * LocalGodementJacquetZeta μ j (Ψ r) (L ⟨Φs r, (h1 r).2.2⟩) s g
        = ∑ r, ((s - s₀) ^ m * a r s) * Polynomial.aeval (lT D) Q (ct i (LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s)) g := by
          rw [Finset.mul_sum]; simp only [hk, mul_assoc]
      _ = Polynomial.aeval (lT D) Q (ct i (∑ r, ((s - s₀) ^ m * a r s) • LocalGodementJacquetZeta μ j (Ψ r) (Φs r) s)) g :=
          (sum_eval hct D Q _ _ hZr g).symm
      _ = Polynomial.aeval (lT D) Q (ct i (∑ r, (h s * t r s) • Φ's r)) g := by rw [hfun]
      _ = ∑ r, (h s * t r s) * Polynomial.aeval (lT D) Q (ct i (Φ's r)) g := sum_eval hct D Q _ _ hPr g
      _ = h s * ∑ r, t r s * L ⟨Φ's r, (h2 r).2⟩ g := by rw [Finset.mul_sum]; simp only [mul_assoc]; rfl

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
