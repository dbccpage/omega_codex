import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.RamifiedTorusEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LimitFunctionRamified
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries
open GeneralLinearForms.Proofs₂.L_k37 GeneralLinearForms.Proofs₂.GammaLimitFunction
open GeneralLinearForms.Proofs₂.VanishingCaseRamified (localCharacter_inv_ne_zero cx_eq_one_of_near_one cx_inv_varpi_eq_one exists_level_localTwist localTwist_mid det_singleEntryDiagonal unitMean_twl_eq_akX_mul_cx)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k}

theorem pE (hball : St_ball) (hfs : TruncatedOperatorFiniteSum) (hlc : AdicCompletionProperMeasure) (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]
    (ξ η : CharactersOfLevelTrivialAt v ϖ t) (hϖ : Unif v ϖ) (ht0 : t ≠ 0) (i l : ℕ) (h : i + (l + 1) = n)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hMid : Mid (auxiliaryLocalDatum₂ v ξ F)) {P : ℂ[X]} {ρ : ℂ} (hρ : ρ ≠ 0) {Ft' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hL : IsEventualValue P ρ (ak v μ ϖ i (auxiliaryLocalDatum₂ v ξ F)) Ft') {t' : v.adicCompletion k} (t'0 : t' ≠ 0) (hF : HasLevelAlong v (MonoidHom.id _) t' F)
    {ρ₀ : ℝ} (hch : Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ₀) (c : ℤ → ℂ)
    (hser : ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g) x = c e * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g x) :
    ∀ g, ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) x, LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation e (TruncatedTraceCharacter₂ v (l + 1) R)) (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η (UntwistedByDeterminant ξ Ft')) g) x = c e * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η (UntwistedByDeterminant ξ Ft')) g x := by
  have hi : i < n := by omega
  have hF' := pLev hlc hc hm μ ξ hi hMid hρ hL hF
  have M1 : Mid (auxiliaryLocalDatum₂ v η F) := by
    obtain ⟨s, s0, hs⟩ := exists_level_localTwist (hb k) (hc k n) η ht0 t'0 hF
    exact localTwist_mid (hb k) hϖ s0 hs
  have M2 : Mid (auxiliaryLocalDatum₂ v η (UntwistedByDeterminant ξ Ft')) := by
    obtain ⟨s, s0, hs⟩ := exists_level_localTwist (hb k) (hc k n) η ht0 t'0 hF'
    exact localTwist_mid (hb k) hϖ s0 hs
  intro g
  obtain ⟨t₁, ht₁, hl₁⟩ := M1 g
  obtain ⟨t₂, ht₂, hl₂⟩ := M2 g
  obtain ⟨s, hs, le1, le2⟩ : ∃ s : v.adicCompletion k, s ≠ 0 ∧ ‖s‖ ≤ ‖t₁‖ ∧ ‖s‖ ≤ ‖t₂‖ := by
    rcases le_total ‖t₁‖ ‖t₂‖ with h | h
    · exact ⟨t₁, ht₁, le_rfl, h⟩
    · exact ⟨t₂, ht₂, h, le_rfl⟩
  have L1 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g) := lj_La_of_invariant hb hc h _ g s fun κ hκ => hl₁ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans le1⟩
  have L2 : HasLevelAlong v (MonoidHom.id _) s (NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η (UntwistedByDeterminant ξ Ft')) g) := lj_La_of_invariant hb hc h _ g s fun κ hκ => hl₂ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans le2⟩
  filter_upwards [hser g, eventually_gt_atTop 0] with R hR hR0
  intro e x
  have hTs : TruncatedTraceCharacter₂ v (l + 1) R ∈ TsF (v.adicCompletion k) (l + 1) := (hball k v (l + 1) _ ρ₀ 1 R hch norm_one.le hR0).1
  obtain ⟨m, -, hmm⟩ := hfs k v (l + 1) μ s e hs _ hTs
  rw [hmm _ _ _ L2 x]
  have hX : ∀ X, (m.sum fun y a => a * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g (X * y)) = c e * NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g X := fun X => by
    rw [← hR e X, hmm _ _ _ L1 X]; rfl
  have key := tp hlc hc hm μ ξ hi hMid hρ hL (Finset.insertNone m.support)
    (fun o => o.elim (-(c e * dd i x * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h x * g)))) fun y => m y * dd i (x * y) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g)))
    (fun o => o.elim (lo h x * g) fun y => lo h (x * y) * g)
    ⟨0, fun j _ u _ => by
      have h1 := hX (blockScalarDiagonal 1 (ϖ ^ j * u) * x)
      simp only [Finset.sum_insertNone, Option.elim]
      have h2 : ∀ z : GL (Fin (l + 1)) (v.adicCompletion k), NormalizedBlockRestriction v h (auxiliaryLocalDatum₂ v η F) g (blockScalarDiagonal 1 (ϖ ^ j * u) * z) =
          (dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * cx v η.1⁻¹ (ϖ ^ j * u)) * (dd i z * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h z * g)) * F (ai n i (ϖ ^ j * u) * (lo h z * g))) := by
        intro z
        show dd i (blockScalarDiagonal 1 (ϖ ^ j * u) * z) * (F (lo h (blockScalarDiagonal 1 (ϖ ^ j * u) * z) * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (blockScalarDiagonal 1 (ϖ ^ j * u) * z) * g))) = _
        rw [limitFactor_mul, lo_mul, lowerBlock_diagonal_eq_singleEntry, mul_assoc (ai n i (ϖ ^ j * u)), cx_det_ai_mul hm η hi]; ring
      simp only [mul_assoc, h2, Finsupp.sum] at h1
      have hD : dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * cx v η.1⁻¹ (ϖ ^ j * u) ≠ 0 := mul_ne_zero (limitFactor_ne_zero (v := v) i _) (localCharacter_inv_ne_zero η _)
      refine mul_left_cancel₀ hD ?_
      rw [mul_zero, mul_add, Finset.mul_sum]
      have h3 : ∀ y, dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * cx v η.1⁻¹ (ϖ ^ j * u) * (m y * dd i (x * y) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g)) * F (ai n i (ϖ ^ j * u) * (lo h (x * y) * g))) =
          m y * (dd i (blockScalarDiagonal 1 (ϖ ^ j * u) : GL (Fin (l + 1)) (v.adicCompletion k)) * (cx v η.1⁻¹ (ϖ ^ j * u) * (dd i (x * y) * (cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g)) * F (ai n i (ϖ ^ j * u) * (lo h (x * y) * g)))))) := fun y => by ring
      simp only [h3]
      rw [h1]; ring⟩
  simp only [Finset.sum_insertNone, Option.elim] at key
  show (∑ y ∈ m.support, m y * (dd i (x * y) * (UntwistedByDeterminant ξ Ft' (lo h (x * y) * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g))))) = c e * (dd i x * (UntwistedByDeterminant ξ Ft' (lo h x * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h x * g))))
  have h4 : ∀ y, m y * (dd i (x * y) * (UntwistedByDeterminant ξ Ft' (lo h (x * y) * g) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g)))) = m y * dd i (x * y) * cx v η.1⁻¹ (GeneralLinearGroup.det (lo h (x * y) * g)) * UntwistedByDeterminant ξ Ft' (lo h (x * y) * g) := fun y => by ring
  simp only [h4]
  linear_combination key

end GeneralLinearForms.Proofs₂.LimitFunctionRamified
