import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.PositiveIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.AnalyticContinuation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectorLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral

theorem up_rfl {R : Type} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : up le_rfl g = g := by
  have hinc : inc R n n = 1 := by
    ext a b
    simp [inc, one_apply, Fin.ext_iff]
  apply Units.ext
  show (1 + inc R n n * ((g : Matrix (Fin n) (Fin n) R) - 1) * (inc R n n)ᵀ : Matrix (Fin n) (Fin n) R) = g
  rw [hinc]
  simp

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem archZetaIntegrand_conj_eq_squareNormIntegrand (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ) :
    (fun g => archZetaIntegrand (le_refl n) W (fun g => conj (W g)) (x : ℂ) g * ((Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ)) = SquareNormIntegrand W Φ x := by
  funext g
  unfold archZetaIntegrand SquareNormIntegrand
  rw [up_rfl, sub_self, zero_div, sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

theorem norm_addChar_eq_one (z : 𝕜) : ‖ek z‖ = 1 := by
  unfold ek
  rw [Complex.norm_exp]
  simp

theorem aa_eq_bb_zero (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) : aa W Φ = bb W Φ 0 := by
  funext q; simp [bb]

theorem measurable_el [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (el : GL (Fin n) 𝕜 × (Fin n → 𝕜) → ℝ) :=
  Real.measurable_log.comp (local_modulus_continuous.measurable.comp (Units.continuous_val.matrix_det.measurable.comp measurable_tk))

theorem core1 (hcj : ConjugateVectorFactored) (hrs : RankinSelbergForFactoredVectors) (hself : RankinSelbergIntegrals.St_self) (hlog : RankinSelbergIntegrals.St_log) (hlan : LandauLemmaForIntegrals) (hdy : DyadicLastRowWeightComparison)
    (hunA : FactoredVectorUnramifiedParameters) (hunC : St_unC) (hunQ : WhittakerSquareIntegralPositive) (hunB : SmoothAnnulusBumpExists)
    (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (hμ : IsSelfDualMeasure μ) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜))
    (v : AdelicBoundedContinuous k n) (κ : G k n → ℂ) (W : ι → GL (Fin n) 𝕜 → ℂ) (hν : NuK ν) (hv : FV A 1 v κ W) (hne : ∀ i, ∃ g, W i g ≠ 0) :
    ∀ i, ArchimedeanWhittaker.IsWeightedSquareIntegrable μ ν (W i) := by
  have := hμ.1
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨v', -, hv', hSat'⟩ := hcj k 𝕜 ι A n 1 v κ W hv
  obtain ⟨hCl, S, a, hUn, hSat, hCusp⟩ := hunA k 𝕜 ι A n 1 v κ W hv
  obtain ⟨hCl', -⟩ := hunA k 𝕜 ι A n (-1) v' _ _ hv'
  obtain ⟨Φ, Φd, Φs, Φz, Φ0, Φ1⟩ := hunB 𝕜 n
  have Φc : Continuous Φ := Φd.continuous
  have wt1 : ∀ i, IsWhittakerTypeWithGauges (1 : 𝕜) (W i) := fun i => by simpa using hv.wt i
  have wt2 : ∀ i, IsWhittakerTypeWithGauges (-1 : 𝕜) (fun g => conj (W i g)) := fun i => by simpa using hv'.wt i
  have hWc : ∀ i, Continuous (W i) := fun i => (wt1 i).1
  obtain ⟨H, u, σ, hH, hRS⟩ := hrs k 𝕜 ι A μ hμ ⟨n, hv.pos, v, hv.cusp⟩ ⟨n, hv'.pos, v', hv'.cusp⟩ le_rfl ν S a (cj a) v v' κ _ W _
    (fun _ y => ((Φ y : ℝ) : ℂ)) hν hUn hCl hCl' hSat (fun w hw => hSat' w _ (hSat w hw)) hv.sm hv'.sm hv.fct hv'.fct
    (fun i => ⟨wt1 i, wt2 i⟩)
    (fun i => Or.inr ⟨rfl, Complex.ofRealCLM.contDiff.comp Φd, Φs.comp_left Complex.ofReal_zero, by simp [Φz]⟩)
  obtain ⟨hsum, H₀, hH₀, hH₀1, hprod⟩ := hself k S a hCusp
  have hΛ : IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (cj a w))) (fun s => H₀ s / (s - 1)) :=
    fun s hs => hprod s (by linarith)
  have hH₀x : ∀ x : ℝ, 1 < x → H₀ x ≠ 0 := by
    intro x hx h0
    have hs := hsum ((1 + x) / 2) (by linarith)
    have hp := ((hlog k S (fun w => ten (a w) (cj a w))).2 ((1 + x) / 2) hs).2.2 (x : ℂ) (by simp; linarith)
    have hq := hprod (x : ℂ) (by simpa using hx)
    have := hq.unique hp
    rw [h0, zero_div] at this
    exact Complex.exp_ne_zero _ this.symm
  have hpos : ∀ (x : ℝ) i, 0 < ∫⁻ q : GL (Fin n) 𝕜 × (Fin n → 𝕜), ‖inI (SquareNormIntegrand (W i) Φ x) q.1 q.2‖ₑ
      ∂(ν.prod (Measure.pi fun _ => μ)) := fun x i =>
    hunQ 𝕜 μ hμ.1 n ν hν (W i) Φ x hv.pos (hWc i)
      (fun y g hy => by rw [(wt1 i).2.1 y g hy, norm_mul, norm_addChar_eq_one, one_mul])
      (hunC k 𝕜 ι A n 1 v κ W hv hne i) (hne i) Φc Φ1 Φ0
  have hini : ∀ x : ℝ, σ < x → ∀ i, INi μ ν (SquareNormIntegrand (W i) Φ x) := by
    intro x hx i
    have h1 := (hRS _ hΛ (x : ℂ) (by simpa using hx)).1 i
    rw [← archZetaIntegrand_conj_eq_squareNormIntegrand]
    exact h1
  have hZ : ∀ x : ℝ, σ < x → H x = (∏ i, UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand (W i) Φ x)) * (((x : ℂ) - 1 - u * I) * (H₀ x / ((x : ℂ) - 1))) := by
    intro x hx
    have h1 := (hRS _ hΛ (x : ℂ) (by simpa using hx)).2
    have e : ∀ i, zetaWithLastRowTest μ ν (le_refl n) (W i) (fun g => conj (W i g)) (fun y => ((Φ y : ℝ) : ℂ)) (x : ℂ)
        = UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand (W i) Φ x) := fun i => by unfold zetaWithLastRowTest; rw [archZetaIntegrand_conj_eq_squareNormIntegrand]
    have h2 : ∏ i, zetaWithLastRowTest μ ν (le_refl n) (W i) (fun g => conj (W i g)) (fun y => ((Φ y : ℝ) : ℂ)) (x : ℂ)
        = ∏ i, UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand (W i) Φ x) := Finset.prod_congr rfl fun i _ => e i
    have h3 : ∏ i, UnipotentQuotientIntegral₄ μ ν (SquareNormIntegrand (W i) Φ x) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => L5 μ ν (W i) Φ x Φ0 (hini x hx i) (hpos x i)
    rw [← h2] at h3 ⊢
    exact h1 h3
  obtain ⟨ε, g, hε0, hε1, hg, hgZ⟩ := exists_analytic_continuation_past_one H H₀ hH hH₀ hH₀1 hH₀x u σ _ hZ
  have hL := hlan (ι → GL (Fin n) 𝕜 × (Fin n → 𝕜)) (Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ))
    (fun p => ∏ i, aa (W i) Φ (p i)) (fun p => ∑ i, el (p i)) g (1 - ε) (max σ 1)
    (Finset.measurable_prod _ fun i _ => by
      rw [aa_eq_bb_zero]; exact (measurable_bb₃ (hWc i) Φc 0).comp (measurable_pi_apply i))
    (Finset.measurable_sum _ fun i _ => measurable_el.comp (measurable_pi_apply i))
    (fun p => Finset.prod_nonneg fun i _ => by rw [aa_eq_bb_zero]; exact bb_nonneg_of_nonneg Φ0 0 _) hg
    (fun x hx => by
      have hx' : σ < x := lt_of_le_of_lt (le_max_left _ _) hx
      simp only [prod_mul_exp_sum_eq_prod]
      obtain ⟨l1, l2⟩ := L3 μ ν W Φ x (hini x hx')
      exact ⟨l1, by rw [l2]; exact hgZ x hx⟩)
    (1 - ε / 2) (by linarith)
  simp only [prod_mul_exp_sum_eq_prod] at hL
  have hfin := L4 μ ν W Φ (1 - ε / 2) hWc Φc Φ0 hL (hpos _)
  intro i
  obtain ⟨Aexp, hA⟩ := hdy 𝕜 μ hμ.1 n ν hν (W i) Φ (1 - ε / 2) hv.pos (by linarith) (hWc i)
    (hunC k 𝕜 ι A n 1 v κ W hv hne i) Φ1 Φ0 (hfin i)
  refine ⟨ε / 2, by linarith, Aexp, ?_⟩
  have e : (((1 - ε / 2 : ℝ) : ℝ) : ℂ) = 1 - ((ε / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at hA
  exact hA

theorem main : ConjugateVectorFactored → RankinSelbergForFactoredVectors → RankinSelbergIntegrals.St_self → RankinSelbergIntegrals.St_log → LandauLemmaForIntegrals → DyadicLastRowWeightComparison → FactoredVectorUnramifiedParameters → St_unC → WhittakerSquareIntegralPositive → SmoothAnnulusBumpExists → FactorsSquareIntegrability := by
  intro hcj hrs hself hlog hlan hdy hunA hunC hunQ hunB k _ _ _ _ 𝕜 _ _ _ ι _ A μ hμ n ν c v κ W hν hc hv hne
  rcases hc with rfl | rfl
  · exact core1 hcj hrs hself hlog hlan hdy hunA hunC hunQ hunB k 𝕜 ι A μ hμ n ν v κ W hν hv hne
  · obtain ⟨v', -, hv', -⟩ := hcj k 𝕜 ι A n (-1) v κ W hv
    rw [neg_neg] at hv'
    have h1 := core1 hcj hrs hself hlog hlan hdy hunA hunC hunQ hunB k 𝕜 ι A μ hμ n ν v' _ _ hν hv'
      (fun i => by obtain ⟨g, hg⟩ := hne i; exact ⟨g, (map_ne_zero _).2 hg⟩)
    intro i
    obtain ⟨ε, hε, Aexp, hA⟩ := h1 i
    refine ⟨ε, hε, Aexp, ?_⟩
    simpa only [RCLike.norm_conj] using hA

end GeneralLinearForms.Proofs₂.UnfoldedIntegralFactorisation
