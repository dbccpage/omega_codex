import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.RankinSelbergZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.EulerFactorZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros
open GeneralLinearForms.IwahoriForms GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem esymm_card (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem b_nz {φ : G k n → ℂ} (hφ : φ ≠ 0) {u : Pl k} {b : Multiset ℂ} (h : Sat u φ b) : (0 : ℂ) ∉ b := by
  intro h0
  apply hφ
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  funext g
  have e := h.2.2 ϖ hϖ n le_rfl (g * (finitePlaceEmbedding u (blockScalarDiagonal n ϖ))⁻¹)
  rw [GeneralLinearForms.Proofs₂.BandIdentityComparison.hecke_cen u ϖ φ h.2.1, inv_mul_cancel_right] at e
  have : b.esymm n = 0 := by rw [← h.1, esymm_card]; exact Multiset.prod_eq_zero h0
  rw [e, this]; simp

theorem mem_locallyCentreMirabolic_of_mem_subset {S : Finset (Pl k)} {g : G k (n + 1)} (h : g ∈ Y1 S) : g ∈ CentreMirabolicLocus S :=
  ⟨h.1, fun u hu => by rw [h.2 u hu]; exact GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_one⟩

variable [IsTotallyReal k] [AdeleTopologyProperties k]

theorem term (hzt : ConverseTheoremPreliminaries.GaugeDominatedZetaHalfPlane) (hG : WhittakerSummandGaugeDominated) (hX : WhittakerSumExpansion) (he : RankinSelbergEulerProduct₂) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ}
    {F Θ : G k (J + 1 + 1) → ℂ} {aw : G k (J + 1) → ℂ} (W : WeightedWhittakerHypotheses c S a l F Θ aw) (φ : AdelicBoundedContinuous k (J + 1)) (hi : IsInvariantRationalUnipotentFromRow (J + 1) φ)
    (b : Sys k) (Sg : Finset (Pl k)) (L : ℂ → ℂ) (hS : S ⊆ Sg) (g) (hg : g ∈ Y1 S)
    (hu : ∀ u ∉ Sg, gv u g ∈ KO u (J + 1 + 1) ∧ Sat u φ (b u) ∧ (0 : ℂ) ∉ b u)
    (hL : IsEuler Sg (fun w => eulerFactorPolynomial (ten (a w) (b w))) L) (x : ℝ) (hol : Hol x (PartialRankinSelbergIntegral c (RestrictedWhittakerTranslate c F g) φ Sg)) :
    ∃ (Eg : ℂ → ℂ) (σ : ℝ), DifferentiableOn ℂ Eg {s | x < s.re} ∧ ∀ s : ℂ, σ < s.re →
      Integrable (fun y => F (uh y * g) * φ y * exp ((s - 1 / 2) * lnd y)) (qm k (J + 1) (J + 1)) ∧
      ∫ y, F (uh y * g) * φ y * exp ((s - 1 / 2) * lnd y) ∂qm k (J + 1) (J + 1) = Eg s * L s := by
  obtain ⟨hGg, hNE, -⟩ := hG k J c S a l F Θ aw W g (mem_locallyCentreMirabolic_of_mem_subset hg)
  obtain ⟨σ₀, hz⟩ := hzt k (J + 1) c (RestrictedWhittakerTranslate c F g) hGg hNE
  obtain ⟨σ₁, h1⟩ := he k J c S a l F Θ aw φ b Sg L W hi hS g hg hu hL
  obtain ⟨Eg, dE, σ₂, h2⟩ := hol
  have hF : ∀ y, F (uh y * g) = sumOverUnipotentCosets (RestrictedWhittakerTranslate c F g) y := (hX k J c S a l F Θ aw W).1 g (mem_locallyCentreMirabolic_of_mem_subset hg)
  refine ⟨Eg, max (σ₀ + 1 / 2) (max σ₁ σ₂), dE, fun s hs => ?_⟩
  have s0 : σ₀ ≤ (s - 1 / 2).re := by
    have := lt_of_le_of_lt (le_max_left _ _) hs
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  have s1 : σ₁ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
  have s2 : σ₂ < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs
  simp only [hF]
  refine ⟨?_, by rw [(hz _ s0).2 φ hi, h1 s s1, h2 s s2]⟩
  have := (hz _ s0).1.bdd_mul (c := ‖φ‖) φ.continuous.aestronglyMeasurable (Eventually.of_forall fun y => φ.norm_coe_le_norm y)
  refine this.congr (Eventually.of_forall fun y => ?_)
  show φ y * (sumOverUnipotentCosets (RestrictedWhittakerTranslate c F g) y * exp ((s - 1 / 2) * lnd y)) = _
  ring

end GeneralLinearForms.Proofs₂.RankinSelbergHolomorphy
