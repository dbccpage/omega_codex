import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical ENNReal
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory RankinSelbergTheory.RealPlaceExponents₃
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_dat {Φ : AdelicRowVector K (Fin n) → ℂ} (sb : RapidDecayWithFourier Φ) {ω : ℝ → Circle} {f f' : G K n → ℂ} (s : IsSmoothBoundedCuspidal f) (s' : IsSmoothBoundedCuspidal f')
    (z : ∀ τ g, f (scA (aI τ) * g) = ω τ * f g) (z' : ∀ τ g, f' (scA (aI τ) * g) = ω τ * f' g) :
    ∃ (U : Subgroup (GF K n)) (L : ℕ), IsOpen (U : Set (GF K n)) ∧ 0 < L ∧ EqualRankIntegral.Dat U L f (star f') Φ 0 := by
  obtain ⟨-, N₁, hN₁, b₁⟩ := sb.1
  obtain ⟨-, N₂, hN₂, b₂⟩ := sb.2
  obtain ⟨U, o, fx⟩ := s.lev
  refine ⟨U, N₁ * N₂, o, Nat.mul_pos hN₁ hN₂, s, fx, (L2.inv K n f' s').2.1, sb, fun k => ?_, rfl, fun τ g => ?_⟩
  · obtain ⟨A₁, a₁⟩ := b₁ k
    obtain ⟨A₂, a₂⟩ := b₂ k
    exact ⟨max A₁ A₂, a₁.mono le_rfl (le_max_left _ _) N₂, by rw [mul_comm]; exact a₂.mono le_rfl (le_max_right _ _) N₁⟩
  · simp only [Pi.star_apply, z τ g, z' τ g, zero_mul, Complex.exp_zero, star_mul', RCLike.star_def]
    rw [mul_mul_mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

theorem square_finite (hn : 0 < n) {μ : Measure (G K n)} {DP} (hμ : μ.IsHaarMeasure) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {Φ : AdelicRowVector K (Fin n) → ℂ} (sb : RapidDecayWithFourier Φ)
    {ω : ℝ → Circle} {f : G K n → ℂ} (s : IsSmoothBoundedCuspidal f) (z : ∀ τ g, f (scA (aI τ) * g) = ω τ * f g) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ g in DP, ‖f g‖ₑ ^ 2 * wΦ Φ σ g ∂μ ≠ ∞ := by
  obtain ⟨U, L, o, L0, d⟩ := exists_dat sb s s z z
  obtain ⟨k, C, h⟩ := D.jl A2.decay K n μ DP U L σ σ hn hμ hP o L0 hσ
  obtain ⟨B, hB⟩ := d.sc.bd k
  obtain ⟨B', hB'⟩ := d.sc'.bd 0
  obtain ⟨A, b1, -⟩ := d.bd k
  have := h f (star f) B B' Φ A 0 d.sc d.fix hB d.sc' hB' b1 d.z0 d.cen σ le_rfl le_rfl
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => ?_)).trans this)
  simp only [wΦ, enorm_mul, Pi.star_apply, RCLike.star_def, enorm_complex_conj, _root_.sq, mul_assoc]

theorem exists_residue (hn : 0 < n) {μ : Measure (G K n)} {DN} {μ₁ : Measure (G1 K (Fin n))} {D₁} (hμ : μ.IsHaarMeasure) (hN : IsRationalFundamentalDomain 0 μ DN)
    (hμ₁ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) : ∃ c : ℂ, c ≠ 0 ∧ ∀ χ (φ φ' : G K n → ℂ) Φ (ω : ℝ → Circle), LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ →
      IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → RapidDecayWithFourier Φ → (∀ τ g, φ (scA (aI τ) * g) = ω τ * φ g) → (∀ τ g, φ' (scA (aI τ) * g) = ω τ * φ' g) →
      (∀ σ : ℝ, 1 < σ → IntegrableOn (fun g => PartialWhittakerCoefficient χ 1 φ g * conj (PartialWhittakerCoefficient χ 1 φ' g) * ρΦ Φ σ g) DN μ) ∧
      Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * ∫ g in DN, PartialWhittakerCoefficient χ 1 φ g * conj (PartialWhittakerCoefficient χ 1 φ' g) * ρΦ Φ σ g ∂μ) (𝓝[>] 1)
        (𝓝 (c * FT Φ 0 * ∫ g in D₁, φ g.1 * conj (φ' g.1) ∂μ₁)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have je := D.je A2.decay
  obtain ⟨DP, hP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨c, c0, hc⟩ := res_ex je hn hμ hP hμ₁ hD
  have n0 : 0 < nd K (Fin n) := archimedeanDimension_pos
  refine ⟨c / nd K (Fin n), by exact_mod_cast (div_pos c0 n0).ne', fun χ φ φ' Φ ω ps s s' sb z z' => ?_⟩
  have Φc := sb.1.1
  have i2 : IsSmoothBoundedCuspidal (star φ') := (L2.inv K n φ' s').2.1
  have chain (σ : ℝ) (hσ : 1 < σ) := (C2.chain K n χ μ DP DN φ (star φ') (wΦ Φ σ) (wΦ Φ σ) (ρΦ Φ σ) hn ps hμ hP hN
    s.cont i2.cont (EqualRankIntegral.pInv_of_SC s) (EqualRankIntegral.pInv_of_SC i2) (Or.inl (C2.mirabolicCuspidal_of_cusp ps s.toCu)) (wΦ_meas Φc σ) (wΦ_meas Φc σ)
    (ρΦ_cont Φc σ).measurable (wΦ_P hn Φ σ) (wΦ_P hn Φ σ) (ρΦ_P hn Φ σ) (wΦ_N hn Φ σ) (wΦ_N hn Φ σ) (ρΦ_N hn Φ σ)
    (fun g => by rw [ρΦ_norm, _root_.sq]) (square_finite hn hμ hP sb s z hσ) (by simpa only [Pi.star_apply, RCLike.star_def, enorm_complex_conj] using square_finite hn hμ hP sb s' z' hσ)).2
  simp only [L2.WK_inv_star_eq_conj _ ps] at chain
  refine ⟨fun σ h => (chain σ h).1, ?_⟩
  obtain ⟨U, L, o, L0, d⟩ := exists_dat sb s s' z z'
  have lim := hc U L φ (star φ') Φ o L0 d
  have ep : pr μ₁ D₁ φ (star φ') = ∫ g in D₁, φ g.1 * conj (φ' g.1) ∂μ₁ := rfl
  have alg (c p f d : ℂ) : c * p * f / d = c / d * f * p := by ring
  rw [RealPlaceExponents₃.Lim, ep, alg] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ h
  have e : EqualRankIntegral₂ μ DP φ (star φ') Φ (σ : ℂ) = ∫ g in DP, φ g * star φ' g * ρΦ Φ σ g ∂μ := rfl
  rw [e, (chain σ h).2]

end ArtinSoluble.X.A12.Norm
