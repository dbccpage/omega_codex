import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.LanglandsLimit
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.H.R
section
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification SymplecticTransfer LocalHarmonicAnalysis.NumberFieldFlath
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
def UnitaryExponentBoundRealPlaces : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n → π.Unitary →
  ∀ w φ, HasRealParameter (jR w) π.1 φ → ∀ a ∈ φ, |a.2| < 1 / 2
def nw {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K) (x : AdelicRowVector K (Fin n)) : ℝ := √(∑ i, ‖(x i).1.1 w‖ ^ 2)
def Off {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K) (x x' : AdelicRowVector K (Fin n)) : Prop :=
  ∀ i, (x i).1.2 = (x' i).1.2 ∧ (∀ v, v ≠ w → (x i).1.1 v = (x' i).1.1 v) ∧ (x i).2 = (x' i).2
def GoodΦ {K : Type} [Field K] [NumberField K] {n : ℕ} (w : AutomorphicRepresentationsGL.RP K) (Φ : AdelicRowVector K (Fin n) → ℂ) : Prop :=
  RapidDecayWithFourier Φ ∧ (∀ x, (Φ x).im = 0 ∧ 0 ≤ (Φ x).re) ∧ FT Φ 0 ≠ 0 ∧
    ∃ (Φw : ℝ → ℝ) (Φ' : AdelicRowVector K (Fin n) → ℝ), Measurable Φw ∧ Measurable Φ' ∧ (∀ r, 0 ≤ Φw r) ∧ (∀ x, 0 ≤ Φ' x) ∧
      (∀ x x', Off w x x' → Φ' x = Φ' x') ∧ ∀ x, Φ x = (Φw (nw w x) * Φ' x : ℝ)
def PsiConv : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : AutomorphicRepresentationsGL.RP K), 0 < n → π.Unitary →
  ∃ Φ : AdelicRowVector K (Fin n) → ℂ, GoodΦ w Φ ∧ ∀ (μ : Measure (G K n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
    ∀ φ, HasProductWhittakerFunction π φ → ∃ ε C : ℝ, 0 < ε ∧ ∀ σ τ : ℝ, 1 < σ → σ ≤ 2 → |τ| ≤ ε →
      ENNReal.ofReal (σ - 1) * ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb K true) 1 φ g‖ₑ ^ 2 * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ * adI g.1 ^ τ) ∂μ
        ≤ ENNReal.ofReal C
def KFiniteMajorantRealPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w : AutomorphicRepresentationsGL.RP K) (f : G K n → ℂ), Continuous f →
  IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) f → ∃ C : ℝ, ∀ g,
    ‖f g‖ ^ 2 ≤ C * ∫ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n, ‖f (g * jR w k.1)‖ ^ 2 ∂LocalHarmonicAnalysis.Lr.hm (LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ n)
def CoefSpan : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : AutomorphicRepresentationsGL.RP K) (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π)
  (h : D.s.re = 0) (A : URep (LocalHarmonicAnalysis.Lr.G ℝ n)) (μ₁ : Measure (G1 K (Fin n))) D₁, 0 < n → π.Unitary → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → LocalHarmonicAnalysis.BoundedIntertwiners A (LocalHarmonicAnalysis.ur (RankinSelbergTheory.WhittakerModels.tE D h)) (jR w) ≠ ⊥ → ∀ u ∈ KFiniteVectorSpace A, ∀ v ∈ KFiniteVectorSpace A,
    ∃ (m : ℕ) (c : Fin m → ℂ) (φ φ' : Fin m → G K n → ℂ), (∀ i, φ i ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} ∧
      φ' i ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} ∧ IsSmoothBoundedCuspidal (φ i) ∧ IsSmoothBoundedCuspidal (φ' i) ∧ IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) (φ i) ∧
      IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) (φ' i)) ∧
    ∀ g, ⟪u, A.ρ g v⟫_ℂ = ∑ i, c i * ∫ x in D₁, φ i (x.1 * jR w g) * conj (φ' i x.1) ∂μ₁
def Up : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : AutomorphicRepresentationsGL.RP K), 0 < n → π.Unitary →
  ∀ (μ₁ : Measure (G1 K (Fin n))) D₁, μ₁.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ →
    ∀ φ φ', φ ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} → φ' ∈ Submodule.span ℂ {φ | HasProductWhittakerFunction π φ} → IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) φ →
      IsRightTranslationFinite ((jR w) '' (UnitaryMaximalCompact ℝ (Fin n) : Set _)) φ' → ∀ j, 0 < j → j < n → ∃ ε C : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖∫ g in D₁, φ (g.1 * jR w (LocalHarmonicAnalysis.Lr.L.at' ℝ n j t)) * conj (φ' g.1) ∂μ₁‖ ≤ C * t ^ (((j : ℝ) * (n - j) - (1 - ε) * j) / 2)
end
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL SymplecticTransfer AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ}
instance : IsProbabilityMeasure (hm (MaximalCompactGL ℝ n)) := isProbabilityMeasure_hm _
instance : (hm (MaximalCompactGL ℝ n)).IsHaarMeasure := hm_isHaarMeasure _
theorem ph_eq_one_of_mem_KK_real (ν : Fin n → ℝ) {k : LocalHarmonicAnalysis.Lr.G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) : ph ν k = 1 := by
  simpa [L.sphericalFunction_one ext] using L.ph_mul_maximalCompact ext ν 1 hk
theorem sph (ν : Fin n → ℝ) (h y : LocalHarmonicAnalysis.Lr.G ℝ n) :
    ∫⁻ k : MaximalCompactGL ℝ n, ENNReal.ofReal (ph ν (h * (k.1 * y))) ∂hm _ =
      ENNReal.ofReal (ph ν h) * ∫⁻ k : MaximalCompactGL ℝ n, ENNReal.ofReal (ph ν (k.1 * y)) ∂hm _ := by
  obtain ⟨b, k0, hk0, hb, rfl⟩ := iwasawa_decomposition₂ h
  set P := ∏ a, ‖(b : Matrix (Fin n) (Fin n) ℝ) a a‖ ^ ((dk ℝ : ℝ) * (ν a + (rhoB n a).re))
  have P0 : 0 ≤ P := Finset.prod_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _
  have e : ∀ k : MaximalCompactGL ℝ n, ph ν (b * k0 * (k.1 * y)) = P * ph ν ((⟨k0, hk0⟩ * k : MaximalCompactGL ℝ n).1 * y) := fun k => by
    rw [mul_assoc, L.ph_blockTriangular_mul ext ν hb]; congr 1; simp only [Subgroup.coe_mul, mul_assoc]
  have e0 : ph ν (b * k0) = P := by rw [L.ph_blockTriangular_mul ext ν hb, ph_eq_one_of_mem_KK_real ν hk0, mul_one]
  simp only [e, ENNReal.ofReal_mul P0, e0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact lintegral_mul_left_eq_self (fun k : MaximalCompactGL ℝ n => ENNReal.ofReal (ph ν (k.1 * y))) ⟨k0, hk0⟩
theorem continuous_ph_real (ν : Fin n → ℝ) : Continuous (ph (𝕜 := ℝ) (n := n) ν) := L.continuous_ph ext ν
theorem sph_int (ν : Fin n → ℝ) (y : LocalHarmonicAnalysis.Lr.G ℝ n) :
    ∫⁻ k : MaximalCompactGL ℝ n, ENNReal.ofReal (ph ν (k.1 * y)) ∂hm _ = ENNReal.ofReal (∫ k : MaximalCompactGL ℝ n, ph ν (k.1 * y) ∂hm _) := by
  have c : Continuous fun k : MaximalCompactGL ℝ n => ph ν (k.1 * y) := (continuous_ph_real ν).comp (continuous_subtype_val.mul continuous_const)
  rw [ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun k => (L.sphericalFunction_pos _ _).le)]
theorem S1_bd {j : ℕ} {e : Fin n → ℝ} (he : Antitone e) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ D : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∫⁻ k : MaximalCompactGL ℝ n, ENNReal.ofReal (ph (-e) (k.1 * L.at' ℝ n j t)) ∂hm _ ≤
      ENNReal.ofReal (D * t ^ ((dk ℝ : ℝ) * ((L.sj j fun a => (rhoB n a).re) - L.sj j e - n * n * ε))) := by
  obtain ⟨c, c0, hc⟩ := big (𝕜 := ℝ) n j Measure.addHaar inferInstance
  obtain ⟨D, hD⟩ := L.upper ext mon gk (μ := Measure.addHaar) (c := c) (fun F hF e => (hc F hF e).2) he e0 e1
  refine ⟨D, fun t t0 t1 => ?_⟩
  rw [sph_int]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hD t t0 t1))
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by simp [ph_eq_one_of_mem_KK_real e k.2])
theorem xi_inv (g : LocalHarmonicAnalysis.Lr.G ℝ n) : ∫ k : MaximalCompactGL ℝ n, ph 0 (k.1 * g) ∂hm _ = ∫ k : MaximalCompactGL ℝ n, ph 0 (k.1 * g⁻¹) ∂hm _ := by
  have c0 := continuous_ph_real (n := n) 0
  have c1 := continuous_ph_real (n := n) (-0)
  have cF : Continuous fun x : LocalHarmonicAnalysis.Lr.G ℝ n => (ph 0 (x * 1) : ℂ) * (ph (-0) (x * g⁻¹) : ℂ) := by fun_prop
  have d : L.InDualPrincipalSeries (fun x : LocalHarmonicAnalysis.Lr.G ℝ n => (ph 0 x : ℂ)) fun x => (ph (-0) x : ℂ) := L.du_ph_ph_neg ext 0
  have h := LocalHarmonicAnalysis.Lr.inv (𝕜 := ℝ) n _ cF (d 1 g⁻¹) g
  simp only [mul_one, neg_zero, mul_inv_cancel_right] at h
  have e1 : ∀ k : MaximalCompactGL ℝ n, (ph 0 (k.1 * g) : ℂ) * (ph 0 k.1 : ℂ) = (ph 0 (k.1 * g) : ℂ) := fun k => by rw [ph_eq_one_of_mem_KK_real 0 k.2]; simp
  have e2 : ∀ k : MaximalCompactGL ℝ n, (ph 0 k.1 : ℂ) * (ph 0 (k.1 * g⁻¹) : ℂ) = (ph 0 (k.1 * g⁻¹) : ℂ) := fun k => by rw [ph_eq_one_of_mem_KK_real 0 k.2]; simp
  simp only [e1, e2, integral_complex_ofReal] at h
  exact_mod_cast h
theorem S2_bd {j : ℕ} {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ D : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∫⁻ k : MaximalCompactGL ℝ n, ENNReal.ofReal (ph 0 (k.1 * (L.at' ℝ n j t)⁻¹)) ∂hm _ ≤
      ENNReal.ofReal (D * t ^ ((dk ℝ : ℝ) * ((L.sj j fun a => (rhoB n a).re) - n * n * ε))) := by
  obtain ⟨D, hD⟩ := S1_bd (n := n) (j := j) (e := 0) (fun _ _ _ => le_rfl) e0 e1
  refine ⟨D, fun t t0 t1 => ?_⟩
  have := hD t t0 t1
  rw [sph_int] at this ⊢
  rw [← xi_inv]
  simpa [L.sj] using this
end RankinSelbergTheory.H.R
