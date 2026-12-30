import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def cvR (W κ : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ := GeneralLinearIntegral volume fun x => W (g * x) * κ x
def cJ (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (κ : GL (Fin n) ℝ → ℂ) (Θ : G k n → ℂ) (g : G k n) : ℂ := GeneralLinearIntegral volume fun x => Θ (g * jA A τ x) * κ x
def WCc (c : ℝ) (w : GL (Fin n) ℝ → ℂ) : Prop := IsWhittakerModerateUnderCentre c w ∧ ∃ ω : ℝˣ → ℂ, ∀ z g, w (blockScalarDiagonal n z * g) = ω z * w g
section
variable [IsTotallyReal k] [AdeleTopologyProperties k]
def IsFactorisableAutomorphic (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (M : (Ad k)ˣ) (a : Sys k) (β : (k →+* ℂ) → List CharacterEntry) (κ : G k n → ℂ) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (Θ : G k n → ℂ) : Prop :=
  (∃ r, GodementJacquet.HasModerateGrowthOfOrder r Θ) ∧ IsInvariantRationalUnipotentFromRow n Θ ∧ (∀ z, ∃ c : ℂ, ∀ g, Θ (blockScalarDiagonal n z * g) = c * Θ g) ∧ (∀ u ∉ S, Sat u Θ (a u) ∧ (0 : ℂ) ∉ a u) ∧ (∀ τ, GG volume (jA A τ) (β τ) Θ) ∧ IsModulus₂ S M ∧ Lev Set.univ M Θ ∧ WhittakerFactorsAtInfinity A 1 Θ κ w ∧ κ 1 ≠ 0 ∧
  ∀ τ, WCc 1 (w τ) ∧ GG volume (MonoidHom.id _) (β τ) (w τ)
end

def Dfc (r : ℕ) (κ : GL (Fin n) ℝ → ℂ) : Prop := ∀ N : ℕ, ∃ C : ℝ, ∀ y : GL (Fin n) ℝ, (∀ i j, ‖(y.val - 1) i j‖ ≤ 1 / (2 * n)) →
  IGc volume (fun x => (∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)) * (bn x ^ r : ℝ)) ∧
  ‖GeneralLinearIntegral volume (fun x => ((‖∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * κ ((y ^ j)⁻¹ * x)‖ * bn x ^ r : ℝ) : ℂ))‖ ≤ C * (∑ i, ∑ j, ‖(y.val - 1) i j‖) ^ N
def RealKernelWithBumpAndCutoff : Prop := ∀ (m : ℕ) (c : ℤ) (r : ℕ) (ε : ℝ), c ≠ 0 → 0 < ε → ∃ (b : GL (Fin (m + 1)) ℝ → ℝ) (κ : GL (Fin (m + 1)) ℝ → ℂ) (a : GL (Fin m) ℝ → ℂ),
  Measurable b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ ε) ∧ IGc volume (fun x => (b x : ℂ)) ∧ GeneralLinearIntegral volume (fun x => (b x : ℂ)) = 1 ∧ Measurable κ ∧ IGc volume (fun x => κ x * (bn x ^ r : ℝ)) ∧ Dfc r κ ∧
  Continuous a ∧ a 1 = 1 ∧ (∀ u h, Uni u → a (u * h) = ek ((c : ℝ) * sup 0 u) * a h) ∧ (∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t) ∧
  ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ), Continuous W → (∀ x, ‖W x‖ ≤ C * bn x ^ r) → (∀ u x, Uni u → W (u * x) = ek ((c : ℝ) * sup 0 u) * W x) → ∀ h, GeneralLinearIntegral volume (fun x => W (up m.le_succ h * x) * κ x) = a h * GeneralLinearIntegral volume fun x => W x * b x
def ConvolvedWhittakerFunctionBound : Prop := ∀ (n : ℕ) (c : ℝ) (r : ℕ) (κ W : GL (Fin n) ℝ → ℂ) (C : ℝ), c ≠ 0 → Measurable κ → IGc volume (fun x => κ x * (bn x ^ r : ℝ)) → Dfc r κ → Continuous W → (∀ x, ‖W x‖ ≤ C * bn x ^ r) →
  (∀ u x, Uni u → W (u * x) = ek (c * sup 0 u) * W x) → IsWhittakerTypeWithGauges c (cvR W κ)
def GodementJacquetEquationOfConvolution : Prop := ∀ (n : ℕ) (r : ℕ) (κ W : GL (Fin n) ℝ → ℂ) (C : ℝ) (L : List CharacterEntry), Measurable κ → IGc volume (fun x => κ x * (bn x ^ r : ℝ)) → Continuous W → (∀ x, ‖W x‖ ≤ C * bn x ^ r) →
  GG volume (MonoidHom.id _) L W → GG volume (MonoidHom.id _) L (cvR W κ)
def RealPlaceWhittakerKernels : Prop := ∀ (m : ℕ) (c : ℤ) (r : ℕ) (ε : ℝ), c = 1 ∨ c = -1 → 0 < ε → ∃ (b : GL (Fin (m + 1)) ℝ → ℝ) (κ : GL (Fin (m + 1)) ℝ → ℂ) (a : GL (Fin m) ℝ → ℂ), Measurable b ∧ (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → ∀ i j, ‖(x.val - 1) i j‖ ≤ ε) ∧
  IGc volume (fun x => (b x : ℂ)) ∧ GeneralLinearIntegral volume (fun x => (b x : ℂ)) = 1 ∧ Measurable κ ∧ IGc volume (fun x => κ x * (bn x ^ r : ℝ)) ∧ Cta ε (if c = 1 then a else fun h => conj (a h)) ∧
  ∀ (W : GL (Fin (m + 1)) ℝ → ℂ) (C : ℝ) (ω : ℝˣ → ℂ), Continuous W → (∀ y g, Uni y → W (y * g) = ek ((c : ℝ) * sup 0 y) * W g) → (∀ x, ‖W x‖ ≤ C * bn x ^ r) → (∀ z g, W (blockScalarDiagonal (m + 1) z * g) = ω z * W g) →
    (∀ h, cvR W κ (up m.le_succ h) = a h * GeneralLinearIntegral volume fun x => W x * b x) ∧ WCc c (cvR W κ) ∧
    ∀ L, GG volume (MonoidHom.id _) L W → GG volume (MonoidHom.id _) L (cvR W κ)
def FactorisableWhittakerVectorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) a β (Φ₀ : G k (m + 1) → ℂ), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → S.Nonempty → IsUnramifiedCharacterOff (1 : k) S →
  HasLocalGodementJacquetData A S a β Φ₀ → ∃ M κ w Θ, IsFactorisableAutomorphic (n := m + 1) A S M a β κ w Θ ∧ ∀ τ, w τ 1 ≠ 0
def FactorisableVectorConvolution : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (S : Finset (Pl k)) M a β κ w (Θ : G k n → ℂ), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsFactorisableAutomorphic A S M a β κ w Θ → ∃ r : ℕ,
  (∃ C : ℝ, ∀ τ x, ‖w τ x‖ ≤ C * bn x ^ r) ∧ ∀ τ (κ₁ : GL (Fin n) ℝ → ℂ), Measurable κ₁ → IGc volume (fun x => κ₁ x * (bn x ^ r : ℝ)) → WCc 1 (cvR (w τ) κ₁) → GG volume (MonoidHom.id _) (β τ) (cvR (w τ) κ₁) →
    IsFactorisableAutomorphic A S M a β κ (Function.update w τ (cvR (w τ) κ₁)) (cJ A τ κ₁ Θ) ∧ ∀ x₀ : GL (Fin n) ℝ, IsFactorisableAutomorphic A S M a β κ (Function.update w τ fun g => w τ (g * x₀)) fun g => Θ (g * jA A τ x₀)
def FactorisableVectorForGivenLists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) M a β κ, (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → (∀ τ, (β τ).length = m + 1) →
  (∃ w Θ, IsFactorisableAutomorphic (n := m + 1) A S M a β κ w Θ ∧ ∀ τ, w τ 1 ≠ 0) → TestFamilyConditions (m := m) β {w | ∃ Θ, IsFactorisableAutomorphic A S M a β κ w Θ}
def ExistsCharacterWithNontrivialPowers : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (ε : ℝ) (m : ℕ), 0 < ε → ∃ θ : (u.adicCompletion k)ˣ →* ℂˣ, (∀ x, ‖(θ x : ℂ)‖ = 1) ∧ (∃ ε' : ℝ, 0 < ε' ∧ ∀ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ε' → θ x = 1) ∧
  ∀ i, 0 < i → i ≤ m → ∃ x : (u.adicCompletion k)ˣ, ‖x.val - 1‖ ≤ ε ∧ θ x ^ i ≠ 1
def WhittakerDiagonalLocalInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (ε₀ : ℝ) (C : Set (GL (Fin n) (u.adicCompletion k))), 0 < ε₀ → ε₀ < 1 → IsCompact C → ∃ ε : ℝ, 0 < ε ∧ ∀ (W : GL (Fin n) (u.adicCompletion k) → ℂ) (i : ℕ),
  (∀ y g, Uni y → W (y * g) = psi (algebraMap k _ c * ev u (sup 0 y)) * W g) → (∀ x ∈ KO u n, (∀ a b, ‖(x.val - 1) a b‖ ≤ ε₀) → ∀ g, W (g * x) = W g) → 0 < i → i < n →
  ∀ (t : Fin n → (u.adicCompletion k)ˣ) (x : (u.adicCompletion k)ˣ), (∀ a b : Fin n, a.val + 1 = i → b.val = i → ‖(t a).val‖ ≤ ε * ‖(t b).val‖) → ‖x.val - 1‖ ≤ ε₀ → ∀ g ∈ C, W (dg t * blockScalarDiagonal i x * g) = W (dg t * g)
def UnipotentRadicalInvarianceExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n i : ℕ) (ε₀ : ℝ) (Ξ : G k n → ℂ), 0 < ε₀ → ε₀ < 1 → (∀ (y : Blk n i → u.adicCompletion k) g, Ξ (finitePlaceEmbedding u (uni y) * g) = Ξ g) →
  (∀ x ∈ KO u n, (∀ a b, ‖(x.val - 1) a b‖ ≤ ε₀) → ∀ g, Ξ (g * finitePlaceEmbedding u x) = Ξ g) → ∀ (x : (u.adicCompletion k)ˣ) g, ‖x.val - 1‖ ≤ ε₀ → Ξ (finitePlaceEmbedding u (blockScalarDiagonal i x) * g) = Ξ g
def St_mu : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) (M : (Ad k)ˣ), 2 ≤ m → u₀ ∈ S → IsUnramifiedCharacterOff (1 : k) (S.erase u₀ : Finset (Pl k)) → IsModulus₂ (S.erase u₀ : Finset (Pl k)) M →
  ∃ (μ : G k (m + 1) →₀ ℂ) (δ ϖ₀ : (u₀.adicCompletion k)ˣ), (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧ ‖δ.val‖ * ‖ϖ₀.val‖ = 1 ∧
  (∀ Λ : G k (m + 1) → ℂ, IsPartialWhittakerType 1 S 0 Λ → Lev S M Λ → IsWhittakerTypeWeight S 1 (fun h => act μ Λ (uh (EisensteinSums.cS S h))) ∧ (Λ 1 ≠ 0 → act μ Λ 1 ≠ 0) ∧ IsWhittakerTypeWeight S (-1) (fun h => act μ Λ (wl (m + 1) * transposeInverse₃ (uh (EisensteinSums.cS S h)))) ∧
    HasTypeOnDetOne u₀ δ ϖ₀ (fun h => act μ Λ (uh (EisensteinSums.cS S h))) ∧ HasTypeOnDetOne u₀ δ ϖ₀ fun h => act μ Λ (wl (m + 1) * uh (EisensteinSums.cS S h))) ∧
  ∀ Θ : G k (m + 1) → ℂ, Continuous Θ → IsInvariantRationalUnipotentFromRow (m + 1) Θ → Lev Set.univ M Θ → ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ) ∧ ColumnMeansVanishOn 1 {g | IsUnipotentFromRow m (gv u₀ g)} (act μ Θ ∘ transposeInverse₃)
def St_kap : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (S₀ S : Finset (Pl k)) M a β κ w (Θ : G k n → ℂ), S₀ ⊆ S → IsUnramifiedCharacterOff (1 : k) S₀ → (∀ u ∉ S₀, ∀ z ∈ a u, (q u ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u ^ 2) →
  IsFactorisableAutomorphic A S₀ M a β κ w Θ → (∀ τ, w τ 1 ≠ 0) → ∃ sh, IsSphericalWhittakerOff 1 S a sh ∧ IsPartialWhittakerType 1 S 0 (fun g => κ (EisensteinSums.cS S g)) ∧ Lev S M (fun g => κ (EisensteinSums.cS S g)) ∧ ∀ y x, IsTrivialOffPlaces S y → EisensteinSums.IsTrivialAtInfinityAndOn S x → κ (y * x) = κ y * sh x
def GlobalFunctionalEquationSuccRank : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (Φ : G k (m + 1) → ℂ) (v : G k m → ℂ) u₁, GammaMultiplicativity.Gd u₁ 1 Φ → GammaMultiplicativity.Gd u₁ 1 (Φ ∘ transposeInverse₃) → Continuous v → (∃ C, ∀ h, ‖v h‖ ≤ C) → IsInvariantRationalUnipotentFromRow m v →
  ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re → E s = zt (-1) (fun h => co 1 0 Φ (uh h)) v (s - 1 / 2) ∧ E (1 - s) = zt 1 (fun h => du (co 1 0 Φ) (uh h)) (v ∘ transposeInverse₃) (s - 1 / 2)

end GeneralLinearForms.ArchimedeanConverse
