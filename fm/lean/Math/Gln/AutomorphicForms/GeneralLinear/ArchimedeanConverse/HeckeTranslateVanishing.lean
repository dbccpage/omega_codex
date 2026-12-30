import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FourierWhittakerDifference
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def aT (a₁ : G k m → ℂ) (ω : G k (m + 1) → ℂ) (m₀ : G k m →₀ ℂ) (x₀ h : G k m) : ℂ := a₁ (h * x₀) * m₀.sum fun y c => c * ω (uh (h * x₀ * y))
def bT (b₁ : G k m → ℂ) (ω : G k (m + 1) → ℂ) (m₀ : G k m →₀ ℂ) (x₀ h : G k m) : ℂ := b₁ (h * transposeInverse₃ x₀) * m₀.sum fun y c => c * du ω (uh (h * transposeInverse₃ (x₀ * y)))
def ub (b : G k m → ℂ) (W : G k (m + 1) → ℂ) (g : G k (m + 1)) : ℂ := sumOverUnipotentCosets (rs (du fun x => W (x * g)) b) 1
structure Spl (S : Finset (Pl k)) (u u' : Pl k) (a : Sys k) (sh shT ω : G k (m + 1) → ℂ) : Prop where
  hs : IsSphericalWhittakerOff 1 S a sh
  hT : IsSphericalWhittakerOff 1 (insert u (insert u' S)) a shT
  mul : ∀ g, sh g = shT g * ω g
  dep : ∀ g h, gv u g = gv u h → gv u' g = gv u' h → ω g = ω h
structure IsWhittakerWeight (T : Finset (Pl k)) (a : G k m → ℂ) : Prop where
  dep : ∀ g h, (∀ v ∈ T, gv v g = gv v h) → a g = a h
  typ : ∀ y g, Uni y → IsTrivialOffPlaces T y → a (y * g) = psi (sup 0 y) * a g
  lev : ∃ M₁, IsModulus₂ T M₁ ∧ Lev T M₁ a
  row : ∃ C : ℝ, ∀ h, a h ≠ 0 → ∀ v ∈ T, ‖RankinSelbergDefinitions.lastRow₄ (gv v h)‖ ≤ C
def mirabolicTwistedWeight (a : G k m → ℂ) (h₁ : G k m) (b : Fin m → Ad k) (h : G k m) : ℂ := psi (lastEntry (h.val *ᵥ b)) * a (h * h₁)
def Inv (T : Finset (Pl k)) (M : (Ad k)ˣ) (a : G k m → ℂ) (𝒲 : Set (G k (m + 1) → ℂ)) : Prop := ∀ W ∈ 𝒲, ∀ (γ : GL (Fin (m + 1)) k) y, Cong T M (rat γ) → uw a W (rat γ * y) = uw a W y
def FaT [IsTotallyReal k] (R : (k →+* ℂ) → List (ℤ × ℂ)) (shT : G k (m + 1) → ℂ) : Set (G k (m + 1) → ℂ) :=
  {W | ∃ (f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) (y : G k (m + 1)), (∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) ∧ glInfiniteComponent y = 1 ∧ ∀ g, W g = WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) shT (g * y)}

def St_spl : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh : G k (m + 1) → ℂ), IsUnramifiedCharacterOff (1 : k) S → u ∉ S → u' ∉ S → u ≠ u' → IsSphericalWhittakerOff 1 S a sh → ∃ shT ω, Spl S u u' a sh shT ω
def TwoPlaceHeckeOperatorFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) u u' ϖ ϖ' p f f' P d a (sh shT ω : G k (m + 1) → ℂ), 0 < m → IsUnramifiedCharacterOff (1 : k) S → Two (m := m) S u u' ϖ ϖ' p f f' P d → Spl S u u' a sh shT ω → ∃ m₀ : G k m →₀ ℂ,
  (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) ∧ (∀ F : G k m → ℂ, (∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) → (∀ x ∈ KO u' m, ∀ g, F (g * finitePlaceEmbedding u' x) = F g) → ∀ h, oH u u' ϖ ϖ' P F h = m₀.sum fun y c => c * F (h * y)) ∧
  ∃ h₀, IsTrivialOffPlaces {u, u'} h₀ ∧ (m₀.sum fun y c => c * ω (uh (h₀ * y))) ≠ 0
def VanishingTranslateCombination : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh shT ω : G k (m + 1) → ℂ) a₁ b₁ (m₀ : G k m →₀ ℂ) x₀ w, IsUnramifiedCharacterOff (1 : k) S → u ∉ S → u' ∉ S → Spl S u u' a sh shT ω →
  IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) → IsTrivialOffPlaces (insert u (insert u' S)) x₀ → (∀ h, (m₀.sum fun y c => c * DD (WhittakerProduct₂ w sh) a₁ b₁ (h * y)) = 0) →
  ∀ h, uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) = ub (bT b₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h)
def TranslatedWeightAdmissible : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh shT ω : G k (m + 1) → ℂ) a₁ (m₀ : G k m →₀ ℂ) x₀, IsUnramifiedCharacterOff (1 : k) S → u ∉ S → u' ∉ S → u ≠ u' → Spl S u u' a sh shT ω → IsWhittakerTypeWeight S 1 a₁ →
  (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) → IsTrivialOffPlaces (insert u (insert u' S)) x₀ → IsWhittakerWeight (insert u (insert u' S)) (aT a₁ ω m₀ x₀)
def SphericalWhittakerInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (c : ℤ) (S : Finset (Pl k)) a (sh : G k n → ℂ), IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff c S a sh → (∀ κ g, (∀ v ∉ S, gv v κ ∈ KO v n) → sh (g * κ) = sh g) ∧
  ∀ z : (Ad k)ˣ, ∃ e : ℂ, ∀ g, sh (blockScalarDiagonal n z * g) = e * sh g
def WhittakerSeriesConvergence : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) a (sh : G k (m + 1) → ℂ) w a₁, IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → IsWhittakerTypeWeight S 1 a₁ → ∀ g : G k (m + 1),
  ∑' γ : RationalUnipotentCosets k m, ⨆ o ∈ (BoundedEntriesSet₂ 2 : Set (G k (m + 1))), ‖WhittakerProduct₂ w sh (uh (rat γ.out) * g * o) * a₁ (rat γ.out)‖ₑ ≠ ⊤
def WhittakerSeriesTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) a (sh : G k (m + 1) → ℂ) w b₁, IsUnramifiedCharacterOff (1 : k) S → IsSphericalWhittakerOff 1 S a sh → (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) → IsWhittakerTypeWeight S (-1) b₁ →
  (∀ (x : (k →+* ℂ) → GL (Fin (m + 1)) ℝ) τ, IsWhittakerModerateUnderCentre 1 fun g => w τ (g * x τ)) → ∀ g : G k (m + 1), Summable fun γ : RationalUnipotentCosets k m => WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (uh (rat γ.out)) * g) * b₁ (rat γ.out)
def GluingHypothesesOfTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh shT ω : G k (m + 1) → ℂ) a₁ b₁ (m₀ : G k m →₀ ℂ) x₀ (𝒢 : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)), IsUnramifiedCharacterOff (1 : k) S →
  u ∉ S → u' ∉ S → Spl S u u' a sh shT ω → IsWhittakerTypeWeight S 1 a₁ → IsWhittakerTypeWeight S (-1) b₁ → (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) → IsTrivialOffPlaces (insert u (insert u' S)) x₀ →
  (∀ w ∈ 𝒢, (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ) ∧ ∀ z : ℝˣ, ∃ c : ℂ, ∀ g, w τ (blockScalarDiagonal (m + 1) z * g) = c * w τ g) ∧ ∀ x : (k →+* ℂ) → GL (Fin (m + 1)) ℝ, (fun τ g => w τ (g * x τ)) ∈ 𝒢) →
  (∀ w ∈ 𝒢, ∀ h, uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) = ub (bT b₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h)) →
  ∃ M, IsModulus₂ (insert u (insert u' S)) M ∧ (∀ v ∈ insert u (insert u' S), ‖pv v M.val‖ < 1) ∧ ∀ w ∈ 𝒢, GluingInvariances (insert u (insert u' S)) M (uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT)) (ub (bT b₁ ω m₀ x₀) (WhittakerProduct₂ w shT)) ∧
    Continuous (uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT)) ∧ ∀ v ∉ insert u (insert u' S), ∃ l : ℂ, ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) (uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT)) g = l * uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT) g
def St_twT : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (a : G k m → ℂ) u₀ δ ϖ₀ x₀, 2 ≤ m → IsModulus₂ T M → u₀ ∈ T → HasAddCharConductorMaximalIdeal u₀ δ → Unif u₀ ϖ₀ → ‖δ.val‖ * ‖ϖ₀.val‖ = 1 → HasTypeOnDetOne u₀ δ ϖ₀ a →
  gv u₀ x₀ = blockScalarDiagonal 1 ϖ₀ → IsWhittakerWeight T a → IsTrivialOffPlaces T x₀ → ∃ M' : (Ad k)ˣ, IsModulus₂ T M' ∧ (∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) ∧ ∀ W : G k (m + 1) → ℂ, Fam T 1 W → HasNontrivialTranslationFactor T M' (uw (fun h => a (h * x₀)) W)
def MirabolicTranslates : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (T : Finset (Pl k)) (M : (Ad k)ˣ) (a : G k m → ℂ) (𝒲 : Set (G k (m + 1) → ℂ)) (h₁ : G k m) (b : Fin m → Ad k), T.Nonempty → (∀ W ∈ 𝒲, Fam T 1 W) →
  IsWhittakerWeight T a → IsTrivialOffPlaces T h₁ → (∀ i, pinf (b i) = 0 ∧ ∀ v ∉ T, pv v (b i) = 0) → Inv T M a 𝒲 → IsWhittakerWeight T (mirabolicTwistedWeight a h₁ b) ∧ ∃ M', IsModulus₂ T M' ∧ Inv T M' (mirabolicTwistedWeight a h₁ b) 𝒲
def CutoffWeightExists : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S : Finset (Pl k)) u u' a (sh shT ω : G k (m + 1) → ℂ) a₁ (m₀ : G k m →₀ ℂ) h₀, 0 < m → IsUnramifiedCharacterOff (1 : k) S → u ∉ S → u' ∉ S → u ≠ u' → Spl S u u' a sh shT ω → IsWhittakerTypeWeight S 1 a₁ → a₁ 1 ≠ 0 →
  (∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y) → IsTrivialOffPlaces {u, u'} h₀ → (m₀.sum fun y c => c * ω (uh (h₀ * y))) ≠ 0 → ∃ (N : ℕ) (c : Fin N → ℂ) (n : Fin N → G k m) (b : Fin N → Fin m → Ad k) (af : G k m → ℂ), IsWhittakerTypeWeight (insert u (insert u' S)) 1 af ∧ af 1 ≠ 0 ∧
    (∀ j, IsTrivialOffPlaces {u, u'} (n j) ∧ ∀ i, pinf (b j i) = 0 ∧ ∀ v, v ≠ u → v ≠ u' → pv v (b j i) = 0) ∧ ∀ h, af h = ∑ j, c j * mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (n j) (b j) h

end GeneralLinearForms.ArchimedeanConverse
