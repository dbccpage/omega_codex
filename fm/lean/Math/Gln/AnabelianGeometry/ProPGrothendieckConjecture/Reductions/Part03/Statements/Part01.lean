import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.FrobeniusElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.SolubleQuotients.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.Statement

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.M.T
open NumberField Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter Polynomial
open scoped Pointwise Topology
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K]
def RootsOfUnityAndTwoSubgroup : Subgroup (K ≃ₐ[ℚ] K) := fixingSubgroup _ {z : K | ∃ n, z ^ p ^ n = 1 ∨ z ^ p ^ n = 2}
abbrev AuxiliaryCoefficientType := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])
variable {K}
def IsAdditiveSplitUnramifiedOutside (N : ℕ) {A : Type} [AddCommGroup A] (ψ : (K ≃ₐ[ℚ] K) → A) : Prop := IsLocallyConstant (fun g : RootsOfUnityAndTwoSubgroup p K => ψ g) ∧ (∀ g ∈ RootsOfUnityAndTwoSubgroup p K, ∀ h ∈ RootsOfUnityAndTwoSubgroup p K, ψ (g * h) = ψ g + ψ h) ∧
  ∀ w : Ideal (𝓞 K), w.IsMaximal → ∀ g ∈ RootsOfUnityAndTwoSubgroup p K, (p : 𝓞 K) ∈ w ∧ g • w = w ∨ (N : 𝓞 K) ∉ w ∧ g ∈ w.inertia (K ≃ₐ[ℚ] K) → ψ g = 0
def AuxiliaryPrimeCondition₂ : Prop := p ≠ 2 ∧ ¬ p ∣ classNumber (CyclotomicField p ℚ) ∧ orderOf (2 : ZMod (p ^ 2)) = p * (p - 1)
def IsIndexAtPrime (q : ℕ) (w : Ideal (𝓞 K)) (ε : ℕ → 𝓞 K) (m : ℕ) (v : 𝓞 K) (i : ℕ) : Prop := v ^ ((q ^ orderOf (q : ZMod (p ^ m)) - 1) / p ^ m) - ε m ^ i ∈ w
def IsResidueSymbolOf [NumberField K] (m : ℕ) (e u : 𝓞 K) (d : Ideal (𝓞 K) → Multiplicative (ZMod (p ^ m))) : Prop := (∃ k, u ∣ p ^ k) ∧ ∀ P : Ideal (𝓞 K), P.IsMaximal → ((p : 𝓞 K) ∈ P → d P = 1) ∧
  ((p : 𝓞 K) ∉ P → u ^ ((Ideal.absNorm P - 1) / p ^ m) - e ^ (toAdd (d P)).val ∈ P)
end
def ForAllPrimesFieldsAndNaturals (T : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (q : ℕ), AuxiliaryPrimeCondition₂ p → q.Prime → 3 < q → q ≠ p → T p K q
def TT : Prop := ForAllPrimesFieldsAndNaturals fun p _ K _ _ q => RestrictedRamification₂.M.BrumerLogarithmIndependence p → ∀ σ : K ≃ₐ[ℚ] K, (∀ n z, z ^ p ^ n = 1 → σ z = z) → ∃ f : ℤ_[p][X], f ≠ 0 ∧ ∀ ψ : _ → AuxiliaryCoefficientType p, IsAdditiveSplitUnramifiedOutside p (2 * q) ψ → ∀ g ∈ RootsOfUnityAndTwoSubgroup p K, (f.sum fun i c => c • ψ (σ ^ i * g * (σ ^ i)⁻¹)) = 0
def M2 : Prop := ForAllPrimesFieldsAndNaturals fun p _ K _ _ _ => ∀ ψ : _ → AuxiliaryCoefficientType p, IsAdditiveSplitUnramifiedOutside p 2 ψ → ∀ g ∈ RootsOfUnityAndTwoSubgroup p K, ψ g = 0
def DecompositionSurjectiveAllValues : Prop := ForAllPrimesFieldsAndNaturals fun p _ K _ _ _ => ∀ (ε θ : ℕ → K) (w : Ideal (𝓞 K)), FourPuncturedLine.Z.IsCompatiblePrimitiveRootSystem₅ p ε → θ 0 = 2 → (∀ n, θ (n + 1) ^ p = θ n) → w.IsMaximal → (p : 𝓞 K) ∈ w →
  ∀ (a : ℤ_[p]ˣ) (k : ℤ_[p]), ∃ g : K ≃ₐ[ℚ] K, g • w = w ∧ cy p ℚ K g = a ∧ ∀ n, g (θ n) = ε n ^ k.appr n * θ n
def StableFunctionSpaces (r : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Finite B] (s : B → ℤ_[p]) (a t : ℤ_[p]) (E : Submodule ℤ_[p] (B → ℤ_[p] → AuxiliaryCoefficientType p)), a ≠ 0 → (∀ φ ∈ E, (∀ b, IsLocallyConstant (φ b) ∧ ∀ y, ¬ (p ^ r : ℤ_[p]) ∣ y - s b → φ b y = 0) ∧
  (fun b y => φ b (y + p ^ r)) ∈ E ∧ (fun b y => φ b ((1 + p ^ (r + 2) * a) * y)) ∈ E) → (∃ f : ℤ_[p][X], f ≠ 0 ∧ ∀ φ ∈ E, ∀ b y, (f.sum fun i c => c • φ b (y + i * t)) = 0) ∨
    ∃ c ≠ (0 : B → ℤ_[p]), ∀ φ : ℤ_[p] → AuxiliaryCoefficientType p, IsLocallyConstant φ → ∃ ψ ∈ E, ∀ b y, (p ^ r : ℤ_[p]) ∣ y - s b → ψ b y = c b • φ y
def ForAllNumberFieldIntegers (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F], ℕ → 𝓞 F → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (m : ℕ) (e : 𝓞 F), p ≠ 2 → m ≠ 0 → IsPrimitiveRoot e (p ^ m) → T p F m e
def SymbolReciprocity : Prop := ForAllNumberFieldIntegers fun p _ _ _ _ m e => (∀ u k, u ∣ p ^ k → ∃ d, IsResidueSymbolOf p m e u d) ∧ ∀ u v d d', IsResidueSymbolOf p m e u d → IsResidueSymbolOf p m e v d' → IsResidueSymbolOf p m e (u * v) (d * d') ∧ ∀ P, P.IsMaximal → u - v ∈ P → d P = d' P
def FirstReductionStatement₂ : Prop := ForAllNumberFieldIntegers fun p _ F _ _ m e => ∀ u d, IsResidueSymbolOf p m e u d → (∀ (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (ν : 𝓞 F) (b : Ω), ν ≠ 0 → b ^ p ^ m = algebraMap F Ω ν →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ g : Ω ≃ₐ[F] Ω, g • w = w → g b = b) → MeasureValuedCocycles.om d (Ideal.span {ν}) = 1) ∧ ∀ ν μ : 𝓞 F, MeasureValuedCocycles.IsNonzeroCoprimeIdeal p (Ideal.span {ν}) → (p ^ (m + 1) : 𝓞 F) ∣ ν - μ → MeasureValuedCocycles.om d (Ideal.span {ν}) = MeasureValuedCocycles.om d (Ideal.span {μ})
def SymbolLawForOneSub : Prop := ForAllNumberFieldIntegers fun p _ F _ _ m e => ∀ z d d' j, IsOfFinOrder z → IsResidueSymbolOf p m e (1 - z) d → IsResidueSymbolOf p m e z d' → m + 1 ≤ 2 * j → ∀ y ∈ Subring.closure {x : 𝓞 F | IsOfFinOrder x}, MeasureValuedCocycles.om d (Ideal.span {1 + p ^ j * y * (1 - z)}) * MeasureValuedCocycles.om d' (Ideal.span {1 + p ^ j * y * z}) = 1
def SecondReductionStatement : Prop := ForAllNumberFieldIntegers fun p _ F _ _ m e => ∀ d j, IsResidueSymbolOf p m e e d → m + 1 ≤ 2 * j → ∀ y ∈ Subring.closure {x : 𝓞 F | IsOfFinOrder x}, ∃ t : ℤ, Algebra.trace ℤ _ (p ^ j * y) = p ^ m * t ∧ MeasureValuedCocycles.om d (Ideal.span {1 + p ^ j * y}) = ofAdd (t : ZMod (p ^ m))
def OddCharactersStatement : Prop := ∀ (n : ℕ) [NeZero n] (k : Type) [Field k] [CharZero k] (χ : (ZMod n)ˣ →* kˣ) (z : k), IsPrimitiveRoot z n → χ (-1) = -1 → ∑ a, (χ a : k) * (z ^ a.1.val / (1 - z ^ a.1.val)) ≠ 0
def ForAllPrimeIdealData (T : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], ℕ → Ideal (𝓞 K) → (_ _ : ℕ → 𝓞 K) → ℕ → Prop) : Prop := ForAllPrimesFieldsAndNaturals fun p _ K _ _ q => ∀ (w : Ideal (𝓞 K)) (ε ω : ℕ → 𝓞 K) N, w.IsMaximal → (q : 𝓞 K) ∈ w →
  FourPuncturedLine.Z.IsCompatiblePrimitiveRootSystem₅ p (fun n => (ε n : K)) → (∀ n, IsPrimitiveRoot (ω n) N ∧ ω (n + 1) ^ p = ω n) → p.Coprime N → N ∣ q - 1 → T p K q w ε ω N
def IndicesTendToLogarithmForms : Prop := ForAllPrimeIdealData fun p _ K _ _ q w ε ω N => ∀ (ι : K →+* ℂ_[p]) lg, IsPadicLogOnNormOne lg → ∀ᶠ s in atTop, ∀ σ : (ZMod (N * p ^ s))ˣ → K ≃ₐ[ℚ] K, (∀ a z, z ^ (N * p ^ s) = 1 → σ a z = z ^ a.1.val) → ∃ (π : 𝓞 K) (h : ℕ), h ≠ 0 ∧ (∃ k, π ∣ q ^ k) ∧
  (∀ a b, (σ a • π ∈ σ b • w ↔ σ a • π = σ b • π) ∧ (σ a • π = σ b • π ↔ ∃ k : ℕ, a.1 = b.1 * (q : ZMod (N * p ^ s)) ^ k)) ∧ ∀ (b : ℤ_[p]ˣ) (i : ℕ → ℕ), (∀ m, IsIndexAtPrime p q w ε (m + 1) (1 - ω (m + 1) * ε (m + 1) ^ b.1.appr (m + 1)) (i (m + 1))) →
    Tendsto (fun m => (h * i m : ℂ_[p])) atTop (𝓝 (-algebraMap ℚ_[p] _ b.1 * ∑ᶠ a, ι (σ a ((ω s * ε s ^ b.1.appr s :) / (1 - (ω s * ε s ^ b.1.appr s :)))) * lg (ι (σ a π))))
def IndexRelation {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (q : ℕ) (w : Ideal (𝓞 K)) (ε ω : ℕ → 𝓞 K) (r : ℕ) (y : ℤ_[p]) : Prop := ∃ (B : Finset ℤ_[p]ˣ) (c : ℤ_[p]ˣ → ℤ_[p]) (s : ℕ), (∃ a ∈ B, c a ≠ 0) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∀ k : ℕ, (p ^ s : ℤ_[p]) ∣ a - b * q ^ k → a = b) ∧ ∀ (e : ℤ_[p]ˣ) m (i : ℤ_[p]ˣ → ℕ), (∀ a, IsIndexAtPrime p q w ε (m + 1 + r) (1 - ω (m + 1 + r) * ε (m + 1 + r) ^ (e / a).1.appr (m + 1 + r)) (i a)) →
    s ≤ m → (p ^ m : ℤ_[p]) ∣ ∑ᶠ a ∈ {a ∈ (B : Set ℤ_[p]ˣ) | (p ^ r : ℤ_[p]) ∣ e - a * y}, c a * a * i a
def ThirdReductionStatement : Prop := ForAllPrimeIdealData fun p _ _ _ _ q w ε ω N => RestrictedRamification₂.M.BrumerLogarithmIndependence p → ∀ r (y : ℤ_[p]), 2 < N * p ^ r → p ^ r ∣ q - 1 → r = 0 ∨ IsUnit y → ¬ IndexRelation q w ε ω r y
def IndexRelationOfInertiaValues : Prop := ForAllPrimeIdealData fun p _ K _ _ q w ε ω _ => ∀ r m (y : ℤ_[p]) (θ : ℕ → 𝓞 K) (τ : K ≃ₐ[ℚ] K) (ψ : _ → AuxiliaryCoefficientType p) (G : Finset (K ≃ₐ[ℚ] K)) (c i : _ → ℕ), θ 0 = 2 → (∀ n, θ (n + 1) ^ p = θ n ∧ θ n - ω (n + r) * ε (n + r) ^ y.appr (n + r) ∈ w) →
  τ ∈ w.inertia _ → (∀ n (x : K), x ^ p ^ n = q → τ x = ε n * x) → IsAdditiveSplitUnramifiedOutside p (2 * q) ψ → m ≠ 0 → ∀ U, U = fixingSubgroup (K ≃ₐ[ℚ] K) {(ε (m + r) : K), (θ m : K)} → (∀ g ∈ G, ∀ h ∈ G, ∀ u ∈ U, (u * g) • w = h • w → g = h) →
    (∀ u ∈ U, ∀ g ∈ G, ψ (u * g * τ * (u * g)⁻¹) = Submodule.Quotient.mk (c g / p ^ m : ℚ_[p])) → (∀ h, (∀ u ∈ U, ∀ g ∈ G, (u * g) • w ≠ h • w) → ψ (h * τ * h⁻¹) = 0) →
      (∀ g ∈ G, IsIndexAtPrime p q w ε (m + r) (g⁻¹ • (1 - θ m)) (i g)) → p ^ m ∣ ∑ g ∈ G, c g * i g
def OfT : Prop := (DecompositionSurjectiveAllValues → M2) ∧ (StableFunctionSpaces 0 → ∀ r, StableFunctionSpaces r) ∧ (SymbolReciprocity → FirstReductionStatement₂ ∧ (FirstReductionStatement₂ → SymbolLawForOneSub ∧ SecondReductionStatement ∧ (DecompositionSurjectiveAllValues → M2 → IndexRelationOfInertiaValues)) ∧ (SymbolLawForOneSub → SecondReductionStatement → IndicesTendToLogarithmForms)) ∧ (OddCharactersStatement → IndicesTendToLogarithmForms → ThirdReductionStatement) ∧ (DecompositionSurjectiveAllValues → M2 → (∀ r, StableFunctionSpaces r) → IndexRelationOfInertiaValues → ThirdReductionStatement → TT)
end ProPGrothendieck.GrothendieckReductions.M.T
