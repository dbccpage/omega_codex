import Gln.ArtinConjecture.SolubleLayers.Lagrangians.LocalisationFormula
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CyclicTateCohomology
open Finset TensorProduct
section Defs
variable {O A A' : Type} [CommRing O] [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']

def nm (n : ℕ) (σ : Module.End O A) : Module.End O A := ∑ i ∈ range n, σ ^ i
def Z0 (σ : Module.End O A) : Submodule O A := LinearMap.ker (σ - 1)
def B0 (n : ℕ) (σ : Module.End O A) : Submodule O A := LinearMap.range (nm n σ)
def NormKernel (n : ℕ) (σ : Module.End O A) : Submodule O A := LinearMap.ker (nm n σ)
def AugmentationImage (σ : Module.End O A) : Submodule O A := LinearMap.range (σ - 1)
def TateZero (n : ℕ) (σ : Module.End O A) : Prop := Z0 σ ≤ B0 n σ ∧ NormKernel n σ ≤ AugmentationImage σ
def Bij (f : A →ₗ[O] A') (Z B : Submodule O A) (Z' B' : Submodule O A') : Prop :=
  (∀ x ∈ Z, f x ∈ Z') ∧ (∀ x ∈ Z, f x ∈ B' ↔ x ∈ B) ∧ ∀ y ∈ Z', ∃ x ∈ Z, y - f x ∈ B'
def TateBij (n : ℕ) (σ : Module.End O A) (σ' : Module.End O A') (f : A →ₗ[O] A') : Prop :=
  f ∘ₗ σ = σ' ∘ₗ f ∧ Bij f (Z0 σ) (B0 n σ) (Z0 σ') (B0 n σ') ∧ Bij f (NormKernel n σ) (AugmentationImage σ) (NormKernel n σ') (AugmentationImage σ')
def cupDegreeNegOne (n : ℕ) (σ : Module.End O A) (σ' : Module.End O A') (a : A) : A' →ₗ[O] A ⊗[O] A' :=
  ∑ j ∈ range n, ∑ i ∈ range j, TensorProduct.mk O A A' ((σ ^ i) a) ∘ₗ (σ' ^ j)

def EvenMark (n : ℕ) (σ : Module.End O A) (a : A) : Prop := a ∈ Z0 σ ∧
  ∀ (A' : Type) [AddCommGroup A'] [Module O A'] (σ' : Module.End O A'), σ' ^ n = 1 →
    TateBij n σ' (map σ σ') (TensorProduct.mk O A A' a)
def OddMark (n : ℕ) (σ : Module.End O A) (a : A) : Prop := a ∈ NormKernel n σ ∧
  ∀ (A' : Type) [AddCommGroup A'] [Module O A'] (σ' : Module.End O A'), σ' ^ n = 1 →
    Bij (TensorProduct.mk O A A' a) (Z0 σ') (B0 n σ') (NormKernel n (map σ σ')) (AugmentationImage (map σ σ')) ∧
    Bij (cupDegreeNegOne n σ σ' a) (NormKernel n σ') (AugmentationImage σ') (Z0 (map σ σ')) (B0 n (map σ σ'))
def IsTateNegligible (n : ℕ) (σ : Module.End O A) : Prop :=
  ∀ (A' : Type) [AddCommGroup A'] [Module O A'] (σ' : Module.End O A'), σ' ^ n = 1 → TateZero n (map σ σ')
def Induced (n : ℕ) (σ : Module.End O A) : Prop := ∃ e : Module.End O A, ∑ i ∈ range n, σ ^ i * e * σ ^ (n - i) = 1
def FreeOn (n : ℕ) (σ : Module.End O A) (a : A) : Prop :=
  a ∈ Z0 σ ∧ NormKernel n σ ≤ AugmentationImage σ ∧ (∀ x ∈ Z0 σ, ∃ c : O, x - c • a ∈ B0 n σ) ∧ ∀ c : O, c • a ∈ B0 n σ ↔ (n : O) ∣ c
end Defs

def MarkMul : Prop := ∀ (O A A' : Type) [CommRing O] [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A'] (n : ℕ)
  (σ : Module.End O A) (σ' : Module.End O A') (a : A) (a' : A'), 0 < n → σ ^ n = 1 → σ' ^ n = 1 →
  (EvenMark n σ a → EvenMark n σ' a' → EvenMark n (map σ σ') (a ⊗ₜ a')) ∧
  (EvenMark n σ a → OddMark n σ' a' → OddMark n (map σ σ') (a ⊗ₜ a')) ∧
  (OddMark n σ a → EvenMark n σ' a' → OddMark n (map σ σ') (a ⊗ₜ a')) ∧
  (OddMark n σ a → OddMark n σ' a' → EvenMark n (map σ σ') (cupDegreeNegOne n σ σ' a a'))
def MarkGen : Prop := ∀ (O A : Type) [CommRing O] [AddCommGroup A] [Module O A] (n : ℕ) (σ : Module.End O A) (a : A),
  0 < n → σ ^ n = 1 → NoZeroSMulDivisors ℕ O →
  (EvenMark n σ a → FreeOn n σ a ∧ ∀ b, EvenMark n σ b ↔ ∃ c d : O, (n : O) ∣ c * d - 1 ∧ b - c • a ∈ B0 n σ) ∧
  (OddMark n σ a → Z0 σ ≤ B0 n σ ∧ (∀ x ∈ NormKernel n σ, ∃ c : O, x - c • a ∈ AugmentationImage σ) ∧ (∀ c : O, c • a ∈ AugmentationImage σ ↔ (n : O) ∣ c) ∧
    ∀ b, OddMark n σ b ↔ ∃ c d : O, (n : O) ∣ c * d - 1 ∧ b - c • a ∈ AugmentationImage σ)

def MarkStable : Prop := ∀ (O A A' : Type) [CommRing O] [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A'] (n : ℕ)
  (σ : Module.End O A) (σ' : Module.End O A'), 0 < n → σ ^ n = 1 → σ' ^ n = 1 → (Induced n σ → IsTateNegligible n σ) ∧
  ∀ (f : A →ₗ[O] A') (hf : f ∘ₗ σ = σ' ∘ₗ f),
    (((∃ s : A' →ₗ[O] A, f ∘ₗ s = LinearMap.id) ∧
        IsTateNegligible n (σ.restrict (p := LinearMap.ker f) (q := LinearMap.ker f) fun x hx => by
          rw [LinearMap.mem_ker] at hx ⊢; simpa [hx] using LinearMap.congr_fun hf x)) ∨
      ((∃ s : A' →ₗ[O] A, s ∘ₗ f = LinearMap.id) ∧
        IsTateNegligible n ((LinearMap.range f).mapQ (LinearMap.range f) σ' fun _ ⟨x, hx⟩ => ⟨σ x, hx ▸ LinearMap.congr_fun hf x⟩))) →
    ∀ a, (a ∈ Z0 σ → (EvenMark n σ a ↔ EvenMark n σ' (f a))) ∧ (a ∈ NormKernel n σ → (OddMark n σ a ↔ OddMark n σ' (f a)))

section I
variable (O U : Type) [CommRing O] [Group U]
abbrev FunctionsModConstants₂ : Type := (U → O) ⧸ Submodule.span O {(1 : U → O)}
def LeftTranslationModConstants : Representation O U (FunctionsModConstants₂ O U) where
  toFun t := Submodule.mapQ _ _ (LinearMap.funLeft O O fun x => t⁻¹ * x) (Submodule.span_le.2 fun _ h => by
    obtain rfl := Set.mem_singleton_iff.1 h; exact Submodule.subset_span rfl)
  map_one' := by ext; simp; rfl
  map_mul' s t := by
    ext f; simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.mul_apply]
    congr 1; funext x; simp [mul_assoc]
end I

open scoped Classical in
def CyclicWeilCocycle : Prop := ∀ (O U : Type) [CommRing O] [CommGroup U] [Fintype U] [IsCyclic U] (ζ : U) (k : ℕ) (r : Fin k → U),
  ArtinSoluble.T.Weil.IsReps ζ r →
  OddMark (orderOf ζ) (LeftTranslationModConstants O U ζ) (Submodule.Quotient.mk (∑ i, Pi.single (r i) 1)) ∧
  (∀ t, (∀ x ∈ Z0 (LeftTranslationModConstants O U ζ), LeftTranslationModConstants O U t x - x ∈ B0 (orderOf ζ) (LeftTranslationModConstants O U ζ)) ∧
    ∀ x ∈ NormKernel (orderOf ζ) (LeftTranslationModConstants O U ζ), LeftTranslationModConstants O U t x - x ∈ AugmentationImage (LeftTranslationModConstants O U ζ)) ∧
  ∀ x ∈ NormKernel (orderOf ζ) (LeftTranslationModConstants O U ζ), ∃ a, ArtinSoluble.T.Weil.Cocycle (LeftTranslationModConstants O U) a ∧ a ζ - x ∈ AugmentationImage (LeftTranslationModConstants O U ζ)

def PeriodicComplexValuationRing : Prop := ∀ (p m : ℕ) (O A : Type) [CommRing O] [IsDomain O] [ValuationRing O] [AddCommGroup A] [Module O A]
  [Module.Free O A] (σ : Module.End O A) (a : A), p.Prime → (p : O) ≠ 0 → ¬ IsUnit (p : O) → 0 < m → σ ^ p ^ m = 1 →
  FreeOn (p ^ m) σ a → EvenMark (p ^ m) σ a

def TwistOne : Prop := ∀ (p m : ℕ) (O A : Type) [CommRing O] [IsDomain O] [ValuationRing O] [AddCommGroup A] [Module O A]
  (σ : Module.End O A) (c : O), p.Prime → p ≠ 2 → (p : O) ≠ 0 → ¬ IsUnit (p : O) → 0 < m → σ ^ p ^ m = 1 → c ^ p ^ m = 1 →
  (∃ a, EvenMark (p ^ m) σ a ∨ OddMark (p ^ m) σ a) →
  ((∃ b ∈ Z0 (c • σ), ∀ x : O, x • b ∈ B0 (p ^ m) (c • σ) → (p ^ m : O) ∣ x) ∨
    ∃ b ∈ NormKernel (p ^ m) (c • σ), ∀ x : O, x • b ∈ AugmentationImage (c • σ) → (p ^ m : O) ∣ x) → c = 1

def AdditiveFunctorTateLemma : Prop := ∀ (p m : ℕ) [Fact p.Prime] (B A : Type) [CommRing B] [CharP B p] [PerfectRing B p] [AddCommGroup A] [Module B A]
  [Module.Flat B A] (σ : RingAut B) (τ : AddMonoid.End A), 0 < m → σ ^ p ^ m = 1 → τ ^ p ^ m = 1 → (∀ (b : B) a, τ (b • a) = σ b • τ a) →
  ∀ 𝔧 : Ideal B, 𝔧 = (Ideal.span (Set.range fun b => ∑ i ∈ range (p ^ m), (σ ^ i) b)).radical →
  (∀ x ∈ 𝔧 • (⊤ : Submodule B A), τ x = x → ∃ y ∈ 𝔧 • (⊤ : Submodule B A), x = ∑ i ∈ range (p ^ m), (τ ^ i) y) ∧
  (∀ x ∈ 𝔧 • (⊤ : Submodule B A), ∑ i ∈ range (p ^ m), (τ ^ i) x = 0 → ∃ y ∈ 𝔧 • (⊤ : Submodule B A), x = τ y - y) ∧
  ∀ 𝔮 : Ideal B, 𝔮.IsPrime → (𝔧 ≤ 𝔮 ↔ ∀ b, (σ ^ p ^ (m - 1)) b - b ∈ 𝔮)

section Sch
variable (O X : Type) [CommRing O] [TopologicalSpace X]
def IntegralSchwartzFunctions₂ : Submodule O (X → O) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.comp (c • ·), a.2.comp_left (g := (c • ·)) (smul_zero c)⟩
variable {X}
def IntegralSchwartzFunctions₂.act (s : X ≃ₜ X) : Module.End O (IntegralSchwartzFunctions₂ O X) :=
  (LinearMap.funLeft O O s.symm).restrict fun _ h => ⟨h.1.comp_continuous s.symm.continuous, h.2.comp_homeomorph s.symm⟩
end Sch

def SplitPrimeTateClass : Prop := ∀ (O X : Type) [CommRing O] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] (n : ℕ) (s : X ≃ₜ X) (x₀ : X), 0 < n → s^[n] = id → s x₀ = x₀ →
  (∀ x ≠ x₀, ∀ i, 0 < i → i < n → s^[i] x ≠ x) →
  (∃ φ ∈ Z0 (IntegralSchwartzFunctions₂.act O s), φ.1 x₀ = 1) ∧ (∀ φ ∈ Z0 (IntegralSchwartzFunctions₂.act O s), φ.1 x₀ = 1 → EvenMark n (IntegralSchwartzFunctions₂.act O s) φ) ∧
    TateBij n (IntegralSchwartzFunctions₂.act O s) 1 ((LinearMap.proj x₀ : (X → O) →ₗ[O] O) ∘ₗ (IntegralSchwartzFunctions₂ O X).subtype)

end ArtinGalois.CyclicTateCohomology
