import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ)
def IsMeasureCocycle₂ {j : ℕ} (m : G → ∀ k, LC p j k → ZMod (p ^ k)) : Prop := (∀ g, IsPadicMeasure (m g)) ∧ (∀ g k r, m g k (LocallyConstant.const _ r) = 0) ∧
  (∀ k φ, IsLocallyConstant fun g => m g k φ) ∧
    ∀ g h k φ ψ, IsTwistedPullback₂ (χ g : ℤ_[p]) (fun t => (χ g : ℤ_[p]) * t) φ ψ → m (g * h) k φ = m g k φ + m h k ψ
def LocallyBoundingCocyclesVanish (J : W → Subgroup G) : Prop := (∀ w, ∃ g ∈ J w, ¬ IsOfFinOrder (χ g)) ∧
  ∀ (j : ℕ) (m : G → ∀ k, LC p j k → ZMod (p ^ k)), IsMeasureCocycle₂ χ m → (∀ w, ∃ a : ∀ k, LC p j k → ZMod (p ^ k), IsPadicMeasure a ∧
    ∀ g ∈ J w, ∀ k φ ψ, IsTwistedPullback₂ (χ g : ℤ_[p]) (fun t => (χ g : ℤ_[p]) * t) φ ψ → m g k φ = a k φ - a k ψ) → ∀ g, χ g = 1 → ∀ k φ, m g k φ = 0
def IsMeasureIntegral {j : ℕ} (m : ∀ k, LC p j k → ZMod (p ^ k)) (Φ : (Fin j → ℤ_[p]) → ℤ_[p]) (b : ℤ_[p]) : Prop :=
  ∀ k (φ : LC p j k), (∀ t, φ t = PadicInt.toZModPow k (Φ t)) → m k φ = PadicInt.toZModPow k b
end
def IsComplexConjugationOn {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) (c : Ω ≃+* Ω) : Prop :=
  (∀ z, c (c z) = z) ∧ (∀ z ∈ F, c z ∈ F) ∧ (∀ (φ : Ω →+* ℂ), ∀ z ∈ F, φ (c z) = starRingEnd ℂ (φ z)) ∧ ∀ z : Ω, IsOfFinOrder z → c z = z⁻¹
def CMFieldHalfPlacesSuffice : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (P E P' E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (n + 2) → ℤ_[p])
  (F : IntermediateField K Ω) [NumberField F] [IsCMField F], F.fixingSubgroup ≤ s.ker → (∀ g i, l (s g i) = l i) →
  (∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ (w : Ideal (𝓞 Ω)) (J : Subgroup (Ω ≃ₐ[K] Ω)), w.IsMaximal ∧
    (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v ∧
    J.relIndex (w.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ Loc M M' l J) → One M M' l
def LocallyConstantContinuousLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (j k e : ℕ) (φ : LC p j k), φ 0 = 0 → ∃ (n : ℕ) (Φ : (Fin j → ℤ_[p]) → ℤ_[p]), Continuous Φ ∧
  (∀ t, PadicInt.toZModPow k (Φ t) = φ t) ∧ ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow n (u : ℤ_[p]) = 1 → ∀ t, (u : ℤ_[p]) ^ e * Φ (fun i => u * t i) = Φ t
def ScalingInvariantMeasures : Prop := ∀ (p : ℕ) [Fact p.Prime] (j e : ℕ) (m : ∀ k, LC p j k → ZMod (p ^ k)) (u : ℤ_[p]ˣ), IsPadicMeasure m → ¬ IsOfFinOrder u →
  (∀ k (φ ψ : LC p j k), φ 0 = 0 → (∀ t, ψ t = PadicInt.toZModPow k (u : ℤ_[p]) ^ e * φ (fun i => u * t i)) → m k φ = m k ψ) → ∀ k φ, φ 0 = 0 → m k φ = 0
def CocycleIntegration : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (j : ℕ) (Φ : (Fin j → ℤ_[p]) → ℤ_[p]), Continuous Φ →
  (∀ a : ∀ k, LC p j k → ZMod (p ^ k), IsPadicMeasure a → ∃! b, IsMeasureIntegral a Φ b) ∧ ∀ m : G → ∀ k, LC p j k → ZMod (p ^ k), IsMeasureCocycle₂ χ m →
    ∃ κ : G → ℤ_[p], Continuous κ ∧ (∀ g, IsMeasureIntegral (m g) Φ (κ g)) ∧
      ∀ g h (b : ℤ_[p]), (∀ t, (χ g : ℤ_[p]) ^ j * Φ (fun i => χ g * t i) = b * Φ t) → κ (g * h) = κ g + b * κ h
def LocalCocycleLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℤ_[p]ˣ) (J : W → Subgroup G),
  ArithmeticCharacterCondition χ J → LocallyBoundingCocyclesVanish χ J
def MeasureFilteredCocycleLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] (la : B →* ℤ_[p]ˣ) (Γ : MeasureFilteredGroup la) (G W : Type) [Group G] [TopologicalSpace G]
  (J : W → Subgroup G) (ρ ρ' : G →* B) (w₀ : W), LocallyBoundingCocyclesVanish (la.comp ρ) J → (∀ g, la (ρ' g) = la (ρ g)) →
  (∀ j, (∀ g, ρ' g * (ρ g)⁻¹ ∈ Γ.F j) → ∀ k φ, IsLocallyConstant fun g => Γ.pr j (ρ' g * (ρ g)⁻¹) k φ) →
  (∀ w, ∃ a, la a = 1 ∧ ∀ g ∈ J w, ρ' g = a * ρ g * a⁻¹) → (∀ g ∈ J w₀, ρ' g = ρ g) → ρ' = ρ
def CocycleCommonKernelExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P E') (W : Type) (J : W → Subgroup G) (w₀ : W) (U : Subgroup G), M'.c = M.c → Continuous χ →
  LocallyBoundingCocyclesVanish (χ.comp U.subtype) (fun w => (J w).subgroupOf U) → IsOpen (U : Set G) → PreservesGeneratorClassesOn M U → PreservesGeneratorClassesOn M' U → (∀ w, ∃ α, Eqv M M' (fun _ => 1) (J w) α) →
  Eqv M M' (fun _ => 1) (J w₀) (.refl P) → Eqv M M' (fun _ => 1) U (.refl P)
def CocycleExtensionPair : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (W : Type) (J : W → Subgroup G) (w₀ : W) (α : P ≃ₜ* P') (U : Subgroup G),
  (∀ g i, l (s g i) = l i) → Continuous χ → IsOpen (U : Set G) → U ≤ s.ker.topologicalClosure →
  LocallyBoundingCocyclesVanish (χ.comp U.subtype) (fun w => (J w).subgroupOf U) → (∀ w, ∃ β, Eqv M M' l (J w) β) → Eqv M M' l (J w₀) α → Eqv M M' l ⊤ α
def NumberFieldExtensionPair : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (P E P' E' : Type) [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E']
  (n : ℕ) (s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension (cy p K Ω) s P E) (M' : MarkedFreeProPExtension (cy p K Ω) s P' E') (l : Fin (n + 2) → ℤ_[p])
  (S : Set (Ideal (𝓞 Ω))) (J : S → Subgroup (Ω ≃ₐ[K] Ω)) (w₀ : S) (α : P ≃ₜ* P'), (∀ g i, l (s g i) = l i) →
  (∀ w : S, w.1.IsMaximal ∧ (p : 𝓞 Ω) ∈ w.1 ∧ (J w).relIndex (w.1.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ β, Eqv M M' l (J w) β) → Eqv M M' l (J w₀) α →
  ((∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → ∃ w ∈ S, w.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v) ∨
    (∃ (F : IntermediateField K Ω) (_ : NumberField F), IsCMField F ∧ F.fixingSubgroup ≤ s.ker) ∧
      ∀ v : Ideal (𝓞 (maximalRealSubfield K)), v.IsMaximal → (p : 𝓞 (maximalRealSubfield K)) ∈ v → ∃ w ∈ S,
        (w.comap (algebraMap (𝓞 K) (𝓞 Ω))).comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v) → Eqv M M' l ⊤ α
def OpenSubgroupGaloisLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : OpenSubgroup (Ω ≃ₐ[K] Ω))
  (ψ : U →* Multiplicative ℤ_[p]) (q : Ideal (𝓞 Ω)), Continuous ψ → q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g : U, g.1 ∈ q.inertia (Ω ≃ₐ[K] Ω) → ψ g = 1
def OpenSubgroupCocycleLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : OpenSubgroup (Ω ≃ₐ[K] Ω)),
  ∃ u : ℤ_[p]ˣ, ¬ IsOfFinOrder u ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ g ∈ U, g ∈ w.inertia (Ω ≃ₐ[K] Ω) ∧ cy p K Ω g = u
def KummerIntermediateField : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω) (a : (Ω ≃ₐ[K] Ω) → Ωˣ),
  IsLocallyConstant a → (∀ g ∈ F.fixingSubgroup, ∀ h ∈ F.fixingSubgroup, (a (g * h) : Ω) = a g * g (a h)) →
  ∃ b : Ω, b ≠ 0 ∧ ∀ g ∈ F.fixingSubgroup, g b = a g * b
def NumberSubfieldProperty : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω) [NumberField F] (N : ℕ) (b : Ω), 0 < N → b ≠ 0 → b ^ N ∈ F →
  (∀ q : Ideal (𝓞 Ω), q.IsMaximal → (∀ g ∈ F.fixingSubgroup, g ∈ q.inertia (Ω ≃ₐ[K] Ω) → g b = b) ∨
    ∃ r s : 𝓞 Ω, r ∉ q ∧ s ∉ q ∧ b * s = r) → ∃ (d : F) (ε : (𝓞 Ω)ˣ), b ^ classNumber F = d * ((ε : 𝓞 Ω) : Ω)
def IntermediateFieldCocycleProperty : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω),
  (∀ [NumberField F] [IsCMField F], ∃ c, IsComplexConjugationOn F c ∧ IsComplexConjugationOn (⊥ : IntermediateField K Ω) c) ∧
  (∀ c (ζ : Ω), IsComplexConjugationOn F c → IsOfFinOrder ζ → IsComplexConjugationOn (F ⊔ IntermediateField.adjoin K {ζ}) c) ∧
  ∀ c (ε : (𝓞 Ω)ˣ), IsComplexConjugationOn F c → ((ε : 𝓞 Ω) : Ω) ∈ F → IsOfFinOrder (c ((ε : 𝓞 Ω) : Ω) / ((ε : 𝓞 Ω) : Ω))
def KummerIntermediateFieldAtPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω) [NumberField F] (c : Ω ≃+* Ω)
  (κ : (Ω ≃ₐ[K] Ω) → ℤ_[p]) (γ : (Ω ≃ₐ[K] Ω)), IsComplexConjugationOn F c → Continuous κ →
  (∀ g ∈ F.fixingSubgroup, ∀ h ∈ F.fixingSubgroup, κ (g * h) = κ g + cy p K Ω g * κ h) →
  (∀ q : Ideal (𝓞 Ω), q.IsMaximal → (p : 𝓞 Ω) ∉ q → ∀ g ∈ F.fixingSubgroup, g ∈ q.inertia (Ω ≃ₐ[K] Ω) → κ g = 0) → (∀ z ∈ F, γ z ∈ F) →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ∀ z ∈ F, g z = γ z) →
  ∀ x ∈ F.fixingSubgroup, ∀ x' : (Ω ≃ₐ[K] Ω), cy p K Ω x = 1 → (∀ z, x' z = c (x (c z))) →
    cy p K Ω γ * (κ (γ⁻¹ * x * γ) + κ (γ⁻¹ * x' * γ)) = κ x + κ x'
def W1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω) [NumberField F] (c : Ω ≃+* Ω) (j : ℕ)
  (m : F.fixingSubgroup → ∀ k, LC p j k → ZMod (p ^ k)), IsComplexConjugationOn F c → IsMeasureCocycle₂ ((cy p K Ω).comp F.fixingSubgroup.subtype) m →
  ∀ x x' : F.fixingSubgroup, cy p K Ω x = 1 → (∀ z, x'.1 z = c (x.1 (c z))) → ∀ k φ, m x k φ + m x' k φ = 0
def W2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (U : Subgroup (Ω ≃ₐ[K] Ω)) (j : ℕ)
  (m : U → ∀ k, LC p j k → ZMod (p ^ k)), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → IsMeasureCocycle₂ ((cy p K Ω).comp U.subtype) m →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ x : U, x.1 ∈ w.inertia (Ω ≃ₐ[K] Ω) → cy p K Ω x = 1 → ∀ k φ, m x k φ = 0) →
  ∀ x : U, cy p K Ω x = 1 → ∀ k φ, m x k φ = 0
def PadicCocycleFieldProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (F : IntermediateField K Ω) [NumberField F] (c : Ω ≃+* Ω)
  (W : Type) (r : W → Ideal (𝓞 Ω)) (J : W → Subgroup (Ω ≃ₐ[K] Ω)), IsComplexConjugationOn F c →
  (∀ w, (r w).IsMaximal ∧ (p : 𝓞 Ω) ∈ r w ∧ (J w).relIndex ((r w).inertia (Ω ≃ₐ[K] Ω)) ≠ 0) →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∃ i, r i = w ∨ r i = w.comap (RingOfIntegers.mapRingEquiv c)) →
  LocallyBoundingCocyclesVanish ((cy p K Ω).comp F.fixingSubgroup.subtype) fun w => (J w).subgroupOf F.fixingSubgroup
end ProPGrothendieck.MeasureValuedCocycles
