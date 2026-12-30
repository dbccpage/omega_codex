import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def IsUniversalDomain (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] : Prop :=
  CharP K p ∧ IsAlgClosure K k ∧ IsAlgClosed Ω ∧ Cardinal.aleph0 ≤ Algebra.trdeg k Ω

def k0 (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] : IntermediateField K Ω :=
  (IsScalarTower.toAlgHom K k Ω).fieldRange

def Sp.IsSpecializationOver (s : Sp Ω) (L : IntermediateField K Ω) : Prop := ∀ c ∈ L, s.SpecializesTo₂ c c

def IsAlgClosedFiniteTrdeg (L : IntermediateField K Ω) : Prop := IsAlgClosed L ∧ Algebra.trdeg K L < Cardinal.aleph0

structure ThetaVarietyData (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] where
  M : Type
  [ag : AddCommGroup M]
  [act : DistribMulAction (Ω ≃ₐ[K] Ω) M]
  Λ : AddSubgroup M
  ϑ : M → Ω
  c : Λ → Ωˣ
  χ : Λ →+ M →+ Additive Ωˣ
  fl : M → IntermediateField K Ω
  red : Sp Ω → M →+ M

attribute [instance] ThetaVarietyData.ag ThetaVarietyData.act

namespace ThetaVarietyData

variable (T : ThetaVarietyData K Ω)

def χv (y : T.Λ) (X : T.M) : Ω := ((Additive.toMul (T.χ y X) : Ωˣ) : Ω)

def intLinearCombination {r : ℕ} (v : Fin r → ℤ) (X : Fin r → T.M) : T.M := ∑ j, v j • X j

def IsFixedOverSubfield (L : IntermediateField K Ω) (X : T.M) : Prop :=
  ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ • X = X

def Gen (h : ℕ) (L : IntermediateField K Ω) (X : T.M) : Prop :=
  Algebra.trdeg L (IntermediateField.adjoin L (T.fl X : Set Ω)) = h

def ThetaTranslateProduct {n : ℕ} (B : Fin n → T.M) (X : T.M) : Ω := ∏ i, T.ϑ (X + B i)

def IsRationalPeriodicFunction (L : IntermediateField K Ω) (d g : T.M → Ω) : Prop :=
  (∀ X, d X ≠ 0 → g X ∈ L ⊔ T.fl X ∧ (∀ y ∈ T.Λ, g (X + y) = g X) ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → g (σ • X) = σ (g X)) ∧
    ∀ (s : Sp Ω) X, s.IsSpecializationOver L → d (T.red s X) ≠ 0 → s.SpecializesTo₂ (g X) (g (T.red s X))

def Sec (L : IntermediateField K Ω) (n : ℕ) (A : T.M) : Set (T.M → Ω) :=
  {f | ∀ B : Fin n → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) → ∑ i, B i = A → T.IsRationalPeriodicFunction L (T.ThetaTranslateProduct B) fun X => f X / T.ThetaTranslateProduct B X}

def LevelOneThetaSections (L : IntermediateField K Ω) (A : T.M) : Set (T.M → Ω) :=
  {f | ∀ B, T.IsFixedOverSubfield L B → (fun X => f X * T.ϑ (X + B)) ∈ T.Sec L 2 (A + B)}

structure IsThetaVariety (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (h : ℕ) : Prop where
  o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X
  o2 : ∀ y y' : T.Λ, T.χ y y' = T.χ y' y ∧ T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y')
  o3 : ∃ ε : ℤˣ, ∀ X, T.ϑ (-X) = ((ε : ℤ) : Ω) * T.ϑ X
  o4 : ∀ σ : Ω ≃ₐ[K] Ω, (∀ y ∈ T.Λ, σ • y ∈ T.Λ) ∧ (∀ X, T.fl (σ • X) = (T.fl X).map σ.toAlgHom) ∧
    ∃ Q : T.M → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)
  o5a : ∀ X, (T.fl X).FG
  o5b : ∀ X, Algebra.trdeg K (T.fl X) ≤ h
  o5c : ∀ y ∈ T.Λ, T.fl y = ⊥
  o5d : ∀ X Y, T.fl (X - Y) ≤ T.fl X ⊔ T.fl Y
  o5e : ∀ X (σ : Ω ≃ₐ[K] Ω), (∀ a ∈ T.fl X, σ a = a) → σ • X - X ∈ T.Λ
  o5f : ∀ X (σ : Ω ≃ₐ[K] Ω), σ • X - X ∈ T.Λ → ∀ a ∈ T.fl X, σ a = a
  o5g : ∀ X (L : IntermediateField K Ω), (∀ a ∈ T.fl X, a ^ p ∈ L) → ∃ e : ℕ, T.fl (p ^ e • X) ≤ L
  o5h : ∀ X, ∃ L, IsAlgClosedFiniteTrdeg L ∧ T.IsFixedOverSubfield L X
  o6a : ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, T.IsFixedOverSubfield L X → T.ϑ X ∈ L ∧ ∀ s : Sp Ω, s.IsSpecializationOver L → T.red s X = X
  o6b : ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, T.fl X ≤ L → ∃ y ∈ T.Λ, T.IsFixedOverSubfield L (X + y)
  o6c : ∀ L, IsAlgClosedFiniteTrdeg L → ∃ X, T.Gen h L X
  o6d : ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, T.Gen h L X → T.ϑ X ≠ 0 ∧ ∀ Y, ∃ s : Sp Ω, s.IsSpecializationOver L ∧ T.red s X - Y ∈ T.Λ ∧
    (T.Gen h L Y → ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = a) ∧ σ • X - Y ∈ T.Λ)
  o7 : ∀ (r : ℕ) (X : Fin r → T.M),
    (∃ Q : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ v, T.ϑ (T.intLinearCombination v X) / (Q v : Ω) ∈ ⨆ j, T.fl (X j)) ∧
    ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∃ Q Q' : (Fin r → ℤ) → Ωˣ, IsQuadraticUnitsFunction Q ∧ IsQuadraticUnitsFunction Q' ∧
      ∀ v, s.SpecializesTo₂ (T.ϑ (T.intLinearCombination v X) / (Q v : Ω)) (T.ϑ (T.intLinearCombination v fun j => T.red s (X j)) / (Q' v : Ω))
  o8 : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → (∀ y ∈ T.Λ, T.red s y ∈ T.Λ) ∧
    ∀ X L, IsAlgClosedFiniteTrdeg L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) → T.IsFixedOverSubfield L (T.red s X)
  o9 : ∀ A, (∀ X, T.ϑ (X + A) = 0 ↔ T.ϑ X = 0) → A ∈ T.Λ
  o10 : ∀ L A f, IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L A → f ∈ T.LevelOneThetaSections L A → ∃ a ∈ L, ∀ X, f X = a * T.ϑ (X + A)
  o11 : ∀ (F : Finset T.M) (N : Finset ℤ), (∀ n ∈ N, ¬ (p : ℤ) ∣ n) →
    ∃ A, T.IsFixedOverSubfield (k0 K k Ω) A ∧ ∀ X ∈ F, ∀ n ∈ N, T.ϑ (X + n • A) ≠ 0
  o12 : ∀ m : ℕ, ¬ p ∣ m → ∀ X, ∀ a ∈ T.fl X, IsSeparable (T.fl (m • X)) a
  o13 : ∃ C : ℕ, ∀ L n A, IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L A → 2 ≤ n →
    Module.Finite L (Submodule.span L (T.Sec L n A)) ∧
      Module.finrank L (Submodule.span L (T.Sec L n A)) ≤ (C * n) ^ h

end ThetaVarietyData

end PadicSections.G.ThetaVarieties
