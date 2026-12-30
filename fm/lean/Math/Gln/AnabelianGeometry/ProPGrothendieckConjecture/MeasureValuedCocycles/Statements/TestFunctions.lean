import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable (p : ℕ) [Fact p.Prime]
abbrev LC (j k : ℕ) : Type := LocallyConstant (Fin j → ℤ_[p]) (ZMod (p ^ k))
variable {p}
def IsPadicMeasure {j : ℕ} (m : ∀ k, LC p j k → ZMod (p ^ k)) : Prop := (∀ k φ ψ, m k (φ + ψ) = m k φ + m k ψ) ∧
  ∀ k k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (φ : LC p j k) (ψ : LC p j k'), (∀ t, ψ t = θ (φ t)) → m k' ψ = θ (m k φ)
def IsTwistedPullback₂ {j k : ℕ} (b : ℤ_[p]) (τ : ℤ_[p] → ℤ_[p]) (φ ψ : LC p j k) : Prop := ∀ t, ψ t = PadicInt.toZModPow k b ^ j * φ (τ ∘ t)
variable (p) (P : Type) [Group P] [TopologicalSpace P]
structure FreePair₂ where
  x : Multiplicative ℤ_[p] →ₜ* P
  y : Multiplicative ℤ_[p] →ₜ* P
  ex : P →ₜ* Multiplicative ℤ_[p]
  ey : P →ₜ* Multiplicative ℤ_[p]
  free : Fr p (x (ofAdd 1)) (y (ofAdd 1))
  gen : Dense (Subgroup.closure {x (ofAdd 1), y (ofAdd 1)} : Set P)
  xx : ∀ t, ex (x t) = t
  xy : ∀ t, ex (y t) = 1
  yx : ∀ t, ey (x t) = 1
  yy : ∀ t, ey (y t) = t
variable {p P}
def FreePair₂.N (A : FreePair₂ p P) : Subgroup P := A.ex.toMonoidHom.ker
def FreePair₂.Y (A : FreePair₂ p P) (t b : ℤ_[p]) : P := A.x (ofAdd t) * A.y (ofAdd b) * (A.x (ofAdd t))⁻¹
def IteratedDifference₃ {R : Type} [AddCommGroup R] (l : List P) (Φ : P → R) : P → R := l.foldr (fun k Ψ g => Ψ (g * k) - Ψ g) Φ
def IsDegreeBelow {R : Type} [AddCommGroup R] (N : Subgroup P) (j : ℕ) (Φ : P → R) : Prop :=
  IsLocallyConstant Φ ∧ ∀ l : List P, l.length = j → (∀ k ∈ l, k ∈ N) → ∀ g ∈ N, IteratedDifference₃ l Φ g = 0
def FreePair₂.sy {R : Type} [AddCommGroup R] (A : FreePair₂ p P) (j : ℕ) (Φ : P → R) (t : Fin j → ℤ_[p]) : R := IteratedDifference₃ (List.ofFn fun i => A.Y (t i) 1) Φ 1
variable (p) in
def DegreeFiltrationSet (N : Subgroup P) (j : ℕ) : Set P := {f | f ∈ N ∧ ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N j Φ → Φ f = Φ 1}
def FreePair₂.ActsOnConjugateGenerators (A : FreePair₂ p P) (σ : P →* P) (b : ℤ_[p]) (τ : ℤ_[p] → ℤ_[p]) : Prop :=
  Continuous σ ∧ (∀ f ∈ A.N, σ f ∈ A.N) ∧ ∀ t, ∃ q ∈ A.N, σ (A.Y t 1) = q * A.Y (τ t) b * q⁻¹
structure Fil (A : FreePair₂ p P) where
  F : ℕ → Subgroup P
  pr : ∀ j, P → ∀ k, LC p j k → ZMod (p ^ k)
  one : F 1 = A.N
  zero : F 0 = A.N
  anti : ∀ j, F (j + 1) ≤ F j
  cl : ∀ j, IsClosed (F j : Set P)
  no : ∀ j, (F j).Normal
  comm : ∀ j, ∀ g ∈ A.N, ∀ f ∈ F j, g * f * g⁻¹ * f⁻¹ ∈ F (j + 1)
  sep : ∀ f, (∀ j, f ∈ F j) → f = 1
  lc : ∀ j k φ, IsLocallyConstant fun f => pr j f k φ
  mul : ∀ j k φ, ∀ f ∈ F j, ∀ g ∈ F j, pr j (f * g) k φ = pr j f k φ + pr j g k φ
  ms : ∀ j, ∀ f ∈ F j, IsPadicMeasure (pr j f)
  ker : ∀ j, ∀ f ∈ F j, (f ∈ F (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  en : ∀ σ b τ, A.ActsOnConjugateGenerators σ b τ → ∀ j, ∀ f ∈ F j, σ f ∈ F j ∧ ∀ k φ ψ, IsTwistedPullback₂ b τ φ ψ → pr j (σ f) k φ = pr j f k ψ
def FreePair₂.IsNormalisedAutomorphism (A : FreePair₂ p P) (b : MulAut P × ℤ_[p]ˣ) (f : P) : Prop := Continuous b.1 ∧ A.ex f = 1 ∧ A.ey f = 1 ∧
  (∀ t, b.1 (A.x (ofAdd t)) = A.x (ofAdd (b.2 * t))) ∧ ∀ t, b.1 (A.y (ofAdd t)) = f * A.y (ofAdd (b.2 * t)) * f⁻¹
def FreePair₂.Ce (A : FreePair₂ p P) : Prop := (∀ g, Commute g (A.x (ofAdd 1)) → ∃ t, g = A.x t) ∧ ∀ g, Commute g (A.y (ofAdd 1)) → ∃ t, g = A.y t
structure MeasureFilteredGroup {B : Type} [Group B] (la : B →* ℤ_[p]ˣ) where
  F : ℕ → Subgroup B
  pr : ∀ j, B → ∀ k, LC p j k → ZMod (p ^ k)
  one : F 1 = la.ker
  anti : ∀ j, F (j + 1) ≤ F j
  no : ∀ j, (F j).Normal
  sep : ∀ f, (∀ j, f ∈ F j) → f = 1
  mul : ∀ j k φ, ∀ f ∈ F j, ∀ g ∈ F j, pr j (f * g) k φ = pr j f k φ + pr j g k φ
  ms : ∀ j, ∀ f ∈ F j, IsPadicMeasure (pr j f)
  ker : ∀ j, ∀ f ∈ F j, (f ∈ F (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  cj : ∀ σ j, ∀ f ∈ F j, ∀ k φ ψ, IsTwistedPullback₂ (la σ : ℤ_[p]) (fun t => (la σ : ℤ_[p]) * t) φ ψ → pr j (σ * f * σ⁻¹) k φ = pr j f k ψ
  co : ∀ j, ∀ f ∈ F j, ∀ k r, pr j f k (LocallyConstant.const _ r) = 0
def ArithmeticCharacterCondition {G W : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (J : W → Subgroup G) : Prop :=
  Continuous χ ∧ (∀ w, ∃ g ∈ J w, ¬ IsOfFinOrder (χ g)) ∧
    ∀ (U : OpenSubgroup G) (ψ : U →* Multiplicative ℤ_[p]), Continuous ψ → (∀ w (g : U), g.1 ∈ J w → ψ g = 1) → ψ = 1
variable {G E P' E' : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E']
  {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))}
def Eqv (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (J : Subgroup G) (α : P ≃ₜ* P') : Prop :=
  (∀ i, IsConj (M'.c i (ofAdd (l i))) (α (M.c i (ofAdd 1)))) ∧
    ∀ e, M.π e ∈ J → ∃ e', M'.π e' = M.π e ∧ ∀ q r, e * M.j q * e⁻¹ = M.j r → e' * M'.j (α q) * e'⁻¹ = M'.j (α r)
def PreservesGeneratorClassesOn (M : MarkedFreeProPExtension χ s P E) (U : Set G) : Prop := ∀ e, M.π e ∈ U → ∀ i, i = 0 ∨ i = 1 →
  ∃ q, e * M.j (M.c i (ofAdd 1)) * e⁻¹ = M.j (q * M.c i (ofAdd (χ (M.π e) : ℤ_[p])) * q⁻¹)
end

def TranslationInvariantMeasures : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ) (m : ∀ k, LC p (j + 1) k → ZMod (p ^ k)), IsPadicMeasure m →
  (∀ k φ ψ, IsTwistedPullback₂ 1 (fun t => t + 1) φ ψ → m k φ = m k ψ) → ∀ k φ, m k φ = 0
def PadicMeasureScalingProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ) (m : ∀ k, LC p (j + 1) k → ZMod (p ^ k)) (u : ℤ_[p]ˣ), IsPadicMeasure m → ¬ IsOfFinOrder u →
  (∀ k φ ψ, IsTwistedPullback₂ (u : ℤ_[p]) (fun t => (u : ℤ_[p]) * t) φ ψ → m k φ = m k ψ) → ∀ k φ, m k φ = 0
def ContinuousLiftOfTestFunction : Prop := ∀ (p : ℕ) [Fact p.Prime] (j k : ℕ) (φ : LC p j k), φ 0 = 0 → ∃ (n : ℕ) (Φ : (Fin j → ℤ_[p]) → ℤ_[p]), Continuous Φ ∧
  (∀ t, PadicInt.toZModPow k (Φ t) = φ t) ∧ ∀ u : ℤ_[p]ˣ, PadicInt.toZModPow n (u : ℤ_[p]) = 1 → ∀ t, (u : ℤ_[p]) ^ j * Φ (fun i => u * t i) = Φ t
def FreePairExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (x y : Multiplicative ℤ_[p] →ₜ* P),
  Fr p (x (ofAdd 1)) (y (ofAdd 1)) → ∃ A : FreePair₂ p P, A.x = x ∧ A.y = y
def FreePairKernelGeneration : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P),
  (A.N : Set P) ⊆ closure (Subgroup.closure (Set.range fun t => A.Y t 1) : Set P)
def ProPGroupAuxiliaryProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P], (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) →
  ∀ f : P, f ≠ 1 → ∃ (j : ℕ) (Φ : P → ZMod (p ^ 1)), IsDegreeBelow ⊤ j Φ ∧ Φ f ≠ Φ 1
def IteratedDifferencePermutation : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (R : Type) [AddCommGroup R] (N : Subgroup P) (l l' : List P) (Φ : P → R),
  IsDegreeBelow N (l.length + l'.length + 2) Φ → (∀ k ∈ l, k ∈ N) → (∀ k ∈ l', k ∈ N) → IsLocallyConstant (fun k => IteratedDifference₃ (l ++ k :: l') Φ 1) ∧
    ∀ k ∈ N, ∀ k' ∈ N, IteratedDifference₃ (l ++ (k * k') :: l') Φ 1 = IteratedDifference₃ (l ++ k :: l') Φ 1 + IteratedDifference₃ (l ++ k' :: l') Φ 1
def FreePairDifferenceLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (R : Type) [AddCommGroup R] (j : ℕ) (Φ : P → R),
  IsDegreeBelow A.N (j + 1) Φ → (∀ t, A.sy j Φ t = 0) → IsDegreeBelow A.N j Φ
def PS : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (R : Type) [AddCommGroup R] (j : ℕ) (Φ : P → R), IsLocallyConstant Φ → IsLocallyConstant (A.sy j Φ)
def TestFunctionRealization : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (j k : ℕ) (φ : LC p j k),
  ∃ Φ : P → ZMod (p ^ k), IsDegreeBelow A.N (j + 1) Φ ∧ ∀ t, A.sy j Φ t = φ t
def FreePairDegreeLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (j k : ℕ) (Φ : P → ZMod (p ^ k)) σ b τ,
  A.ActsOnConjugateGenerators σ b τ → IsDegreeBelow A.N (j + 1) Φ → IsDegreeBelow A.N (j + 1) (Φ ∘ σ) ∧ ∀ t, A.sy j (Φ ∘ σ) t = PadicInt.toZModPow k b ^ j * A.sy j Φ (τ ∘ t)
def DegreeFiltrationProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (N : Subgroup P) (j : ℕ),
  (∀ f ∈ DegreeFiltrationSet p N j, ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N (j + 1) Φ → ∀ g ∈ N, Φ (g * f) = Φ g + Φ f - Φ 1 ∧ Φ (f * g) = Φ g + Φ f - Φ 1) ∧
  (∃ H : Subgroup P, (H : Set P) = DegreeFiltrationSet p N j) ∧ DegreeFiltrationSet p N (j + 1) ⊆ DegreeFiltrationSet p N j ∧ (∀ g ∈ N, ∀ f ∈ DegreeFiltrationSet p N j, g * f * g⁻¹ * f⁻¹ ∈ DegreeFiltrationSet p N (j + 1)) ∧
  ∀ σ : P →* P, Continuous σ → (∀ f ∈ N, σ f ∈ N) → ∀ f ∈ DegreeFiltrationSet p N j, σ f ∈ DegreeFiltrationSet p N j
def FreePairFiltrationExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P), Nonempty (Fil A)
def FreePairCentralizer : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P), A.Ce
def NormalisedAutomorphismLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (σ : MulAut P) (u : ℤ_[p]ˣ) (q f f' : P),
  A.IsNormalisedAutomorphism (σ, u) f → A.IsNormalisedAutomorphism (MulAut.conj q * σ, u) f' → q = 1 ∧ f = f'
def AutomorphismNormalisation : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (σ : MulAut P) (u : ℤ_[p]ˣ), Continuous σ →
  IsConj (A.x (ofAdd (u : ℤ_[p]))) (σ (A.x (ofAdd 1))) → IsConj (A.y (ofAdd (u : ℤ_[p]))) (σ (A.y (ofAdd 1))) → ∃ q f, A.IsNormalisedAutomorphism (MulAut.conj q * σ, u) f
def NormalisedAutomorphismSubgroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P),
  (∃ B : Subgroup (MulAut P × ℤ_[p]ˣ), ∀ b, b ∈ B ↔ ∃ f, A.IsNormalisedAutomorphism b f) ∧ (∀ b b' f f', A.IsNormalisedAutomorphism b f → A.IsNormalisedAutomorphism b' f' → A.IsNormalisedAutomorphism (b * b') (b.1 f' * f)) ∧
    ∀ b f, A.IsNormalisedAutomorphism b f → A.ActsOnConjugateGenerators b.1.toMonoidHom b.2 fun t => b.2 * t
def NormalisedAutomorphismFiltration : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (Λ : Fil A) (j : ℕ),
  (∀ σ f, A.IsNormalisedAutomorphism (σ, 1) f → f ∈ Λ.F j → ∀ g, g⁻¹ * σ g ∈ Λ.F (j + 1)) ∧
    ∀ f ∈ Λ.F j, A.ey f = 1 → ∀ k r, Λ.pr j f k (LocallyConstant.const _ r) = 0
def MeasureFilteredGroupExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (A : FreePair₂ p P) (B : Subgroup (MulAut P × ℤ_[p]ˣ)), (∀ b, b ∈ B ↔ ∃ f, A.IsNormalisedAutomorphism b f) →
  ∃ Γ : MeasureFilteredGroup ((MonoidHom.snd _ _).comp B.subtype), ∀ j k φ, ∃ Φ : P → ZMod (p ^ k), IsLocallyConstant Φ ∧
    ∀ (b b' : B) f f', A.IsNormalisedAutomorphism b f → A.IsNormalisedAutomorphism b' f' → b' * b⁻¹ ∈ Γ.F j → Γ.pr j (b' * b⁻¹) k φ = Φ (f⁻¹ * f')
def FX : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] (la : B →* ℤ_[p]ˣ) (Γ : MeasureFilteredGroup la) (a σ : B) (j : ℕ),
  la a = 1 → ¬ IsOfFinOrder (la σ) → a * σ * a⁻¹ * σ⁻¹ ∈ Γ.F (j + 1) → a ∈ Γ.F (j + 1)
def MeasureFilteredHomLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] (la : B →* ℤ_[p]ˣ) (Γ : MeasureFilteredGroup la) (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (J : W → Subgroup G) (ρ ρ' : G →* B) (j : ℕ), ArithmeticCharacterCondition (la.comp ρ) J → (∀ g, ρ' g * (ρ g)⁻¹ ∈ Γ.F j) →
  (∀ k φ, IsLocallyConstant fun g => Γ.pr j (ρ' g * (ρ g)⁻¹) k φ) → (∀ w, ∃ a ∈ Γ.F j, ∀ g ∈ J w, ρ' g = a * ρ g * a⁻¹) →
  ∀ g, la (ρ g) = 1 → ρ' g * (ρ g)⁻¹ ∈ Γ.F (j + 1)
def MeasureFilteredCocycleProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] (la : B →* ℤ_[p]ˣ) (Γ : MeasureFilteredGroup la) (G W : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (J : W → Subgroup G) (ρ ρ' : G →* B) (w₀ : W), ArithmeticCharacterCondition (la.comp ρ) J → (∀ g, la (ρ' g) = la (ρ g)) →
  (∀ j, (∀ g, ρ' g * (ρ g)⁻¹ ∈ Γ.F j) → ∀ k φ, IsLocallyConstant fun g => Γ.pr j (ρ' g * (ρ g)⁻¹) k φ) →
  (∀ w, ∃ a, la a = 1 ∧ ∀ g ∈ J w, ρ' g = a * ρ g * a⁻¹) → (∀ g ∈ J w₀, ρ' g = ρ g) → ρ' = ρ
def LocalSubgroupFamilyLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G W : Type) [Group G] [TopologicalSpace G] [Pf G] (χ : G →* ℤ_[p]ˣ) (J : W → Subgroup G),
  ArithmeticCharacterCondition χ J → (∀ U : Subgroup G, IsOpen (U : Set G) → ArithmeticCharacterCondition (χ.comp U.subtype) fun w => (J w).subgroupOf U) ∧
    ∀ J' : W → Subgroup G, (∀ w, (J' w).relIndex (J w) ≠ 0) → ArithmeticCharacterCondition χ J'
def ExtensionPairLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E'), Continuous χ → ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U.Normal ∧ PreservesGeneratorClassesOn M U ∧ PreservesGeneratorClassesOn M' U
def ProfiniteExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension χ s P E) (A : FreePair₂ p P) (U : Subgroup G), Continuous χ → A.x = M.c 0 → A.y = M.c 1 →
  IsOpen (U : Set G) → PreservesGeneratorClassesOn M U → ∃ (d : U → E) (ρ : U →* MulAut P × ℤ_[p]ˣ) (f : U → P), Continuous f ∧
    ∀ g, M.π (d g) = g ∧ (ρ g).2 = χ g ∧ A.IsNormalisedAutomorphism (ρ g) (f g) ∧ ∀ q, d g * M.j q * (d g)⁻¹ = M.j ((ρ g).1 q)
def CommonKernelExtensionLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P E') (W : Type) (J : W → Subgroup G) (w₀ : W) (U : Subgroup G), M'.c = M.c → ArithmeticCharacterCondition χ J →
  IsOpen (U : Set G) → PreservesGeneratorClassesOn M U → PreservesGeneratorClassesOn M' U → (∀ w, ∃ α, Eqv M M' (fun _ => 1) (J w) α) → Eqv M M' (fun _ => 1) (J w₀) (.refl P) →
  Eqv M M' (fun _ => 1) U (.refl P)
def ProPExtensionFiltrationProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2))) (M : MarkedFreeProPExtension χ s P E) (J : Subgroup G) (α : P ≃ₜ* P),
  (∃ g ∈ J, ¬ IsOfFinOrder (χ g)) → Eqv M M (fun _ => 1) J α → ∃ q, ∀ r, α r = q * r * q⁻¹
def CommonKernelExtensionComparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P E') (U : Subgroup G), M'.c = M.c → U.Normal → (∃ g ∈ U, ¬ IsOfFinOrder (χ g)) →
  Eqv M M' (fun _ => 1) U (.refl P) → Eqv M M' (fun _ => 1) ⊤ (.refl P)
def ExtensionPairFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (J₀ : Subgroup G) (α : P ≃ₜ* P'), (∀ g i, l (s g i) = l i) → Eqv M M' l J₀ α →
  ∃ M'' : MarkedFreeProPExtension χ s P E', M''.c = M.c ∧ ∀ J (β : P ≃ₜ* P'), Eqv M M' l J β ↔ Eqv M M'' (fun _ => 1) J (β.trans α.symm)
def ExtensionPairSecondProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (J : Subgroup G), (Loc M M' l J → ∃ α, Eqv M M' l J α) ∧
  ((∀ g i, l (s g i) = l i) → ∀ α h, Eqv M M' l J α → ∃ β, Eqv M M' l (J.map (MulAut.conj h).toMonoidHom) β)
def ExtensionPairComparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (α : P ≃ₜ* P'), (∃ g, ¬ IsOfFinOrder (χ g)) → Eqv M M' l ⊤ α → One M M' l
def ExtensionPairTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (G P E P' E' : Type) [Group G] [TopologicalSpace G] [Pf G] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
  [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (n : ℕ) (χ : G →* ℤ_[p]ˣ) (s : G →* Equiv.Perm (Fin (n + 2)))
  (M : MarkedFreeProPExtension χ s P E) (M' : MarkedFreeProPExtension χ s P' E') (l : Fin (n + 2) → ℤ_[p]) (W : Type) [Nonempty W] (J : W → Subgroup G), (∀ g i, l (s g i) = l i) → ArithmeticCharacterCondition χ J →
  (∀ w, ∃ α, Eqv M M' l (J w) α) → One M M' l

def FiniteSubextensionProperty : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  (w : Ideal (𝓞 Ω)), w.IsMaximal → (w.inertia (Ω ≃ₐ[K] Ω)).map (AlgEquiv.restrictNormalHom L) = (w.comap (algebraMap (𝓞 L) (𝓞 Ω))).inertia (L ≃ₐ[K] L)
def TM : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (p a : ℕ) (Q : Ideal (𝓞 L)) (g : L ≃ₐ[F] L),
  (∀ h, Commute g h) → Q.IsMaximal → (p : 𝓞 L) ∉ Q → g ∈ Q.inertia (L ≃ₐ[F] L) → g ^ p ^ a = 1 →
  g ^ (Ideal.absNorm (Q.comap (algebraMap (𝓞 F) (𝓞 L))) - 1) = 1
def H1 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L], (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  ∀ I : Ideal (𝓞 L), (∀ g : L ≃ₐ[F] L, ∀ a ∈ I, g • a ∈ I) → ∃ I₀ : Ideal (𝓞 F), I = I₀.map (algebraMap _ _)
def H2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (σ : L ≃ₐ[F] L), (∀ g, g ∈ Subgroup.zpowers σ) → (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  ∃ T : Finset (𝓞 L)ˣ, T.card ≤ Units.torsionOrder F * classNumber F ∧ ∀ u : (𝓞 L)ˣ, IsOfFinOrder (Algebra.norm F ((u : 𝓞 L) : L)) →
    ∃ t ∈ T, ∃ ε : (𝓞 L)ˣ, (u : 𝓞 L) * ε = t * σ • (ε : 𝓞 L)
def H3 : Prop := ∀ (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (σ : Module.End ℤ M) (n r : ℕ) (T : Finset M), 0 < n → σ ^ n = 1 →
  Module.finrank ℤ (LinearMap.range (∑ i ∈ Finset.range n, σ ^ i)) ≤ r → (∀ a, (∑ i ∈ Finset.range n, σ ^ i) a = 0 → ∃ t ∈ T, ∃ e, a = t + (σ e - e)) →
  (LinearMap.det (σ - 1 + ∑ i ∈ Finset.range n, σ ^ i)).natAbs ≤ T.card * n ^ (2 * r)
def H4 : Prop := ∀ (X : Type) [Fintype X] (π : Equiv.Perm X) (n r : ℕ), 0 < n → π ^ n = 1 → (∀ i x, (π ^ i) x = x → n ∣ i) → Fintype.card X = n * r →
  ∀ Θ : Module.End ℝ (X → ℝ), (∀ v x, Θ v x = v (π x)) → |LinearMap.det (Θ - 1 + ∑ i ∈ Finset.range n, Θ ^ i)| = (n : ℝ) ^ (2 * r)
def H5 : Prop := ∀ (X ι M : Type) [Fintype X] [Fintype ι] [AddCommGroup M] (b : Module.Basis ι ℤ M) (lg : M →+ (X → ℝ)) (θ : Module.End ℤ M)
  (Θ : Module.End ℝ (X → ℝ)) (c : ℝ), LinearIndependent ℝ (fun i => lg (b i)) → Fintype.card ι + 1 = Fintype.card X → (∀ m, ∑ x, lg m x = 0) →
  (∀ m, lg (θ m) = Θ (lg m)) → (∀ v, ∑ x, Θ v x = c * ∑ x, v x) → LinearMap.det Θ = c * (LinearMap.det θ : ℤ)
def H6 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F],
  (∀ (g : L ≃ₐ[F] L) (w : InfinitePlace L), g • w = w → g = 1) ∧ Fintype.card (InfinitePlace L) = Module.finrank F L * Fintype.card (InfinitePlace F)
def H9 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F] [IsCyclic (L ≃ₐ[F] L)], (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  Module.finrank F L ≤ Units.torsionOrder F * classNumber F
def TotallyComplexGaloisLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℤ_[p]), Continuous ψ →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ψ g = 1) → ψ = 1
def LocalGaloisLemmaAtPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (w : Ideal (𝓞 Ω)), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
  ∃ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ¬ IsOfFinOrder (cy p K Ω g)
def CyclotomicArithmeticCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
  ArithmeticCharacterCondition (cy p K Ω) fun w : {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w} => w.1.inertia (Ω ≃ₐ[K] Ω)
end ProPGrothendieck.MeasureValuedCocycles
