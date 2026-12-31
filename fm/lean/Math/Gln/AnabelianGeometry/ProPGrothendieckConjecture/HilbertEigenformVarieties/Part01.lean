import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.PolarisedTori

noncomputable section
open scoped Classical NumberField
open Matrix
namespace HilbertEigenformVarieties
structure To (F : IntermediateField ℚ Qb) (g : ℕ) where
  Λ : AddSubgroup (TorusAmbientSpace g)
  α : ComplexAutomorphismsOver F →* AddMonoid.End (TorusAmbientSpace g ⧸ Λ)
  pol : Pol Λ
def AV.to {F : IntermediateField ℚ Qb} {g : ℕ} (A : AV F g) : To F g := ⟨A.Λ, A.α, A.ok.pol⟩
namespace To
variable {F : IntermediateField ℚ Qb} {g : ℕ} (A : To F g)
abbrev Pt : Type := TorusAmbientSpace g ⧸ A.Λ
def IsAlgebraicAction : Prop := ∀ (σ : ComplexAutomorphismsOver F) (k N : ℕ) (Λ' : AddSubgroup (TorusAmbientSpace g)) (Θ Θ' : TorusAmbientSpace g → Fin N → ℂ) (a : A.Pt →+ TorusAmbientSpace g ⧸ Λ')
  (B : Module.Basis (Fin (2 * g)) ℝ (TorusAmbientSpace g)), (Submodule.span ℤ (Set.range B)).toAddSubgroup = Λ' → (∀ i, (Θ · i) ∈ ThetaFunctions A.Λ k) →
  ContDiff ℂ 1 Θ' → (∀ z, Θ' z ≠ 0 ∧ (∀ w, (∃ c : ℂ, Θ' w = c • Θ' z) ↔ w - z ∈ Λ') ∧ ∀ v (c : ℂ), fderiv ℂ Θ' z v = c • Θ' z → v = 0) →
  (∀ x y : TorusAmbientSpace g, a x = y → ∃ c : ℂ, Θ' y = c • σ ∘ Θ x) → ∃ f : Module.End ℂ (TorusAmbientSpace g), ∀ x y : TorusAmbientSpace g, A.α σ x = y → a x = (f y : TorusAmbientSpace g)
def TorusTateModule (l : ℕ) : Set (ℕ → A.Pt) := {x | x 0 = 0 ∧ ∀ n, l • x (n + 1) = x n}
structure HasRealMultiplication (K : IntermediateField ℚ ℂ) (ι : IntegersInComplex K →+* AddMonoid.End A.Pt) : Prop where
  fin : FiniteDimensional ℚ K
  dim : Module.finrank ℚ K = g
  real : ∀ (s : K →+* ℂ) x, (s x).im = 0
  hom : ∀ t, (∃ f : Module.End ℂ (TorusAmbientSpace g), f.IsSymmetric ∧ ∀ z : TorusAmbientSpace g, ι t z = (f z : TorusAmbientSpace g)) ∧ ∀ σ, Commute (ι t) (A.α σ)
  op : ∀ x, IsOfFinAddOrder x → ∃ S, ∀ σ : ComplexAutomorphismsOver F, Fix S σ.toRingEquiv → A.α σ x = x
def IsPlaneActionOfEmbedding {O : Subring ℂ} (ι : O →+* AddMonoid.End A.Pt) {l : ℕ} [Fact l.Prime] (j : O →+* ℂ_[l])
    (r : ComplexAutomorphismsOver F → Matrix (Fin 2) (Fin 2) ℂ_[l]) : Prop :=
  ∃ c : (ℕ → A.Pt) → Fin 2 → ℂ_[l], Submodule.span ℂ_[l] (c '' A.TorusTateModule l) = ⊤ ∧ ∀ x ∈ A.TorusTateModule l, ‖c x‖ ≤ 1 ∧
    (∀ y ∈ A.TorusTateModule l, c (x + y) = c x + c y) ∧ (∀ t, c (ι t ∘ x) = j t • c x) ∧ ∀ σ, c (A.α σ ∘ x) = r σ *ᵥ c x
end To
variable {F : IntermediateField ℚ Qb} {p : ℕ} [Fact p.Prime] (e : Qb →+* ℂ_[p])
def IsInDecompositionGroup (σ : ComplexAutomorphismsOver F) : Prop := ∀ x y : Qb, (y : ℂ) = σ x → ‖e y‖ = ‖e x‖
def AutomorphismCondition₂ (σ : ComplexAutomorphismsOver F) : Prop := ∀ x y : Qb, (y : ℂ) = σ x → ‖e x‖ ≤ 1 → ‖e y - e x‖ < 1
def NoLineStableUnder {G k : Type} [Field k] (r : G → Matrix (Fin 2) (Fin 2) k) (U : G → Prop) : Prop :=
  ∀ v ≠ 0, ∃ σ, U σ ∧ ∀ c : k, r σ *ᵥ v ≠ c • v
def InertiaFixesTwoPowerTorsion {g : ℕ} (A : To F g) : Prop :=
  ∃ S, ∀ σ : ComplexAutomorphismsOver F, AutomorphismCondition₂ e σ → Fix S σ.toRingEquiv → ∀ (k : ℕ) x, 2 ^ k • x = 0 → A.α σ x = x
def PlaneDeterminedByOnePlace : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]) (F : IntermediateField ℚ Qb) [NumberField F]
  (g g' : ℕ) (A : To F g) (A' : To F g') K K' ι ι' (j : IntegersInComplex K →+* ℂ_[p]) (j' : IntegersInComplex K' →+* ℂ_[p]) r r',
  p ≠ 2 → A.IsAlgebraicAction → A'.IsAlgebraicAction → A.HasRealMultiplication K ι → A'.HasRealMultiplication K' ι' → A.IsPlaneActionOfEmbedding ι j r → A'.IsPlaneActionOfEmbedding ι' j' r' → (∀ σ, IsInDecompositionGroup e σ → r σ = r' σ) →
  (∀ σ, (r σ).det = algebraMap ℚ_[p] _ (cyclotomicCharacter ℂ p σ.toRingEquiv : ℤ_[p]) ∧ (r' σ).det = (r σ).det) →
  (∀ S, NoLineStableUnder r (Fix S ·.toRingEquiv) ∧ NoLineStableUnder r' (Fix S ·.toRingEquiv)) → InertiaFixesTwoPowerTorsion e A → InertiaFixesTwoPowerTorsion e A' →
  (∀ (j₂ : IntegersInComplex K →+* ℂ_[2]) r₂, A.IsPlaneActionOfEmbedding ι j₂ r₂ → NoLineStableUnder r₂ (AutomorphismCondition₂ e)) →
  ∃ S X, IsUnit X ∧ ∀ σ : ComplexAutomorphismsOver F, Fix S σ.toRingEquiv → r' σ * X = X * r σ
end HilbertEigenformVarieties
