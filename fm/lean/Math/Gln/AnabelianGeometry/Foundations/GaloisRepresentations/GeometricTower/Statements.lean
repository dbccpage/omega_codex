import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.SubgroupStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

def PlacesOverFinsetOfPlaces {p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K] (f : Finset (B.HPlace ka K))
    (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'] : Set (HPlace (kk p K) L') :=
  {x | ∃ y ∈ f, x.1.comap (algebraMap K L') = y.1}

def ExistsStableFunctionField : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : Finset (B.HPlace ka K)), 3 ≤ f.card →
  ∀ (H : Subgroup (HE.GK K)), H.Normal → IsOpen (H : Set (HE.GK K)) →
  ∃ (L' : IntermediateField K (HE.Cl K)) (_ : Algebra (kk p K) L'),
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) ∧
    IsAlgClosed (kk p K) ∧ PadicSections.V.IsAlgebraicOverFiniteField (kk p K) ∧ IsFunField (kk p K) L' ∧
    IsAlgClosed (HE.Cl K) ∧ Algebra.IsAlgebraic L' (HE.Cl K) ∧ ((l : kk p K) ≠ 0) ∧
    twHypS (PlacesOverFinsetOfPlaces (p := p) f L') ∧ (PlacesOverFinsetOfPlaces (p := p) f L').Nonempty ∧
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') ∧
    (∀ σ ∈ H, σ ∈ HE.barPart p ⊤ → ∀ x : L', σ (x : HE.Cl K) = x) ∧
    (∀ σ ∈ HE.barPart p ⊤, (∀ x : L', σ (x : HE.Cl K) = x) → σ ∈ H)

def TowerStableUnderGroup : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : Finset (B.HPlace ka K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → IsFunField (kk p K) L' →
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') →
  ∀ (σ : HE.GK K) (x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')), σ (x : HE.Cl K) ∈ twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')

def RestrictsToFrobenius : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (f : Finset (B.HPlace ka K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → IsFunField (kk p K) L' →
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') →
  ∀ (act : HE.GK K →* RingAut (twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'))),
    (∀ σ (x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')), ((act σ x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) : HE.Cl K) = σ (x : HE.Cl K)) →
  ∀ (σ : HE.GK K) (d : ℕ), 1 ≤ d →
    (∀ c : kk p K, σ (c : HE.Cl K) = (c : HE.Cl K) ^ (p ^ d)) → twFrob (p ^ d) (act σ)

def ExistsFrobeniusLift : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∃ ph0 : HE.GK K, ∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka

def ExistsIntegralOrder : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K],
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : Algebra ℤ_[l] O) (_ : Module.Finite ℤ_[l] O) (ι : O →+* EllAdicAlgClosure l),
    Function.Injective ι ∧ (∀ a, ‖ι a‖ ≤ 1) ∧ ∀ σ i i', normalizedRepMatrix j W s σ i i' ∈ Set.range ι

def NormalizedRepTrivialOverTower : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → IsFunField (kk p K) L' →
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') →
  ∀ σ : HE.GK K, (∀ x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'), σ (x : HE.Cl K) = x) → normalizedRepMatrix j W s σ = 1

def TowerRepOpenKernels : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'],
    (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) → IsFunField (kk p K) L' →
    (∀ (σ : HE.GK K) (x : L'), σ (x : HE.Cl K) ∈ L') →
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] (ι : O →+* EllAdicAlgClosure l), Function.Injective ι → (∀ a, ‖ι a‖ ≤ 1) →
  ∀ ρ : Representation O (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) (Fin 2 → O),
    (∀ g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'), ∃ σ : HE.GK K, ∀ x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'), ((g x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) : HE.Cl K) = σ (x : HE.Cl K)) →
    (∀ (g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) σ, (∀ x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'), ((g x : twT (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')) : HE.Cl K) = σ (x : HE.Cl K)) →
      Cmp ι (normalizedRepMatrix j W s σ) (ρ g)) →
  ∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L')), IsOpen (V : Set (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l (PlacesOverFinsetOfPlaces (p := p) f L'))) ∧
    ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin 2 → O))

end G
end PadicSections
