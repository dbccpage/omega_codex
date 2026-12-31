import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields

def normalizedRepMatrix {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (σ : HE.GK C) : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l) :=
  ((s σ)⁻¹ : (EllAdicAlgClosure l)ˣ).1 • (W σ : Matrix (Fin 2) (Fin 2) E).map j

def TowerSetupOpen {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ)
    (f : Finset (B.HPlace ka K)) (et : HE.GK K →* (PadicAlgCl l)ˣ)
    (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'] (SL : Set (HPlace (kk p K) L'))
    (O : Type) [CommRing O] (ι : O →+* EllAdicAlgClosure l) (ρ : Representation O (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL) (Fin 2 → O))
    (act : HE.GK K →* RingAut (twT (kk p K) L' (HE.Cl K) l SL)) (Ψ : HE.GK K →* ((Fin 2 → O) ≃ₗ[O] (Fin 2 → O)))
    (U : Subgroup (HE.GK K)) (Γ : Type) [Group Γ] (lift : Γ → HE.GK K) (σΓ : Γ ≃* Γ)
    (ph0 : HE.GK K) : Prop :=
  (∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c) ∧
  SL = {x | ∃ y ∈ f, x.1.comap (algebraMap K L') = y.1} ∧
  IsAlgClosed (kk p K) ∧ PadicSections.V.IsAlgebraicOverFiniteField (kk p K) ∧ IsFunField (kk p K) L' ∧
  IsAlgClosed (HE.Cl K) ∧ Algebra.IsAlgebraic L' (HE.Cl K) ∧ ((l : kk p K) ≠ 0) ∧
  twHypS SL ∧ SL.Nonempty ∧
  Function.Injective ι ∧ (∀ a, ‖ι a‖ ≤ 1) ∧
  (∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL), IsOpen (V : Set (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL)) ∧
    ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin 2 → O))) ∧
  (∀ σ (x : twT (kk p K) L' (HE.Cl K) l SL), ((act σ x : twT (kk p K) L' (HE.Cl K) l SL) : HE.Cl K) = σ (x : HE.Cl K)) ∧
  (∀ (g : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL) σ, (∀ x : twT (kk p K) L' (HE.Cl K) l SL, ((g x : twT (kk p K) L' (HE.Cl K) l SL) : HE.Cl K) = σ (x : HE.Cl K)) →
    Cmp ι (normalizedRepMatrix j W s σ) (ρ g)) ∧
  (∀ σ, Cmp ι (normalizedRepMatrix j W s σ) (Ψ σ)) ∧
  (∀ σ g g', twIsConj (act σ) g g' → ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v)) ∧
  (∀ σ g, ∃ g', twIsConj (act σ) g g') ∧
  IsOpen (U : Set (HE.GK K)) ∧ (∀ u ∈ U, u ∈ HE.barPart p ⊤) ∧ (∀ u ∈ U, et u = 1) ∧
  (∀ u ∈ U, ∀ x : L', u (x : HE.Cl K) = x) ∧
  (∀ σ ∈ HE.barPart p ⊤, (∀ x : L', σ (x : HE.Cl K) = x) → σ ∈ U) ∧
  (∀ u ∈ U, ∃ g0 : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL, ∀ x, act u x = g0 x) ∧
  (∀ γ, lift γ ∈ HE.barPart p ⊤) ∧ (∀ σ ∈ HE.barPart p ⊤, ∃ γ, (lift γ)⁻¹ * σ ∈ U) ∧
  (∀ γ δ, (lift γ)⁻¹ * lift δ ∈ U → γ = δ) ∧
  (∀ γ δ, (lift (γ * δ))⁻¹ * (lift γ * lift δ) ∈ U) ∧
  (∀ γ, (lift (σΓ γ))⁻¹ * (ph0 * lift γ * ph0⁻¹) ∈ U) ∧
  ∀ m : ℕ, 1 ≤ m → ∀ γ, twFrob (Nat.card ka ^ m) (act (lift γ * ph0 ^ m))

def EquivariantTraceFormula : Prop :=
  CurveTraceFormula.Stmt →
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (G : Type) [Group G]
    (act : G →* RingAut (twT k L A l S)) (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin 2 → O))
    (Ψ : G →* ((Fin 2 → O) ≃ₗ[O] (Fin 2 → O))),
    IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
    (l : k) ≠ 0 → twHypS S → S.Nonempty →
    (∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin 2 → O))) →
    (∀ σ g g', twIsConj (act σ) g g' → ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v)) →
    (∀ σ g, ∃ g', twIsConj (act σ) g g') →
    (∀ v : Module.Dual O (Fin 2 → O), (∀ g, dualRep ρ g v = v) → v = 0) →
    ∃ (r : ℕ) (ta : G →* Matrix.GeneralLinearGroup (Fin r) O),
      (∀ σ (g0 : towerGaloisGroup₂ k L A l S), (∀ x, act σ x = g0 x) → (∀ v, Ψ σ v = ρ g0 v) → ta σ = 1) ∧
      ∀ σ (Q : ℕ), twFrob Q (act σ) →
        {x : HPlace k L | x ∉ S ∧ phFix (act σ) x}.Finite ∧
        (∃ (Wp : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
          ∀ x, x ∉ S → phFix (act σ) x → lies (Wp x) x ∧ keeps (act σ) (gx x) (Wp x)) ∧
        ∀ (Wp : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
          (∀ x, x ∉ S → phFix (act σ) x → lies (Wp x) x ∧ keeps (act σ) (gx x) (Wp x)) →
          ∑ᶠ x ∈ {x : HPlace k L | x ∉ S ∧ phFix (act σ) x},
              LinearMap.trace O _ (dualRep ρ (gx x) ∘ₗ
                ((Ψ σ).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)).dualMap) =
            -((Q : O) * Matrix.trace (ta σ : Matrix (Fin r) (Fin r) O))

def ExistsTowerSetupOpen : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    3 ≤ f.card → IsHecke f ch → GalOf pi f ch et →
    ∃ (L' : IntermediateField K (HE.Cl K)) (_ : Algebra (kk p K) L') (SL : Set (HPlace (kk p K) L'))
      (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
      (_ : Algebra ℤ_[l] O) (_ : Module.Finite ℤ_[l] O) (ι : O →+* EllAdicAlgClosure l)
      (ρ : Representation O (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL) (Fin 2 → O))
      (act : HE.GK K →* RingAut (twT (kk p K) L' (HE.Cl K) l SL)) (Ψ : HE.GK K →* ((Fin 2 → O) ≃ₗ[O] (Fin 2 → O)))
      (U : Subgroup (HE.GK K)) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (lift : Γ → HE.GK K)
      (σΓ : Γ ≃* Γ) (ph0 : HE.GK K),
      TowerSetupOpen j W s f et L' SL O ι ρ act Ψ U Γ lift σΓ ph0

def FixedPlaceTraceCountOpen : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    3 ≤ f.card → IsHecke f ch → GalOf pi f ch et →
  ∀ (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'] (SL : Set (HPlace (kk p K) L'))
    (O : Type) [CommRing O] (ι : O →+* EllAdicAlgClosure l) (ρ : Representation O (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL) (Fin 2 → O))
    (act : HE.GK K →* RingAut (twT (kk p K) L' (HE.Cl K) l SL)) (Ψ : HE.GK K →* ((Fin 2 → O) ≃ₗ[O] (Fin 2 → O)))
    (U : Subgroup (HE.GK K)) (Γ : Type) [Group Γ] [Fintype Γ] (lift : Γ → HE.GK K) (σΓ : Γ ≃* Γ)
    (ph0 : HE.GK K),
    TowerSetupOpen j W s f et L' SL O ι ρ act Ψ U Γ lift σΓ ph0 →
    ∀ m : ℕ, 1 ≤ m → ∀ (Wp : Γ → HPlace (kk p K) L' → towerPlace (kk p K) L' (HE.Cl K) l SL) (gx : Γ → HPlace (kk p K) L' → towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL),
      (∀ γ x, x ∉ SL → phFix (act (lift γ * ph0 ^ m)) x →
        lies (Wp γ x) x ∧ keeps (act (lift γ * ph0 ^ m)) (gx γ x) (Wp γ x)) →
      tS pi f (y0 j W s) ch m * (Fintype.card Γ : EllAdicAlgClosure l) =
        ∑ γ : Γ, (et (lift γ * ph0 ^ m) : EllAdicAlgClosure l) *
          ι (∑ᶠ x ∈ {x : HPlace (kk p K) L' | x ∉ SL ∧ phFix (act (lift γ * ph0 ^ m)) x},
            LinearMap.trace O _ (dualRep ρ (gx γ x) ∘ₗ
              ((Ψ (lift γ * ph0 ^ m)).symm : (Fin 2 → O) →ₗ[O] (Fin 2 → O)).dualMap))

def DualInvariantsVanishOpen : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    3 ≤ f.card → IsHecke f ch → GalOf pi f ch et →
  ∀ (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L'] (SL : Set (HPlace (kk p K) L'))
    (O : Type) [CommRing O] (ι : O →+* EllAdicAlgClosure l) (ρ : Representation O (towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL) (Fin 2 → O))
    (act : HE.GK K →* RingAut (twT (kk p K) L' (HE.Cl K) l SL)) (Ψ : HE.GK K →* ((Fin 2 → O) ≃ₗ[O] (Fin 2 → O)))
    (U : Subgroup (HE.GK K)) (Γ : Type) [Group Γ] [Fintype Γ] (lift : Γ → HE.GK K) (σΓ : Γ ≃* Γ)
    (ph0 : HE.GK K),
    TowerSetupOpen j W s f et L' SL O ι ρ act Ψ U Γ lift σΓ ph0 →
    ∀ v : Module.Dual O (Fin 2 → O), (∀ g, dualRep ρ g v = v) → v = 0

end FunctionFieldLFunctionRoots
end G
end PadicSections
