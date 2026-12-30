import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.FixedPlaceStatements
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.RestrictedAutomorphism

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula GeometricTowerFields

def TowerSetupConsequences : Prop :=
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
    TowerSetup j W s f et L' SL O ι ρ act Ψ U Γ lift σΓ ph0 →
    ∀ m : ℕ, 1 ≤ m →
      GeometricPlaceAction.Dat (p := p) L' Γ lift ∧ (∀ a ∈ L', (ph0 ^ m) a ∈ L') ∧
      (∀ a ∈ L', ∃ b ∈ L', (ph0 ^ m) b = a) ∧
      (∀ c : kk p K, ph0 (c : HE.Cl K) = (c : HE.Cl K) ^ Nat.card ka) ∧
      (∀ γ, ∀ a ∈ L', (lift γ * ph0 ^ m) a ∈ L')

end FunctionFieldLFunctionRoots
end G
end PadicSections
