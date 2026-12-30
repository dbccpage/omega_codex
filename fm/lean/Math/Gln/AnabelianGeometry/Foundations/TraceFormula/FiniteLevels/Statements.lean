import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.PartStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TraceFormulaFiniteLevelParts

open B PadicSections.G.CurveTraceFormula PadicSections.G.TraceFormulaParts PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

def SmallStableOpenNormalSubgroups : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [TotallyDisconnectedSpace D] (d : ℕ) (x : Fin d → D), PadicSections.G.CgProL l D → PadicSections.G.CgFreeOn l x →
    ∀ α : D ≃* D, Continuous α → Continuous α.symm →
    ∀ V : Subgroup D, IsOpen (V : Set D) →
      ∃ U : Subgroup D, U ≤ V ∧ U.Normal ∧ IsOpen (U : Set D) ∧ Stable α U

def FiniteLevelCocycleTrace : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [TotallyDisconnectedSpace D] (d : ℕ) (x : Fin d → D), PadicSections.G.CgProL l D → PadicSections.G.CgFreeOn l x →
    ∀ (α : D ≃* D) (hα : Continuous α) (hα' : Continuous α.symm)
    (U : Subgroup D) (hN : U.Normal), IsOpen (U : Set D) → ∀ (hS : Stable α U)
    (k : Type) [CommRing k] [Algebra ℤ_[l] k], (∃ c : ℕ, (l : k) ^ c = 0) →
    ∀ (M : Type) [AddCommGroup M] [Module k M] [Module ℤ_[l] M] [IsScalarTower ℤ_[l] k M]
    [Module.Free k M] [Module.Finite k M]
    (ρ : Representation k D M) (Φ : M ≃ₗ[k] M),
    (∀ u ∈ U, ρ u = 1) → (∀ g v, Φ (ρ g v) = ρ (α g) (Φ v)) →
    ∀ T : ContinuousOneCocycles ρ →ₗ[k] ContinuousOneCocycles ρ, (∀ z g, (T z).1 (α g) = Φ (z.1 g)) →
    ∃ (G : Type) (_ : Group G) (P N : Type) (_ : AddCommGroup P) (_ : Module ℤ_[l] P)
      (_ : AddCommGroup N) (_ : Module ℤ_[l] N) (_ : Module.Free ℤ_[l] N)
      (_ : Module.Finite ℤ_[l] N)
      (Γ : Subgroup G) (_ : Fintype Γ) (hΓ : Γ.Normal)
      (ρP : Representation ℤ_[l] G P) (ρN : Representation ℤ_[l] G N) (ρM : Representation k G M)
      (σ : G) (dp : Γ → D),
      FreeOver Γ ρP ∧
      (∀ γ : Γ, LinearMap.trace ℤ_[l] P (ρP (σ * γ)⁻¹) =
        LinearMap.trace ℤ_[l] N (ρN (σ * γ)⁻¹) - 1 +
          (open Classical in if ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ
            then (Nat.card (centralizerIn₂ Γ (σ * γ)) : ℤ_[l]) else 0)) ∧
      ρM σ = (Φ : M →ₗ[k] M) ∧
      (∀ γ : Γ, ρM (σ * γ) = ρ (dp γ) * (Φ : M →ₗ[k] M)) ∧
      Function.Bijective (fun γ : Γ => (dp γ : D ⧸ U)) ∧
      (∀ γ γ' : Γ, (∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ * γ') ↔ TwSim α U (dp γ) (dp γ')) ∧
      (∀ γ : Γ, Nat.card (centralizerIn₂ Γ (σ * γ)) = twistedCentralizerCard α U (dp γ)) ∧
      (∀ (γ : Γ) (m : ℕ), PadicInt.toZModPow m (LinearMap.trace ℤ_[l] N (ρN (σ * γ)⁻¹)) =
        LinearMap.trace (ZMod (l ^ m)) _ (twistedConjAction α hN hS (dp γ) (l ^ m) hα')) ∧
      LinearMap.trace k _ (conjHom hΓ ρP ρM σ) = LinearMap.trace k _ T

def TwistedFrobeniusConjBicontinuous : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∃ α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S, Continuous α ∧ Continuous α.symm ∧
      ∀ g, twIsConj ph g (α g)

def GaloisGroupFreeProL : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)),
    IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
    (l : k) ≠ 0 → twHypS S → S.Nonempty →
    PadicSections.G.CgProL l (towerGaloisGroup₂ k L A l S) ∧ ∃ (d : ℕ) (x : Fin d → towerGaloisGroup₂ k L A l S), PadicSections.G.CgFreeOn l x

def LayerTraceOrbitCount : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S),
    IsAlgClosed k → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
    (l : k) ≠ 0 → twHypS S → S.Nonempty → twFrob Q ph →
    ∀ (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (hα' : Continuous α.symm),
      (∀ g, twIsConj ph g (α g)) →
    ∀ (U : Subgroup (towerGaloisGroup₂ k L A l S)) (hN : U.Normal), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) →
    ∀ (hS : Stable α U)
      (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
      (∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x)) →
    ∀ (g : towerGaloisGroup₂ k L A l S) (m : ℕ),
      (Q : ZMod (l ^ m)) * (1 - LinearMap.trace (ZMod (l ^ m)) _ (twistedConjAction α hN hS g (l ^ m) hα')) =
        (twistedCentralizerCard α U g : ZMod (l ^ m)) *
          (Nat.card {x : HPlace k L // x ∉ S ∧ phFix ph x ∧ TwSim α U (gx x) g} : ZMod (l ^ m))

def dualBaseChangeRep {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (c : ℕ) :
    Representation (O ⧸ Ideal.span {(l : O) ^ c}) (towerGaloisGroup₂ k L A l S)
      (TensorProduct O (O ⧸ Ideal.span {(l : O) ^ c}) (Module.Dual O R)) where
  toFun g := (dualRep ρ g).baseChange _
  map_one' := by simp [LinearMap.baseChange_one]
  map_mul' g h := by simp [LinearMap.baseChange_mul]

def CocycleTraceModPower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R),
    Hyps k L A l S O R Q ph ρ Φ → Module.Free O (Z1 ρ) → Module.Finite O (Z1 ρ) →
    ∀ (T : Z1 ρ →ₗ[O] Z1 ρ), IsCocycleFrobeniusOperator ph ρ Φ T →
    ∀ (α : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S), (∀ g, twIsConj ph g (α g)) →
    ∀ c : ℕ, 1 ≤ c →
      ∃ T' : ContinuousOneCocycles (dualBaseChangeRep ρ c) →ₗ[O ⧸ Ideal.span {(l : O) ^ c}] ContinuousOneCocycles (dualBaseChangeRep ρ c),
        (∀ z g, (T' z).1 (α g) =
          ((Φ.symm : R →ₗ[O] R).dualMap.baseChange (O ⧸ Ideal.span {(l : O) ^ c})) (z.1 g)) ∧
        LinearMap.trace _ _ T' = Ideal.Quotient.mk _ (LinearMap.trace O _ T)

end TraceFormulaFiniteLevelParts
end G
end PadicSections
