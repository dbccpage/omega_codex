import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteLevelAlgebraStatement

noncomputable section

namespace PadicSections
namespace G
namespace TraceFormulaParts

open B PadicSections.G.CurveTraceFormula

def Hyps (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (O : Type) [CommRing O] (R : Type) [AddCommGroup R] [Module O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R) : Prop :=
  IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    (l : k) ≠ 0 ∧ twHypS S ∧ S.Nonempty ∧ twFrob Q ph ∧
    (∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R)) ∧
    (∀ g g', twIsConj ph g g' → ∀ v, Φ (ρ g v) = ρ g' (Φ v))

def IsCocycleFrobeniusOperator {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]
    (ph : twT k L A l S ≃+* twT k L A l S) (ρ : Representation O (towerGaloisGroup₂ k L A l S) R)
    (Φ : R ≃ₗ[O] R) (T : Z1 ρ →ₗ[O] Z1 ρ) : Prop :=
  ∀ z g g', twIsConj ph g g' → (T z).1 g' = (Φ.symm : R →ₗ[O] R).dualMap (z.1 g)

def FirstPartProposition : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R),
    Hyps k L A l S O R Q ph ρ Φ →
    {x : HPlace k L | x ∉ S ∧ phFix ph x}.Finite ∧
    ∃ (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
      ∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x)

def SecondPartProposition : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R),
    Hyps k L A l S O R Q ph ρ Φ →
    (Module.Free O (Z1 ρ) ∧ Module.Finite O (Z1 ρ)) ∧ ∃ T : Z1 ρ →ₗ[O] Z1 ρ, IsCocycleFrobeniusOperator ph ρ Φ T

def ThirdPartProposition : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime]
    (S : Set (HPlace k L)) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (R : Type) [AddCommGroup R] [Module O R] [Module.Free O R] [Module.Finite O R]
    (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (Φ : R ≃ₗ[O] R),
    Hyps k L A l S O R Q ph ρ Φ → Module.Free O (Z1 ρ) → Module.Finite O (Z1 ρ) →
    ∀ (T : Z1 ρ →ₗ[O] Z1 ρ), IsCocycleFrobeniusOperator ph ρ Φ T →
    ∀ (W : HPlace k L → towerPlace k L A l S) (gx : HPlace k L → towerGaloisGroup₂ k L A l S),
      (∀ x, x ∉ S → phFix ph x → lies (W x) x ∧ keeps ph (gx x) (W x)) →
    ∀ c : ℕ, 1 ≤ c →
    ∃ (Aa : Type) (_ : CommRing Aa) (_ : IsDomain Aa) (_ : CharZero Aa)
      (_ : Algebra Aa (O ⧸ Ideal.span {(l : O) ^ c}))
      (G : Type) (_ : Group G)
      (P N M : Type) (_ : AddCommGroup P) (_ : Module Aa P) (_ : AddCommGroup N) (_ : Module Aa N)
      (_ : Module.Free Aa N) (_ : Module.Finite Aa N)
      (_ : AddCommGroup M) (_ : Module (O ⧸ Ideal.span {(l : O) ^ c}) M) (_ : Module Aa M)
      (_ : IsScalarTower Aa (O ⧸ Ideal.span {(l : O) ^ c}) M)
      (_ : Module.Free (O ⧸ Ideal.span {(l : O) ^ c}) M)
      (_ : Module.Finite (O ⧸ Ideal.span {(l : O) ^ c}) M)
      (Γ : Subgroup G) (_ : Fintype Γ) (hΓ : Γ.Normal)
      (ρP : Representation Aa G P) (ρN : Representation Aa G N)
      (ρM : Representation (O ⧸ Ideal.span {(l : O) ^ c}) G M)
      (σ : G) (n : Γ → ℕ) (S' : Finset Γ),
      PadicSections.G.ConjugationTraceFormula.FreeOver Γ ρP ∧
      (∀ γ : Γ, LinearMap.trace Aa P (ρP (σ * γ)⁻¹) =
        LinearMap.trace Aa N (ρN (σ * γ)⁻¹) - 1 +
          (open Classical in if ∃ δ : Γ, (δ : G) * (σ * γ) * (δ : G)⁻¹ = σ
            then (Nat.card (PadicSections.G.ConjugationTraceFormula.centralizerIn₂ Γ (σ * γ)) : Aa) else 0)) ∧
      (∀ γ : Γ, (Q : Aa) * (1 - LinearMap.trace Aa N (ρN (σ * γ)⁻¹)) =
        (Nat.card (PadicSections.G.ConjugationTraceFormula.centralizerIn₂ Γ (σ * γ)) : Aa) * (n γ : Aa)) ∧
      PadicSections.G.ConjugationTraceFormula.Reps Γ σ S' ∧
      LinearMap.trace _ M (ρM σ) =
        Ideal.Quotient.mk _ (LinearMap.trace O _ (Φ.symm : R →ₗ[O] R).dualMap) ∧
      LinearMap.trace _ _ (PadicSections.G.ConjugationTraceFormula.conjHom hΓ ρP ρM σ) =
        Ideal.Quotient.mk _ (LinearMap.trace O _ T) ∧
      ∑ s ∈ S', (n s : O ⧸ Ideal.span {(l : O) ^ c}) * LinearMap.trace _ M (ρM (σ * s)) =
        Ideal.Quotient.mk _ (∑ᶠ x ∈ {x : HPlace k L | x ∉ S ∧ phFix ph x},
          LinearMap.trace O _ (dualRep ρ (gx x) ∘ₗ (Φ.symm : R →ₗ[O] R).dualMap))

end TraceFormulaParts
end G
end PadicSections
