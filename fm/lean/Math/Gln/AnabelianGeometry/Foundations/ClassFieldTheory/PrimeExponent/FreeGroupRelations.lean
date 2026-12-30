import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.MatrixProducts

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open IsLocalRing
open MarkedProTwoPresentation (PS Un)

abbrev TwoByTwoMatrix₂ (R : Type) : Type := Matrix (Fin 2) (Fin 2) R
abbrev PresentationLetter (a d s : ℕ) : Type := Fin a ⊕ Fin d ⊕ (Fin s × Bool × Bool)
abbrev R0 (O σ τ : Type) [CommRing O] (s : ℕ) : Type := PS (σ ⊕ τ ⊕ (Fin s × Bool × Fin 2 × Fin 2)) O

def UniversalLocalMatrix {O σ τ : Type} [CommRing O] {s : ℕ} (v : Fin s) (β : Bool) : TwoByTwoMatrix₂ (R0 O σ τ s) :=
  1 + Matrix.of fun i j => MvPowerSeries.X (Sum.inr (Sum.inr (v, β, i, j)))

def IsLocallySpecialShape {s : ℕ} {R : Type} [CommRing R] (N : Fin s → ℕ) (A : Fin s → Bool → TwoByTwoMatrix₂ R) : Prop :=
  ∀ v, ∃ (g : GL (Fin 2) R) (b b' : R),
    A v true = (g : TwoByTwoMatrix₂ R) * !![1, 0; b, (N v : R)] * ((g⁻¹ : GL (Fin 2) R) : TwoByTwoMatrix₂ R) ∧
      A v false = (g : TwoByTwoMatrix₂ R) * !![1, 0; b', 1] * ((g⁻¹ : GL (Fin 2) R) : TwoByTwoMatrix₂ R)

def zb {O σ τ ρ : Type} [CommRing O] [IsLocalRing O] (f : PS (σ ⊕ τ ⊕ ρ) O) : PS τ (ResidueField O) :=
  fun m => residue O (MvPowerSeries.coeff (m.mapDomain fun t => Sum.inr (Sum.inl t)) f)

def JacobianPrimeCondition {k τ ι : Type} [Field k] [Fintype τ] [Fintype ι] (f : ι → PS τ k) : Prop :=
  (∀ i, MvPowerSeries.constantCoeff (f i) = 0) ∧ ∀ P : Ideal (PS τ k), P.IsPrime →
    (∀ w : ι → τ, (Matrix.of fun i j => MvPowerSeries.pderiv (R := k) (w j) (f i)).det ∈ P) →
    ringKrullDim (PS τ k ⧸ P) + ((2 * Fintype.card ι : ℕ) : WithBot ℕ∞) < ((Fintype.card τ : ℕ) : WithBot ℕ∞)

variable (l : ℕ) [Fact l.Prime]

def IsCompleteUnramifiedBase (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  maximalIdeal O = Ideal.span {(l : O)} ∧ (l : O) ≠ 0 ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField O)

def PrimeDvdPowImage {O R O' : Type} [CommRing O] [CommRing R] [CommRing O'] [Algebra O R] [Algebra O O']
    (ξ : R →ₐ[O] O') (t : R) (q : ℕ) : Prop := (l : O') ∣ ξ t ^ q

def PowerSeriesRelationsProperty : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (σ τ ι : Type) [Fintype σ] [Fintype τ] [Fintype ι] (s : ℕ) (N : Fin s → ℕ)
  (f : ι → R0 O σ τ s), (∀ v, N v % l = 1) → JacobianPrimeCondition (fun i => zb (f i)) →
  ∃ P : Ideal (R0 O σ τ s), P.IsPrime ∧ (∀ i, f i ∈ P) ∧
    (∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra O S) (ξ : R0 O σ τ s →ₐ[O] S),
      RingHom.ker ξ = P ∧ IsLocallySpecialShape N fun v β => (UniversalLocalMatrix v β).map ξ) ∧
    ringKrullDim (R0 O σ τ s ⧸ P) + ((Fintype.card ι : ℕ) : WithBot ℕ∞) ≤
      ((1 + Fintype.card σ + Fintype.card τ + 3 * s : ℕ) : WithBot ℕ∞) ∧
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (ξ : R0 O σ τ s →ₐ[O] O'),
      (IsLocallySpecialShape N fun v β => (UniversalLocalMatrix v β).map ξ) → (∀ i, ξ (f i) = 0) → P ≤ RingHom.ker ξ

def IsFreeGroupMarking {a d s : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (e : Φ → Fin d → ZMod l)
    (q : Φ → Fin d → Fin d → ZMod l) (t : Φ → Fin d → Fin d → Fin d → ZMod l) : Prop :=
  IsLocallyConstant e ∧ IsLocallyConstant q ∧ IsLocallyConstant t ∧
    (∀ f g, e (f * g) = e f + e g ∧ ∀ i j, q (f * g) i j = q f i j + q g i j + e f i * e g j ∧
      ∀ m, t (f * g) i j m = t f i j m + t g i j m + e f i * q g j m + q f i j * e g m) ∧
    ∀ y i j m, e (x y) i = (if y = Sum.inr (Sum.inl i) then 1 else 0) ∧
      2 * q (x y) i j = e (x y) i * e (x y) j ∧ 4 * t (x y) i j m = e (x y) i * e (x y) j * e (x y) m

def LowRankConeCodimGe {d : ℕ} {κ₁ : Type} [Field κ₁] (ν : ℕ) (ε : Fin d → Fin d → Fin d → κ₁) : Prop :=
  ∀ (κ : Type) [Field κ] [Algebra κ₁ κ] (β : Fin d → κ),
    (Matrix.of fun a b => ∑ m, algebraMap κ₁ κ (ε a m b) * β m).rank < ν →
    ∀ T : Finset (Fin d), AlgebraicIndependent κ₁ (fun i : T => β i) → #T + ν ≤ d

def LR {d y₀ y₁ : ℕ} (ν : ℕ) (q : Fin y₀ → Fin d → Fin d → ZMod l) (t : Fin y₁ → Fin d → Fin d → Fin d → ZMod l) : Prop :=
  ∀ (κ₁ : Type) [Field κ₁] [Algebra (ZMod l) κ₁],
    (∀ μ : Fin y₀ → κ₁, μ ≠ 0 → ν ≤ (Matrix.of fun a b => ∑ i, μ i * algebraMap (ZMod l) κ₁ (q i a b)).rank) ∧
    ∀ μ : Fin y₁ → κ₁, μ ≠ 0 → LowRankConeCodimGe ν fun a m b => ∑ i, μ i * algebraMap (ZMod l) κ₁ (t i a m b)

def IsUniversalFreeGroupRep {O : Type} [CommRing O] [IsLocalRing O] {a d s : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ)
    (χ : Fin a → O) (ρ : Φ →* GL (Fin 2) (R0 O (Fin a) (Fin d × Bool) s)) : Prop :=
  let A : PresentationLetter a d s → TwoByTwoMatrix₂ (R0 O (Fin a) (Fin d × Bool) s) := fun y => (ρ (x y)).1
  let Y : Fin d → TwoByTwoMatrix₂ (R0 O (Fin a) (Fin d × Bool) s) := fun i =>
    !![0, MvPowerSeries.X (Sum.inr (Sum.inl (i, false))); MvPowerSeries.X (Sum.inr (Sum.inl (i, true))), 0]
  Un ρ ∧ (∀ i, A (Sum.inl i) 0 0 = 1 + MvPowerSeries.X (Sum.inl i) ∧ A (Sum.inl i) 0 1 = 0 ∧ A (Sum.inl i) 1 0 = 0 ∧
      (A (Sum.inl i)).det = algebraMap O _ (χ i)) ∧ (∀ i, A (Sum.inr (Sum.inl i)) * (2 - Y i) = 2 + Y i) ∧
    ∀ v β, A (Sum.inr (Sum.inr (v, β, false))) = UniversalLocalMatrix v β ∧
      A (Sum.inr (Sum.inr (v, β, true))) = !![1, 0; 0, -1] * UniversalLocalMatrix v β * !![1, 0; 0, -1]

def fq {R Φ : Type} [CommRing R] [Group Φ] {y₀ y₁ : ℕ} (ρ : Φ →* GL (Fin 2) R) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) :
    Fin y₀ ⊕ Fin y₁ ⊕ Fin y₁ → R :=
  Sum.elim (fun i => (ρ (r₀ i)).1 0 0 - 1) (Sum.elim (fun j => (ρ (r₁ j)).1 0 1) fun j => (ρ (r₁ j)).1 1 0)

def IsMarkedRelationSystem {a d s y₀ y₁ : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) : Prop :=
  IsPresented l Φ x ∅ ∧ ∃ e q t, IsFreeGroupMarking l x e q t ∧ (∀ j, e (r₁ j) = 0 ∧ q (r₁ j) = 0) ∧
    LR l (3 * (y₀ + 2 * y₁) + 2) (fun i => q (r₀ i)) fun j => t (r₁ j)

def MarkingAndUniversalRepOddPrime : Prop := l ≠ 2 → ∀ (a d s : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ), IsPresented l Φ x ∅ →
  (∃ e q t, IsFreeGroupMarking l x e q t) ∧
  (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ χ : Fin a → O, (∀ i, χ i - 1 ∈ maximalIdeal O) → ∃ ρ, IsUniversalFreeGroupRep x χ ρ) ∧
  ∀ e q t, IsFreeGroupMarking l x e q t → (∀ f i j m, t f⁻¹ i j m = - t f m j i) ∧ ∃ σ : Φ →* Φ, Continuous σ ∧ (∀ f, σ (σ f) = f) ∧
    (∀ i, σ (x (Sum.inl i)) = x (Sum.inl i)) ∧ (∀ i, σ (x (Sum.inr (Sum.inl i))) = (x (Sum.inr (Sum.inl i)))⁻¹) ∧
    (∀ v β γ, σ (x (Sum.inr (Sum.inr (v, β, γ)))) = x (Sum.inr (Sum.inr (v, β, !γ)))) ∧
    ∀ f, e (σ f) = - e f ∧ q (σ f) = q f ∧ t (σ f) = - t f

def FX : Prop := l ≠ 2 → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (a d s : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ)
  (χ : Fin a → O) (ρ : Φ →* GL (Fin 2) (R0 O (Fin a) (Fin d × Bool) s)) e q t, IsPresented l Φ x ∅ → IsFreeGroupMarking l x e q t →
  (∀ i, χ i - 1 ∈ maximalIdeal O) → IsUniversalFreeGroupRep x χ ρ → ∀ f : Φ,
    let A := PS (Fin d × Bool) (ResidueField O)
    let Y : Fin d → TwoByTwoMatrix₂ A := fun i => !![0, MvPowerSeries.X (i, false); MvPowerSeries.X (i, true), 0]
    ∀ p p', zb ((ρ f).1 p p') - (1 + ∑ i, (e f i).val • Y i + ∑ i, ∑ j, (q f i j).val • (Y i * Y j) +
      ∑ i, ∑ j, ∑ m, (t f i j m).val • (Y i * Y j * Y m)) p p' ∈ maximalIdeal A ^ 4

def MarkedRelationsRingProperty : Prop := l ≠ 2 → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (a d s y₀ y₁ : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ]
  (x : PresentationLetter a d s → Φ) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) (χ : Fin a → O) (ρ : Φ →* GL (Fin 2) (R0 O (Fin a) (Fin d × Bool) s)),
  IsMarkedRelationSystem l x r₀ r₁ → (∀ i, χ i - 1 ∈ maximalIdeal O) → IsUniversalFreeGroupRep x χ ρ → JacobianPrimeCondition fun i => zb (fq ρ r₀ r₁ i)

def IsAdmissibleRelationPoint {O σ τ Φ O' : Type} [CommRing O] [Group Φ] [CommRing O'] [Algebra O O'] {s y₀ y₁ : ℕ} (N : Fin s → ℕ)
    (ρ : Φ →* GL (Fin 2) (R0 O σ τ s)) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) (ξ : R0 O σ τ s →ₐ[O] O') : Prop :=
  (IsLocallySpecialShape N fun v β => (UniversalLocalMatrix v β).map ξ) ∧ ∀ i, ξ (fq ρ r₀ r₁ i) = 0

def MarkedRelationsPointProperty : Prop := l ≠ 2 → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (a d s y₀ y₁ δ : ℕ) (Φ : Type) [Group Φ] [TopologicalSpace Φ]
  (x : PresentationLetter a d s → Φ) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) (χ : Fin a → O) (N : Fin s → ℕ)
  (ρ : Φ →* GL (Fin 2) (R0 O (Fin a) (Fin d × Bool) s)), IsMarkedRelationSystem l x r₀ r₁ → (∀ i, χ i - 1 ∈ maximalIdeal O) → (∀ v, N v % l = 1) → IsUniversalFreeGroupRep x χ ρ →
  a + s ≤ 1 + y₀ → d + s ≤ δ + y₁ →
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O')
    (_ : Module.Finite O O') (_ : CharZero O') (ξ : R0 O (Fin a) (Fin d × Bool) s →ₐ[O] O') (f : Φ), IsAdmissibleRelationPoint N ρ r₀ r₁ ξ ∧ ξ ((ρ f).1 0 1) ≠ 0) →
  ∃ (n : ℕ) (θ : PS (Fin n) O →ₐ[O] R0 O (Fin a) (Fin d × Bool) s) (Q : Ideal (PS (Fin n) O)), Q.IsPrime ∧
    ringKrullDim (PS (Fin n) O ⧸ Q) ≤ ((1 + 2 * δ : ℕ) : WithBot ℕ∞) ∧ (∀ f i, ∃ t, θ t = (ρ f).1 i i) ∧
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (ξ : R0 O (Fin a) (Fin d × Bool) s →ₐ[O] O'),
      (IsAdmissibleRelationPoint N ρ r₀ r₁ ξ → Q ≤ RingHom.ker (ξ.comp θ)) ∧
      ∀ b : ℕ, 1 ≤ b → (∀ f i, PrimeDvdPowImage l ξ ((ρ f).1 i i - 1) b) → ∀ i, PrimeDvdPowImage l ξ (θ (MvPowerSeries.X i)) b

def MarkedRelationsRingPropertyOfMarking : Prop := MarkedProTwoPresentation.PowerSeriesDimensionFormula → MarkedProTwoPresentation.PowerSeriesPrimeDimensionInfiniteField → MarkingAndUniversalRepOddPrime l → FX l → MarkedRelationsRingProperty l

end PrimeExponentGaloisCohomology
end G
end PadicSections
