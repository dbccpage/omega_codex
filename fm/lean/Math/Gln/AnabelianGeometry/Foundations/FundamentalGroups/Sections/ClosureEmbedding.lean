import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.BirationalForm

noncomputable section

namespace PadicSections
namespace G
namespace RationalSubfieldSection

open HR B

variable (K : Type) [Field K]

abbrev Lr : Type := RatFunc (HE.Cl K)

abbrev RationalFunctionFieldClosure : Type := AlgebraicClosure (Lr K)

variable {K}

def SeparableConjugatesSubfield {T : Type} [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) : Subfield (RationalFunctionFieldClosure K) :=
  ⨅ σ : (RationalFunctionFieldClosure K) ≃ₐ[Lr K] (RationalFunctionFieldClosure K),
    ((separableClosure (Lr K) (RationalFunctionFieldClosure K)).toSubfield ⊓
      (algebraMap T (AlgebraicClosure T)).fieldRange.comap Em0).comap σ.toRingHom

theorem mem_Tc_iff_conjugates {T : Type} [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (x : RationalFunctionFieldClosure K) :
    x ∈ SeparableConjugatesSubfield Em0 ↔ ∀ σ : (RationalFunctionFieldClosure K) ≃ₐ[Lr K] (RationalFunctionFieldClosure K), σ x ∈ separableClosure (Lr K) (RationalFunctionFieldClosure K) ∧
      Em0 (σ x) ∈ (algebraMap T (AlgebraicClosure T)).fieldRange := by
  simp only [SeparableConjugatesSubfield, Subfield.mem_iInf, Subfield.mem_comap, Subfield.mem_inf]
  rfl

def TcI {T : Type} [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)) :
    IntermediateField (Lr K) (RationalFunctionFieldClosure K) :=
  (SeparableConjugatesSubfield Em0).toIntermediateField (fun y => by
    rw [mem_Tc_iff_conjugates]
    intro σ
    rw [AlgEquiv.commutes]
    exact ⟨IntermediateField.algebraMap_mem _ y, ⟨φ0 y, (hφ y).symm⟩⟩)

def closureEmbeddingMap {T : Type} [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)) :
    TcI Em0 φ0 hφ →+* T :=
  (algebraMap T (AlgebraicClosure T)).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((Em0.comp (TcI Em0 φ0 hφ).val.toRingHom).codRestrict _ (fun x =>
      (((mem_Tc_iff_conjugates Em0 x).1 x.2) 1).2))

theorem algebraMap_closureEmbeddingMap {T : Type} [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)) (x : TcI Em0 φ0 hφ) :
    algebraMap T (AlgebraicClosure T) (closureEmbeddingMap Em0 φ0 hφ x) = Em0 (x : RationalFunctionFieldClosure K) := by
  have h1 := (algebraMap T (AlgebraicClosure T)).rangeRestrictFieldEquiv.apply_symm_apply
    ⟨Em0 (x : RationalFunctionFieldClosure K), (((mem_Tc_iff_conjugates Em0 x).1 x.2) 1).2⟩
  exact congrArg Subtype.val h1

end RationalSubfieldSection
end G
end PadicSections

namespace PadicSections
namespace G
namespace RationalSubfieldSection

open HR B

def RationalFieldClosureEmbedding : Prop :=
  ∀ (K : Type) [Field K] (T : Type) [Field T] [Algebra (HE.Cl K) T] (f : T),
    (∀ c : HE.Cl K, f ≠ algebraMap (HE.Cl K) T c) →
    ∃ (φ0 : Lr K →+* T) (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T), φ0 RatFunc.X = f ∧
      (∀ c : HE.Cl K, φ0 (algebraMap (HE.Cl K) (Lr K) c) = algebraMap (HE.Cl K) T c) ∧
      ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)

def RootExistence : Prop :=
  ∀ (K : Type) [Field K] (T : Type) [Field T] [Algebra (HE.Cl K) T] (l : ℕ), l.Prime →
    (l : HE.Cl K) ≠ 0 → (∀ x : T, ∃ r : T, r ^ l = x) →
  ∀ (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)),
    ∀ z : TcI Em0 φ0 hφ, ∃ r : TcI Em0 φ0 hφ, r ^ l = z

def TowerIsGalois : Prop :=
  ∀ (K : Type) [Field K] (T : Type) [Field T] (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)),
    IsGalois (Lr K) (TcI Em0 φ0 hφ)

def TowersContainedInRootClosedField : Prop :=
  ∀ (K : Type) [Field K] (T : Type) [Field T] (l : ℕ), l.Prime → (l : HE.Cl K) ≠ 0 →
  ∀ (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)),
    (∀ z : TcI Em0 φ0 hφ, ∃ r : TcI Em0 φ0 hφ, r ^ l = z) →
    (∀ S : Set (HPlace (HE.Cl K) (Lr K)), twT (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l S ≤ TcI Em0 φ0 hφ) ∧
    ∀ L' : IntermediateField (Lr K) (RationalFunctionFieldClosure K), L' ≤ TcI Em0 φ0 hφ → FiniteDimensional (Lr K) L' →
      ∀ y ∈ SecGc.cuspFreeTowerOverLayer (K := K) l L', (y : RationalFunctionFieldClosure K) ∈ TcI Em0 φ0 hφ

def SectionKeepingSubfield : Prop :=
  ∀ (K : Type) [Field K] (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T)),
    (∀ g (x : HE.Cl K), s g (algebraMap (HE.Cl K) T x) = algebraMap (HE.Cl K) T (g x)) →
  ∀ f : T, (∀ g, s g f = f) →
  ∀ (Em0 : RationalFunctionFieldClosure K →+* AlgebraicClosure T) (φ0 : Lr K →+* T)
    (hφ : ∀ y, Em0 (algebraMap (Lr K) (RationalFunctionFieldClosure K) y) = algebraMap T _ (φ0 y)),
    φ0 RatFunc.X = f → (∀ c : HE.Cl K, φ0 (algebraMap (HE.Cl K) (Lr K) c) = algebraMap (HE.Cl K) T c) →
    ∃ ps : HE.GK K → (TcI Em0 φ0 hφ ≃+* TcI Em0 φ0 hφ),
      (∀ g z, closureEmbeddingMap Em0 φ0 hφ (ps g z) = s g (closureEmbeddingMap Em0 φ0 hφ z)) ∧
      ∀ g (y : Lr K), ∃ y' : Lr K, ps g (algebraMap (Lr K) _ y) = algebraMap (Lr K) _ y'

def a4 {K : Type} [Field K] (la : HE.Cl K) : Fin 4 → Option (HE.Cl K) :=
  ![some 0, some 1, none, some la]

def FourCuspGenusZeroCurve : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → B.IsFunField ka K →
  ∀ la : HE.Cl K, la ≠ 0 → la ≠ 1 →
    ∃ S : Fin 4 → HPlace (HE.Cl K) (Lr K), (∀ i, OverPt (a4 la i) (S i)) ∧
      IsHyperbolicCurveData (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) 0 S

def FourPointedLineNoModel : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → B.IsFunField ka K →
  ∀ la : HE.Cl K, la ∉ kF (K := K) p →
  ∀ S : Fin 4 → HPlace (HE.Cl K) (Lr K), (∀ i, OverPt (a4 la i) (S i)) →
    ¬ CurveSolutionUniqueness.HasModel p (Lr K) S

def ExistsNonconstantInClosure : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    p.Prime → B.IsFunField ka K → ∃ la : HE.Cl K, la ∉ kF (K := K) p

def ComapValuationLtOne₂ : Prop :=
  ∀ (F E : Type) [Field F] [Field E] (φ : F →+* E) (V : ValuationSubring E) (x : F),
    (V.comap φ).valuation x < 1 ↔ V.valuation (φ x) < 1

end RationalSubfieldSection
end G
end PadicSections
