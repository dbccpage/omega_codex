import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

def IsTriv (π : Form) : Prop := π.N = 1 ∧ ∀ v : QPlace, π.euler (π.pl v) = 1 - X

structure KatzMeasureTheorem (B : Base p) : Prop where
  isKatz : ∀ (π : Form) S, IsTriv π → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    B.IsKatz false π S (B.P false) (B.katz false π S)
  unique : ∀ (π : Form) S, IsTriv π → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    ∀ θ, B.IsKatz false π S (B.P false) θ → ∀ f, IsFn π.G S f → θ f = B.katz false π S f
  integral : ∀ (π : Form) S, IsTriv π → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) → ∀ f, IsFn π.G S f →
    (∀ g ∈ π.G, f g ∈ WittSubring p) → B.katz false π S f ∈ WittSubring p
  norm : ∀ (π : Form) S, IsTriv π → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    ∀ v ∉ S, ∀ φ, IsFrob π.G v φ → ∀ f, IsFn π.G S f →
    B.katz false π (S ∪ primeOf π.G v) f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katz false π S fun g => f (φ ^ i * g)
  artin : ∀ (G G₁ : Subgroup GQ), G ≤ B.E → G₁ ≤ G → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ∀ (π π₁ : Form) S χ, IsTriv π → IsTriv π₁ → π.G = G → π₁.G = G₁ → B.IsModulus false G S (B.P false) →
      IsChar G S χ → π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G →
        (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
        B.katz false π₁ S χ = u ^ π.N * ∏ i, B.katz false π S (χ * α i)

section cft
variable (K : IntermediateField ℚ Qb)

def galKer [NumberField K] (S : Set (FinitePlaceType K)) : Subgroup K.fixingSubgroup :=
  ((commutator K.fixingSubgroup) ⊔ Subgroup.normalClosure {g : K.fixingSubgroup | ∃ v : QPlace,
    (∀ w ∈ S, v.ideal.under (𝓞 K) ≠ w.asIdeal) ∧ (g : GQ) ∈ v.I}).topologicalClosure

instance galKer_normal [NumberField K] (S : Set (FinitePlaceType K)) : (galKer K S).Normal := by
  unfold galKer
  have : (commutator K.fixingSubgroup ⊔ Subgroup.normalClosure {g : K.fixingSubgroup | ∃ v : QPlace,
    (∀ w ∈ S, v.ideal.under (𝓞 K) ≠ w.asIdeal) ∧ (g : GQ) ∈ v.I}).Normal := Subgroup.sup_normal _ _
  exact Subgroup.is_normal_topologicalClosure _

def IsRec [NumberField K] (S : Set (FinitePlaceType K)) (rec : ArtinAllFieldsProofs.Z.Gal K S ≃* (K.fixingSubgroup ⧸ galKer K S)) : Prop :=
  Continuous rec ∧ Continuous rec.symm ∧
    ∀ w, w ∉ S → ∀ y, ArtinAllFieldsProofs.Z.IsUnif K w y → ∀ (v : QPlace) (φ : GQ) (h : IsFrob K.fixingSubgroup v φ),
      v.ideal.under (𝓞 K) = w.asIdeal → rec (ArtinAllFieldsProofs.Z.cls K S y) = QuotientGroup.mk ⟨φ, h.1⟩

end cft

def GlobalClassFieldTheory : Prop :=
  (∀ (K : IntermediateField ℚ Qb) [NumberField K], IsTotallyComplex K → ∀ S : Set (FinitePlaceType K), S.Finite →
    ∃ rec, IsRec K S rec) ∧
  (∀ (K K₁ : IntermediateField ℚ Qb) [NumberField K] [NumberField K₁] (h : K ≤ K₁), IsTotallyComplex K →
    letI : Algebra K K₁ := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ S : Set (FinitePlaceType K), S.Finite → ∀ rec rec₁, IsRec K S rec → IsRec K₁ (ArtinAllFieldsProofs.Z.above K K₁ S) rec₁ →
      ∃ N, ArtinAllFieldsProofs.Z.IsNorm K K₁ S N ∧ ∀ g (x : GQ) (hx₁ : x ∈ K₁.fixingSubgroup) (hx : x ∈ K.fixingSubgroup),
        rec₁ g = QuotientGroup.mk ⟨x, hx₁⟩ → rec (N g) = QuotientGroup.mk ⟨x, hx⟩) ∧
  (∀ (K : IntermediateField ℚ Qb) [NumberField K], IsTotallyComplex K → ∀ S S' : Set (FinitePlaceType K), S ⊆ S' → S'.Finite →
    ∀ rec rec', IsRec K S rec → IsRec K S' rec' → ∀ (y : (FiniteAdeles₆ K)ˣ) (x : K.fixingSubgroup),
      rec' (ArtinAllFieldsProofs.Z.cls K S' y) = QuotientGroup.mk x → rec (ArtinAllFieldsProofs.Z.cls K S y) = QuotientGroup.mk x)

abbrev fieldE (B : Base p) : IntermediateField ℚ Qb := IntermediateField.fixedField B.E.toSubgroup

def embE (B : Base p) : fieldE B →+* ℂ := Qb.toC.comp (algebraMap (fieldE B) Qb)

def BaseIsNumberField : Prop := ∀ (B : Base p), NumberField (fieldE B)

def StdOfBase : Prop := ∀ (B : Base p) [NumberField (fieldE B)], B.IsStd → ArtinAllFieldsProofs.Z.Std B.ι (fieldE B) (embE B)

def Bridge : Prop := ∀ (B : Base p), B.IsStd → GlobalClassFieldTheory → ArtinAllFieldsProofs.Z.Target → KatzMeasureTheorem B

end ArtinAllFieldsProofs.Z.G
