import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B Matrix FrattiniFrame

def pm (l : ℕ) [Fact l.Prime] {X : Type} [DecidableEq X] (s : X → X) : Matrix X X ℤ_[l] :=
  fun x y => if x = s y then 1 else 0

def EulerTraceTransport : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F F' ι ι' : Type) [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F']
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (b : F ≃ₜ* F') (σ : ι ≃ ι')
    (ρ : F →* Matrix ι ι ℤ_[l]) (ρ' : F' →* Matrix ι' ι' ℤ_[l]) (α : MulAut F) (α' : MulAut F') (Φ : Matrix ι ι ℤ_[l]),
    (∀ f, ρ' (b f) = reindex σ σ (ρ f)) → (∀ f, α' (b f) = b (α f)) → ∀ c,
    (IsEulerTrace ρ α Φ c → IsEulerTrace ρ' α' (reindex σ σ Φ) c) ∧ ∀ c', IsEulerTrace ρ α Φ c → IsEulerTrace ρ α Φ c' → c = c'

def AtomTraceFunctions : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E' E : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [T2Space E'] [TotallyDisconnectedSpace E'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (pr : E' →* E), Continuous pr → Function.Surjective pr → IsTopologicallyFG₃ pr.ker →
  ∀ (Gb : Type) [Group Gb] [Fintype Gb] [DecidableEq Gb] (ν : pr.ker →* Gb) (sec : Gb → pr.ker),
    (∀ x, ν (sec x) = x) → IsOpen (ν.ker : Set pr.ker) → ∀ ad : E' →* MulAut Gb,
    (∀ e f, ad e (ν f) = ν (MulAut.conjNormal e f)) → ∀ lam : pr.ker →* Matrix Gb Gb ℤ_[l],
    (∀ f, lam f = pm l fun y => ν f * y) →
  ∃ (X : E' → ℤ_[l]) (H : Subgroup E), H.Normal ∧ IsOpen (H : Set E) ∧
    (∀ e, IsEulerTrace lam (MulAut.conjNormal e) (pm l (ad e)) (X e)) ∧ (∀ f ∈ ν.ker, ∀ e, X ((f : E') * e) = X e) ∧
    ∀ (d : ℕ) (s : Fin d → ℕ) (J : Type) [Fintype J] (Φ : J → Fin d → Gb), (∀ i, 1 ≤ s i) →
      (∀ y : E', ∃ σ : Equiv.Perm J, ∀ j i, Φ (σ j) i = ad y (Φ j i)) →
      ∃ f ∈ TT l H, ∀ e, f (pr e) = ∑ g : Gb, ∑ j, ∏ i, X ((sec (Φ j i) : E') * ((sec g : E') * e) ^ s i)

def AuxiliaryStatementTwentyOne : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), twHypS S → S.Nonempty → twFrob Q ph →
    {x : HPlace C.k C.L | x ∉ S ∧ CurveTraceFormula.phFix ph x}.Finite ∧
    (∃ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l S) (gx : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l S),
      ∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) ∧
  ∀ α : MulAut (towerGaloisGroup₂ C.k C.L C.A l S), (∀ g, twIsConj ph g (α g)) →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : towerGaloisGroup₂ C.k C.L C.A l S →* Matrix ι ι ℤ_[l]) (a Φ : Matrix ι ι ℤ_[l]),
    Continuous ρ → IsUnit Φ → (∀ g, Φ * ρ g = ρ (α g) * Φ) → (∀ g, a * ρ g = ρ g * a) → ∀ c, IsEulerTrace ρ α (a * Φ) c →
  ∀ (W : HPlace C.k C.L → towerPlace C.k C.L C.A l S) (gx : HPlace C.k C.L → towerGaloisGroup₂ C.k C.L C.A l S),
    (∀ x, x ∉ S → CurveTraceFormula.phFix ph x → CurveTraceFormula.lies (W x) x ∧ CurveTraceFormula.keeps ph (gx x) (W x)) →
    ∑ᶠ x ∈ {x : HPlace C.k C.L | x ∉ S ∧ CurveTraceFormula.phFix ph x}, trace (a * (ρ (gx x) * Φ)) = (Q : ℤ_[l]) * c

def fixedLayerDegreeZeroTorsion {l : ℕ} (C : Cv l) (S : Set (HPlace C.k C.L)) (U : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S)) : ℕ :=
  letI : Algebra C.k (IntermediateField.fixedField U) :=
    ((algebraMap C.L (IntermediateField.fixedField U)).comp (algebraMap C.k C.L)).toAlgebra
  Nat.card (Pic0Tors C.k (IntermediateField.fixedField U) (ringChar C.k))

def AuxiliaryStatementTwenty : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Q : ℕ) (Gb : Type) [Group Gb] [Fintype Gb] [DecidableEq Gb]
    (S : Bool → Set (HPlace C.k C.L)) (ph : ∀ b, twT C.k C.L C.A l (S b) ≃+* twT C.k C.L C.A l (S b))
    (α : ∀ b, MulAut (towerGaloisGroup₂ C.k C.L C.A l (S b))) (ν : ∀ b, towerGaloisGroup₂ C.k C.L C.A l (S b) →* Gb)
    (lam : ∀ b, towerGaloisGroup₂ C.k C.L C.A l (S b) →* Matrix Gb Gb ℤ_[l]),
    (∀ b, twHypS (S b) ∧ (S b).Nonempty ∧ twFrob Q (ph b) ∧ (∀ g, twIsConj (ph b) g (α b g)) ∧
      Function.Surjective (ν b) ∧ IsOpen ((ν b).ker : Set (towerGaloisGroup₂ C.k C.L C.A l (S b))) ∧
      (∀ g, ν b (α b g) = ν b g) ∧ ∀ g, lam b g = pm l fun y => ν b g * y) →
    (∀ (u : Gb) (s : ℕ), 1 ≤ s → ∃ c, ∀ b, ∃ g, ν b g = u ∧
      IsEulerTrace (lam b) (MulAut.conj g * α b ^ s) (pm l fun y => u * y * u⁻¹) c) →
    ∀ U : Subgroup Gb, fixedLayerDegreeZeroTorsion C (S true) (U.comap (ν true)) = fixedLayerDegreeZeroTorsion C (S false) (U.comap (ν false))

def SameTupleData : Prop :=
  ∀ (l n r m j : ℕ), l.Prime → m ≤ j → ∀ (C : Cv l) (Q Gb : Type) [Group Q] [Group Gb] (S : Fin n → HPlace C.k C.L)
    (P : Bool → Fin r → HPlace C.k C.L) (nuS : Bool → towerGaloisGroup₂ C.k C.L C.A l (Set.range S) →* Q)
    (ν : ∀ b, towerGaloisGroup₂ C.k C.L C.A l (labelledPlaces S (P b)) →* Gb) (κ : Gb →* Q) (Z : Fin (n + r) → Subgroup Gb),
    twHypS (Set.range S) → (∀ b, Function.Surjective (ν b) ∧ (ν b).ker = frattiniSeries₂ _ l j ∧
      (∃ q : Q, ∀ σ τ, IsRes l σ τ → nuS b τ = q * κ (ν b σ) * q⁻¹) ∧
      ∀ i, ∃ (W : towerPlace C.k C.L C.A l (labelledPlaces S (P b))) (d : Gb), CurveTraceFormula.lies W (Fin.append S (P b) i) ∧
        (twStab W).map (ν b) = MulAut.conj d • Z i) →
    (∀ U : Subgroup Gb, fixedLayerDegreeZeroTorsion C _ (U.comap (ν true)) = fixedLayerDegreeZeroTorsion C _ (U.comap (ν false))) →
    LabelledGroupData.Same (dat C.k C.L C.A l m 0 j S (nuS true) 1 (P true)) (dat C.k C.L C.A l m 0 j S (nuS false) 1 (P false))

end MultiplicityOne₂
end G
end PadicSections
