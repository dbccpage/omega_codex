import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Statements

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial

variable (l : ℕ) [Fact l.Prime]

def PadicCyclotomicIntegers (N : ℕ) : Subring (PadicAlgCl l) :=
  Subring.closure (Set.range ((algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom) ∪
    {x | x ^ N = 1})

variable {H : Type} [Group H] [TopologicalSpace H]

def IsRep (Hs : Subgroup H) {n : ℕ} (ρ : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)) :
    Prop :=
  (∀ i j, Continuous fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j) ∧
  ∃ N : ℕ, 1 ≤ N ∧ ∀ h i j, (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl l)) i j ∈ PadicCyclotomicIntegers l N

abbrev SubgroupData (Dat : Set H) (Hs : Subgroup H) : Type := {h : Hs // (h : H) ∈ Dat}

def EigAt {n : ℕ} (io : Qb →+* PadicAlgCl l) (M : Matrix (Fin n) (Fin n) (PadicAlgCl l))
    (A : Multiset Qbˣ) : Prop :=
  M.charpoly = (A.map fun a => X - C (io (a : Qb))).prod

def VirtualEigenvalueFunctions (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) :
    Set (SubgroupData Dat Hs → UnitsGroupRing₂) :=
  {f | (∃ (n m : ℕ) (ρp : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l))
      (ρm : Hs →* Matrix.GeneralLinearGroup (Fin m) (PadicAlgCl l)),
      IsRep l Hs ρp ∧ IsRep l Hs ρm ∧ ∀ h : SubgroupData Dat Hs, ∃ Ap Am : Multiset Qbˣ,
        f h = ofUnitsMultiset Ap - ofUnitsMultiset Am ∧ EigAt l io (ρp h.1⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)) Ap ∧
        EigAt l io (ρm h.1⁻¹ : Matrix (Fin m) (Fin m) (PadicAlgCl l)) Am) ∧
    (∀ h, ∀ y ∈ (f h).coeff.support, (y : Qb) ∈ PP) ∧
    ∃ N : ℕ, 1 ≤ N ∧ ∀ h, groupRingSumHom (f h) ∈ IntermediateField.adjoin ℚ {z : Qb | z ^ N = 1}}

def ResidualEigenvalueFunctions (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) :
    Set (SubgroupData Dat Hs → MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ) :=
  (fun f h => uMap PP (f h)) '' VirtualEigenvalueFunctions l Dat Hs io PP

def IsPowConjClosed (Dat : Set H) : Prop :=
  (∀ h ∈ Dat, ∀ k : ℕ, 1 ≤ k → h ^ k ∈ Dat) ∧ ∀ h ∈ Dat, ∀ g : H, g * h * g⁻¹ ∈ Dat

def R1c : Prop :=
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb), IsPowConjClosed Dat →
    ∀ Hs : Subgroup H, ∃ S : Subring (SubgroupData Dat Hs → UnitsGroupRing₂), (S : Set _) = VirtualEigenvalueFunctions l Dat Hs io PP

def R2c : Prop :=
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb), IsPowConjClosed Dat →
    ∀ (Hs : Subgroup H) (i : ℕ), ∀ f ∈ VirtualEigenvalueFunctions l Dat Hs io PP,
      (fun h => groupRingLambdaCoeff i (f h)) ∈ VirtualEigenvalueFunctions l Dat Hs io PP

def R3c : Prop :=
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb), IsPowConjClosed Dat →
  (∀ (Hs : Subgroup H) (χ : Hs →* Qbˣ), (∃ N : ℕ, 1 ≤ N ∧ ∀ h, χ h ^ N = 1) →
    Continuous (fun h => io (χ h : Qb)) →
    (fun h : SubgroupData Dat Hs => MonoidAlgebra.single (χ h.1⁻¹) (1 : ℤ)) ∈ VirtualEigenvalueFunctions l Dat Hs io PP) ∧
  ∀ (Hs Hs' : Subgroup H) (hle : Hs' ≤ Hs), ∀ f ∈ VirtualEigenvalueFunctions l Dat Hs io PP,
    (fun h : SubgroupData Dat Hs' => f ⟨⟨h.1.1, hle h.1.2⟩, h.2⟩) ∈ VirtualEigenvalueFunctions l Dat Hs' io PP

def EigenvalueFunctionInflation : Prop :=
  ∀ (H' : Type) [Group H'] [TopologicalSpace H'] (Dat' : Set H') (Dat : Set H) (φ : H' →* H)
    (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) (hφ : ∀ h ∈ Dat', φ h ∈ Dat),
    Continuous φ → ∀ (Hs : Subgroup H), ∀ f ∈ VirtualEigenvalueFunctions l Dat Hs io PP,
      (fun h : SubgroupData Dat' (Hs.comap φ) => f ⟨⟨φ h.1.1, h.1.2⟩, hφ _ h.2⟩)
        ∈ VirtualEigenvalueFunctions l Dat' (Hs.comap φ) io PP

open Classical in
def IndF (Dat : Set H) (Hs U : Subgroup H) (f : SubgroupData Dat U → UnitsGroupRing₂) (h : SubgroupData Dat Hs) : UnitsGroupRing₂ :=
  ∑ᶠ o : Quotient (MulAction.orbitRel (Subgroup.zpowers h.1) (Hs ⧸ U.subgroupOf Hs)),
    let c : Hs ⧸ U.subgroupOf Hs := Quotient.out o
    let d : ℕ := Function.minimalPeriod (fun z : Hs ⧸ U.subgroupOf Hs => h.1 • z) c
    let x : Hs := Quotient.out c
    if hy : ((x⁻¹ * h.1 ^ d * x : Hs) : H) ∈ U ∧ ((x⁻¹ * h.1 ^ d * x : Hs) : H) ∈ Dat then
      dRoots d (f ⟨⟨_, hy.1⟩, hy.2⟩) else 0

def R4c : Prop :=
  IsTopologicalGroup H → ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb), IsPowConjClosed Dat →
    ∀ (Hs U : Subgroup H), U ≤ Hs → IsOpen (U : Set H) → (U.subgroupOf Hs).FiniteIndex →
      ∀ f ∈ VirtualEigenvalueFunctions l Dat U io PP, IndF Dat Hs U f ∈ VirtualEigenvalueFunctions l Dat Hs io PP

def R0c : Prop :=
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) (Hs : Subgroup H),
    ∀ f ∈ VirtualEigenvalueFunctions l Dat Hs io PP,
      (∀ (h h' : SubgroupData Dat Hs) (j : ℕ), 1 ≤ j → h'.1 = h.1 ^ j → f h' = groupRingPowerMap j (f h)) ∧
      ∀ (h h' : SubgroupData Dat Hs) (x : Hs), h'.1 = x * h.1 * x⁻¹ → f h' = f h

def R6c : Prop :=
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π : E' →* H),
    Function.Surjective π → Continuous π → IsOpenMap π →
  ∀ (St' C : Subgroup E'), IsOpen (St' : Set E') → C ≤ St' ⊓ π.ker → IsClosed (C : Set E') →
    (∀ s ∈ St', ∀ c ∈ C, s * c * s⁻¹ ∈ C) →
  ∀ (d : ℕ) (ψ : ↥(St' ⊓ π.ker) →* Multiplicative (Fin d → ℤ_[l])), Function.Surjective ψ →
    Continuous ψ → (∀ u, ψ u = 1 ↔ (u : E') ∈ C) →
  ∀ (A : St' → Matrix (Fin d) (Fin d) ℤ_[l]),
    (∀ (s : St') (u v : ↥(St' ⊓ π.ker)), (v : E') = s * u * s⁻¹ →
      Multiplicative.toAdd (ψ v) = (A s).mulVec (Multiplicative.toAdd (ψ u))) →
  ∀ (Dat : Set H) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) (P : H → Polynomial ℤ),
    (∀ h, (P h).Monic) →
    (∀ s : St', π s ∈ Dat → (A s).charpoly = (P (π s)).map (Int.castRingHom ℤ_[l])) →
    ∃ f ∈ VirtualEigenvalueFunctions l Dat (St'.map π) io PP,
      ∀ h, f h = ofMultisetUnits ((P h.1).map (Int.castRingHom Qb)).roots

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
