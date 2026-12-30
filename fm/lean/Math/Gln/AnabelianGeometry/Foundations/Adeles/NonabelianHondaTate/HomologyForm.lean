import Gln.AnabelianGeometry.Foundations.Combinatorics.IntegralTraces.PointsFromChains
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.IdelicStatements
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData

namespace PadicSections
namespace G

open Classical

section NhtH1

variable {Ga XX : Type} [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga] [MulAction Ga XX]

def inertiaOffOrbits (N : Subgroup Ga) (c : XX → Ga) (T : Set XX) : Set Ga :=
  {a | ∃ x : XX, (∀ t ∈ T, ∀ n ∈ N, x ≠ (n : Ga) • t) ∧
    a ∈ (Subgroup.zpowers (c x)).topologicalClosure}

def semidirectConj₂ (ph : Ga ≃ₜ* Ga) (g : Ga) (j : ℤ) : Ga →* Ga :=
  (ph.toMulEquiv ^ (-j) : MulAut Ga).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom

def PreservesSubgroupAndSet (σ : Ga →* Ga) (N : Subgroup Ga) (Kl : Set Ga) : Prop :=
  Continuous σ ∧ (∀ a ∈ N, σ a ∈ N) ∧ ∀ a ∈ Kl, σ a ∈ Kl

def pullbackCharacters (l : ℕ) [Fact l.Prime] (N : Subgroup Ga) (Kl : Set Ga) (σ : Ga →* Ga)
    (hσ : PreservesSubgroupAndSet σ N Kl) : posX l N Kl →ₗ[ℤ_[l]] posX l N Kl where
  toFun ch := ⟨fun a => ch.1 ⟨σ a, hσ.2.1 a a.2⟩, by
    refine ⟨ch.2.1.comp (Continuous.subtype_mk (hσ.1.comp continuous_subtype_val) _),
      fun a b => ?_, fun a ha => ch.2.2.2 ⟨_, _⟩ (hσ.2.2 a ha)⟩
    have : (⟨σ ((a * b : N) : Ga), hσ.2.1 _ (a * b).2⟩ : N) =
        ⟨σ a, hσ.2.1 a a.2⟩ * ⟨σ b, hσ.2.1 b b.2⟩ := by
      apply Subtype.ext; simp only [Subgroup.coe_mul, map_mul]
    simp only
    rw [this, ch.2.2.1]⟩
  map_add' u v := rfl
  map_smul' t u := rfl

def semidirectAction₂ (Ph : Equiv.Perm XX) (g : Ga) (j : ℤ) (x : XX) : XX := g • (Ph ^ j) x

def fixedOrbits (N : Subgroup Ga) (f : XX → XX) : Set (Quotient (MulAction.orbitRel N XX)) :=
  {O | ∀ x : XX, (Quotient.mk _ x : Quotient (MulAction.orbitRel N XX)) = O →
    (Quotient.mk _ (f x) : Quotient (MulAction.orbitRel N XX)) = O}

noncomputable def inverseRootPowerSum (P : Polynomial ℤ) (i : ℕ) : ℂ :=
  ((P.map (Int.castRingHom ℂ)).roots.map fun r => r⁻¹ ^ i).sum

def LefschetzCondition (p q : ℕ) (c : XX → Ga) (ph : Ga ≃ₜ* Ga) (Ph : Equiv.Perm XX) (N : Subgroup Ga)
    (g : Ga) (j : ℕ) (P : Polynomial ℤ) : Prop :=
  ∃ hσ : PreservesSubgroupAndSet (semidirectConj₂ ph g j) N (inertiaOffOrbits N c ∅),
    (∀ (l : ℕ) (_ : Fact l.Prime), l ≠ p →
      ∃ (_ : Module.Free ℤ_[l] (posX l N (inertiaOffOrbits N c ∅)))
        (_ : Module.Finite ℤ_[l] (posX l N (inertiaOffOrbits N c ∅))),
        Module.finrank ℤ_[l] (posX l N (inertiaOffOrbits N c ∅)) = P.natDegree ∧
        (LinearMap.charpoly (((q ^ j : ℕ) : ℤ_[l]) • pullbackCharacters l N (inertiaOffOrbits N c ∅) _ hσ)).reverse
          = P.map (Int.castRingHom ℤ_[l]) ∧
        ∀ (a : ℕ) (f : N →* Multiplicative (ZMod (l ^ a))), IsOpen (f.ker : Set N) →
          (∀ n : N, (n : Ga) ∈ inertiaOffOrbits N c ∅ → f n = 1) →
          ∃ ch : posX l N (inertiaOffOrbits N c ∅), ∀ n : N,
            Multiplicative.toAdd (f n) = PadicInt.toZModPow a (ch.1 n)) ∧
    ∀ i : ℕ, 1 ≤ i → (fixedOrbits N (semidirectAction₂ Ph g j)^[i]).Finite ∧
      ((fixedOrbits N (semidirectAction₂ Ph g j)^[i]).ncard : ℂ) = 1 + ((q ^ j : ℕ) : ℂ) ^ i - inverseRootPowerSum P i

def HasWeilReciprocalRoots (Q : ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ r ∈ (P.map (Int.castRingHom ℂ)).roots, ‖r‖ = (Q : ℝ) ^ (-(1 / 2 : ℝ))

noncomputable def inertiaExponent (N : Subgroup Ga) (c : XX → Ga) (x : XX) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ c x ^ n ∈ N}

noncomputable def characterResidue (N : Subgroup Ga) (c : XX → Ga) {m : ℕ}
    (ch : N →* Multiplicative (ZMod m)) (x : XX) : ZMod m :=
  if h : c x ^ inertiaExponent N c x ∈ N then Multiplicative.toAdd (ch ⟨_, h⟩) else 0

def ResidueCondition (p : ℕ) (c : XX → Ga) (N : Subgroup Ga) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Nat.Coprime m p → ∀ T : Finset XX,
    (∀ t ∈ T, ∀ t' ∈ T, ∀ n ∈ N, (n : Ga) • t = t' → t = t') →
    Set.range (fun ch : {ch : N →* Multiplicative (ZMod m) // IsOpen (ch.ker : Set N) ∧
        ∀ n : N, (n : Ga) ∈ inertiaOffOrbits N c (T : Set XX) → ch n = 1} =>
      fun x : T => characterResidue N c ch.1 x) = {v | ∑ x, v x = 0}

end NhtH1

section EpsilonCondition

variable {F Om Pl : Type} {R : Pl → Type} [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

def HasDegreeLeadingCoeff (Q g : ℕ) (P : Polynomial ℤ) : Prop :=
  P.natDegree = 2 * g ∧ P.leadingCoeff = (Q : ℤ) ^ g

def EpsilonCondition (A : IdeleCharacterData F Om Pl R) (g : ℕ) : Prop :=
  ∀ ch ∈ A.CC, ¬ IsTrivialInDegreeZero (F := F) ch → ∀ T, IsIdeleCharConductor ch T → ∃ de : ℤ,
    effectiveDivisorCharSum₂ (F := F) ch T de ≠ 0 ∧ (∀ i : ℤ, de < i → effectiveDivisorCharSum₂ (F := F) ch T i = 0) ∧
    (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) / ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T)) ≠ 0 ∧
    IsIntegral ℤ (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) /
      ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T)) ∧
    IsIntegral ℤ (effectiveDivisorCharSum₂ (F := F) ch T de * (constantFieldCard (F := F) : Om) /
      ((constantFieldCard (F := F) : Om) ^ g * localGaussSumProduct A.ps ch T))⁻¹

end EpsilonCondition

def NonabelianHondaTateHomology : Prop :=
  ∀ (k Ga XX : Type) [Field k] [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (V : FrobeniusGroupData k Ga XX) (l : ℕ) (_ : Fact l.Prime), l ≠ V.p →
    (∀ N : Subgroup Ga, IsOpen (N : Set Ga) → ∀ (g : Ga) (j : ℕ), 1 ≤ j →
      N.map (semidirectConj₂ V.ph g j) = N → ∃ (gN : ℕ) (P : Polynomial ℤ),
        LefschetzCondition V.p V.q V.c V.ph V.Ph N g j P ∧ HasWeilReciprocalRoots (V.q ^ j) P ∧ HasDegreeLeadingCoeff (V.q ^ j) gN P) →
    (∀ N : Subgroup Ga, IsOpen (N : Set Ga) → ResidueCondition V.p V.c N) →
    (∀ (N : Subgroup Ga) (j : ℕ), V.Lev N j → ∀ (gN : ℕ) (P : Polynomial ℤ),
      LefschetzCondition V.p V.q V.c V.ph V.Ph N 1 j P → HasDegreeLeadingCoeff (V.q ^ j) gN P →
      ∀ D : V.LevelResidueFieldData N j (PadicAlgCl l), (∀ ch' ∈ D.A.CC, ∃ T, IsIdeleCharConductor ch' T) → EpsilonCondition D.A gN) →
    V.EveryLevelHasCoreData (PadicAlgCl l)

end G
end PadicSections
