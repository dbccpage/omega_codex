import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.KroneckerEigenvalues

noncomputable section

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open HR Polynomial Matrix

variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H]

theorem ofUnitsMultiset_add (A B : Multiset Qbˣ) : ofUnitsMultiset (A + B) = ofUnitsMultiset A + ofUnitsMultiset B := by
  simp [ofUnitsMultiset, Multiset.map_add, Multiset.sum_add]

theorem ofUnitsMultiset_singleton_one : ofUnitsMultiset ({1} : Multiset Qbˣ) = 1 := by
  simp [ofUnitsMultiset, MonoidAlgebra.one_def]

theorem ofUnitsMultiset_bind_mul (A B : Multiset Qbˣ) :
    ofUnitsMultiset (A.bind fun a => B.map (a * ·)) = ofUnitsMultiset A * ofUnitsMultiset B := by
  induction A using Multiset.induction_on with
  | empty => simp [ofUnitsMultiset]
  | cons a A ih =>
    rw [Multiset.cons_bind, ofUnitsMultiset_add, ih, ← Multiset.singleton_add,
      ofUnitsMultiset_add (A := {a}), add_mul]
    congr 1
    simp only [ofUnitsMultiset, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_map,
      Function.comp_def]
    rw [Multiset.sum_map_mul_left.symm]
    congr 1
    apply Multiset.map_congr rfl
    intro b _
    rw [MonoidAlgebra.single_mul_single, one_mul]

def isRealisedByRep (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (g : SubgroupData Dat Hs → UnitsGroupRing₂) : Prop :=
  ∃ (n : ℕ) (ρ : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l)), IsRep l Hs ρ ∧
    ∀ h : SubgroupData Dat Hs, ∃ A : Multiset Qbˣ, g h = ofUnitsMultiset A ∧
      EigAt l io (ρ h.1⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)) A

theorem isRealisedByRep_one (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l) :
    isRealisedByRep l Dat Hs io 1 := by
  refine ⟨1, 1, isRep_trivial l 1, fun h => ⟨{1}, ?_, ?_⟩⟩
  · rw [ofUnitsMultiset_singleton_one]; rfl
  · exact eigAt_one l io

theorem isRealisedByRep_add (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (g g' : SubgroupData Dat Hs → UnitsGroupRing₂) (hg : isRealisedByRep l Dat Hs io g)
    (hg' : isRealisedByRep l Dat Hs io g') : isRealisedByRep l Dat Hs io (g + g') := by
  obtain ⟨n, ρ, hρ, hA⟩ := hg
  obtain ⟨m, σ, hσ, hB⟩ := hg'
  refine ⟨n + m, repBlockSum l ρ σ, isRep_blk l ρ σ hρ hσ, fun h => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hA h
  obtain ⟨B, hB1, hB2⟩ := hB h
  refine ⟨A + B, ?_, ?_⟩
  · rw [Pi.add_apply, hA1, hB1, ofUnitsMultiset_add]
  · rw [repBlockSum_apply]
    exact eig_blk l io _ _ A B hA2 hB2

theorem isRealisedByRep_mul (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (g g' : SubgroupData Dat Hs → UnitsGroupRing₂) (hg : isRealisedByRep l Dat Hs io g)
    (hg' : isRealisedByRep l Dat Hs io g') : isRealisedByRep l Dat Hs io (g * g') := by
  obtain ⟨n, ρ, hρ, hA⟩ := hg
  obtain ⟨m, σ, hσ, hB⟩ := hg'
  refine ⟨n * m, repKronecker l ρ σ, isRep_repKronecker l ρ σ hρ hσ, fun h => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hA h
  obtain ⟨B, hB1, hB2⟩ := hB h
  refine ⟨A.bind fun a => B.map (a * ·), ?_, ?_⟩
  · rw [Pi.mul_apply, hA1, hB1, ofUnitsMultiset_bind_mul]
  · rw [repKronecker_apply]
    exact eigAt_kroneckerMap l io _ _ A B hA2 hB2

theorem exists_isRealisedByRep_sub (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (PP : ValuationSubring Qb) (f : SubgroupData Dat Hs → UnitsGroupRing₂) (hf : f ∈ VirtualEigenvalueFunctions l Dat Hs io PP) :
    ∃ g g', isRealisedByRep l Dat Hs io g ∧ isRealisedByRep l Dat Hs io g' ∧ f = g - g' := by
  obtain ⟨⟨n, m, ρp, ρm, hp, hm, hh⟩, -, -⟩ := hf
  choose Ap Am hAm using hh
  refine ⟨fun h => ofUnitsMultiset (Ap h), fun h => ofUnitsMultiset (Am h), ⟨n, ρp, hp, fun h => ⟨Ap h, rfl, (hAm h).2.1⟩⟩,
    ⟨m, ρm, hm, fun h => ⟨Am h, rfl, (hAm h).2.2⟩⟩, ?_⟩
  funext h
  exact (hAm h).1

theorem exists_eigAt_pair_of_isRealisedByRep (Dat : Set H) (Hs : Subgroup H) (io : Qb →+* PadicAlgCl l)
    (g g' : SubgroupData Dat Hs → UnitsGroupRing₂) (hg : isRealisedByRep l Dat Hs io g)
    (hg' : isRealisedByRep l Dat Hs io g') :
    ∃ (n m : ℕ) (ρp : Hs →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl l))
      (ρm : Hs →* Matrix.GeneralLinearGroup (Fin m) (PadicAlgCl l)),
      IsRep l Hs ρp ∧ IsRep l Hs ρm ∧ ∀ h : SubgroupData Dat Hs, ∃ Ap Am : Multiset Qbˣ,
        (g - g') h = ofUnitsMultiset Ap - ofUnitsMultiset Am ∧
        EigAt l io (ρp h.1⁻¹ : Matrix (Fin n) (Fin n) (PadicAlgCl l)) Ap ∧
        EigAt l io (ρm h.1⁻¹ : Matrix (Fin m) (Fin m) (PadicAlgCl l)) Am := by
  obtain ⟨n, ρ, hρ, hA⟩ := hg
  obtain ⟨m, σ, hσ, hB⟩ := hg'
  refine ⟨n, m, ρ, σ, hρ, hσ, fun h => ?_⟩
  obtain ⟨A, hA1, hA2⟩ := hA h
  obtain ⟨B, hB1, hB2⟩ := hB h
  exact ⟨A, B, by rw [Pi.sub_apply, hA1, hB1], hA2, hB2⟩

end VirtualEigenvalueFunctions₂
end G
end PadicSections

end
