import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.InstanceFromSpecialisation

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

def NumberFieldFrobeniusExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ →
    ∃ g : HE.GK K, HE.FrobAt g u

namespace GenusZeroFrobeniusInstance

variable {K : Type} [Field K]

theorem lne {p l n : ℕ} {u : ValuationSubring (HE.Cl K)} {a : Fin n → Option (HE.Cl K)}
    (hl : l.Prime) (hp : Good p l u a) : ((l : ℕ) : ClosureResidueField u) ≠ 0 := by
  have := hp.2.2.2.1
  intro h
  rw [CharP.cast_eq_zero_iff (ClosureResidueField u) p] at h
  exact hp.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp.2.1 hl).1 h)

open Classical in
theorem red_some_zero (u : ValuationSubring (HE.Cl K)) : GenusZeroSpecialisation.redPt u (some (0 : HE.Cl K)) = some 0 := by
  show (if h : (0 : HE.Cl K) ∈ u then some (IsLocalRing.residue u ⟨0, h⟩) else none) = some 0
  rw [dif_pos u.zero_mem]
  exact congrArg some (map_zero (IsLocalRing.residue u))

open Classical in
theorem red_some_one (u : ValuationSubring (HE.Cl K)) : GenusZeroSpecialisation.redPt u (some (1 : HE.Cl K)) = some 1 := by
  show (if h : (1 : HE.Cl K) ∈ u then some (IsLocalRing.residue u ⟨1, h⟩) else none) = some 1
  rw [dif_pos u.one_mem]
  exact congrArg some (map_one (IsLocalRing.residue u))

theorem ptNorm_abar_of_good {p l n : ℕ} {u : ValuationSubring (HE.Cl K)} {a : Fin n → Option (HE.Cl K)}
    (ha : PtNorm a) (hp : Good p l u a) : PtNorm (abar u a) := by
  refine ⟨hp.2.2.2.2.2, fun i => ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩⟩
  · show GenusZeroSpecialisation.redPt u (a i) = some 0
    rw [(ha.2 i).1 h0]; exact red_some_zero u
  · show GenusZeroSpecialisation.redPt u (a i) = some 1
    rw [(ha.2 i).2.1 h1]; exact red_some_one u
  · show GenusZeroSpecialisation.redPt u (a i) = none
    rw [(ha.2 i).2.2 h2]; rfl

end GenusZeroFrobeniusInstance

set_option maxHeartbeats 1000000 in
theorem fr0Inst_of (hS : ExistsSpecialisationIsomorphism) (hF : NumberFieldFrobeniusExists) : Fr0Inst := by
  intro l n hl hn K _ _ a ha hf ze hze c hc hcan
  obtain ⟨S1, hS1, hg⟩ := exists_finite_good_off l n hl K a ha hf
  obtain ⟨S2, hS2, hi⟩ := genusZero_lemma1 hS exists_finite_good_off l n hl hn K a ha hf
  refine ⟨S1 ∪ S2, hS1.union hS2, GenusZeroSpecialisation.inertiaInnerOutside_mono _ hi Set.subset_union_right, fun u hu hb => ?_⟩
  obtain ⟨p, hp⟩ := hg u hu (fun hm => hb (Or.inl hm))
  obtain ⟨h1, al, hM, hW, hFr⟩ := goodPlaceFrobeniusData_of hS galoisLiftsToTower_holds l n hl hn K a ze c ha hf hze hc hcan p u hp
  obtain ⟨g, hgF⟩ := hF K u hu
  obtain ⟨e, he, ph, h2, h3, h4⟩ := hFr g hgF
  exact ⟨GenusZeroFrobeniusInstance.lne hl hp, GenusZeroFrobeniusInstance.ptNorm_abar_of_good ha hp, h1, al, hM, hW, g, hgF, e, he, ph, h2, h3, h4⟩

end G
end PadicSections
