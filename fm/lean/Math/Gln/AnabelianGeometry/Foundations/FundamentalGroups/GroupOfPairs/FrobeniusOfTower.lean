import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.FrobeniusOrbits

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Function

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k} {p d : ℕ}

theorem towerFrobenius_twOverSet_iff_comap [CharP k p] (hd : 1 ≤ d) (hper : ∀ c : k, ∃ N : ℕ, 0 < N ∧ c ^ (p ^ N) = c)
    (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (hT : FixesLineCoordinate l a ph) (hP : ActsAsPowOnConstants l a (p ^ d) ph)
    (ha : ∀ i, Option.map (fun x => x ^ (p ^ d)) (a i) = a i) :
    twFrob (p ^ d) ph ∧ ∀ i (W : ValuationSubring (MarkedLineTower l a)),
      (twOverSet k (RatFunc k) {lineCuspPlace a i} _ W ↔
        twOverSet k (RatFunc k) {lineCuspPlace a i} _ (W.comap ph.toRingHom)) := by
  set ψ := towerFrobeniusRestrict hd hper ph hT hP with hψ
  refine ⟨⟨⟨d, hd, by rw [ringChar.eq k p]⟩, fun x => ⟨ψ x, (algebraMap_towerFrobeniusRestrict hd hper ph hT hP x).symm⟩,
    fun x => ⟨ψ.symm x, ?_⟩, fun c => ?_, fun x => ?_, fun W => ?_⟩, fun i W => ?_⟩
  · rw [RingEquiv.symm_apply_eq, ← algebraMap_towerFrobeniusRestrict hd hper ph hT hP, RingEquiv.apply_symm_apply]
  · rw [← map_pow, ← map_pow]
    exact hP c
  · refine ((finite_orbit_of_mem_periodicPtsSubfield ψ (mem_periodicPtsSubfield_towerFrobeniusRestrict hd hper ph hT hP) x).image
      (algebraMap (RatFunc k) (MarkedLineTower l a))).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, ⟨m, rfl⟩, (pow_apply_algebraMap_eq_iterate hd hper ph hT hP m x).symm⟩
  · constructor
    · rintro ⟨V, hV, hW⟩
      rw [← range_lineCuspPlace] at hV
      obtain ⟨j, rfl⟩ := hV
      refine ⟨lineCuspPlace a j, ⟨j, overPt_lineCuspPlace a j⟩, ?_⟩
      rw [comap_comap_towerFrobeniusRestrict hd hper ph hT hP, hW]
      exact comap_towerFrobeniusRestrict_lineCuspPlace hd hper ph hT hP ha j
    · rintro ⟨V, hV, hW⟩
      rw [← range_lineCuspPlace] at hV
      obtain ⟨j, rfl⟩ := hV
      rw [comap_comap_towerFrobeniusRestrict hd hper ph hT hP] at hW
      exact ⟨_, ⟨j, overPt_lineCuspPlace a j⟩, (comap_towerFrobeniusRestrict_eq_iff hd hper ph hT hP ha j _).1 hW⟩
  · constructor
    · rintro ⟨V, hV, hW⟩
      rw [Set.mem_singleton_iff] at hV
      subst hV
      refine ⟨lineCuspPlace a i, rfl, ?_⟩
      rw [comap_comap_towerFrobeniusRestrict hd hper ph hT hP, hW]
      exact comap_towerFrobeniusRestrict_lineCuspPlace hd hper ph hT hP ha i
    · rintro ⟨V, hV, hW⟩
      rw [Set.mem_singleton_iff] at hV
      subst hV
      rw [comap_comap_towerFrobeniusRestrict hd hper ph hT hP] at hW
      exact ⟨_, rfl, (comap_towerFrobeniusRestrict_eq_iff hd hper ph hT hP ha i _).1 hW⟩

end HR
end G
end PadicSections
