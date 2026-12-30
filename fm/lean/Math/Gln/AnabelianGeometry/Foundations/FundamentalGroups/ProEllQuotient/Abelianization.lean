import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.Part03
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.DualCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nrLCoreAbP_sep {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) :
    ∀ y : HR.MarkedLineGaloisGroup l a, y ≠ 1 → ∃ V : OpenNormalSubgroup (HR.MarkedLineGaloisGroup l a), y ∉ (V : Subgroup (HR.MarkedLineGaloisGroup l a)) := by
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a)
  intro y hy
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := y)) (by simpa using (Ne.symm hy))
  exact ⟨V, fun h => hV h rfl⟩

theorem nrLCoreAbP_pro {K : Type} [Field K] (l : ℕ) (hl : l.Prime) {n : ℕ}
    (a : Fin n → Option (HE.Cl K)) (g : HR.MarkedLineGaloisGroup l a) (V : OpenNormalSubgroup (HR.MarkedLineGaloisGroup l a)) :
    ∃ k : ℕ, g ^ (l ^ k) ∈ (V : Subgroup (HR.MarkedLineGaloisGroup l a)) := by
  obtain ⟨e, he⟩ := towerGroup_open_normal_index_eq_pow (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a) hl (V : Subgroup (HR.MarkedLineGaloisGroup l a))
    V.isNormal' V.isOpen'
  refine ⟨e, ?_⟩
  rw [← he]
  exact Subgroup.pow_index_mem _ g

end GenusZeroPrimeToP
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

theorem exists_place_closure_zpowers_eq_inertia {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] {n : ℕ} {π : E →* HE.GK K} (hπ : Continuous π)
    (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K)) (be : π.ker →* HR.MarkedLineGaloisGroup l a)
    (hBe : IsProLQuotientMatchingInertia π c l a be) (i : Fin n) :
    ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (be (c i))).topologicalClosure = twStab W := by
  obtain ⟨W, hWo, hWm⟩ := hBe.2.2.2 i
  exact ⟨W, hWo, topologicalClosure_zpowers_eq_twStab hπ c l a be hBe.1 i W hWm⟩

theorem nrLCoreAbP_of (hAb2 : PadicDualCharacters) : InertiaIndependentModCommutator := by
  intro p n hp hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπc hπs c S hS hInn hDat u0 hu0 d0 b0 hD kk
    hKS hKG a hPts hExp l hl hlp be hBe hNrm
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Fact l.Prime := ⟨hl⟩
  have hl0 : (l : HE.Cl K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (HE.Cl K) p] at h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨ch, hch, -⟩ := hAb2 K l n a hl0 hn hPts.1 (fun i => be (c i))
    (exists_place_closure_zpowers_eq_inertia hπc c l a be hBe)
  obtain ⟨hc, htd⟩ := compact_totallyDisconnected_towerGroup (HE.Cl K) (RatFunc (HE.Cl K))
    (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a)
  have hi0 : ∃ i : NrLCoreI n, i ≠ ⟨⟨0, by omega⟩, by simp⟩ :=
    ⟨⟨⟨1, by omega⟩, by simp⟩, by simp [Subtype.ext_iff, Fin.ext_iff]⟩
  exact (NrLE.padicCharactersFirstFiltrationStep_holds l (HR.MarkedLineGaloisGroup l a) (NrLCoreI n) (nrLCoreX c l a be) _ ch hch hi0
    (nrLCoreAbP_sep l a)).1 (fun i V => nrLCoreAbP_pro l hl a _ V)

end GenusZeroPrimeToP
end G
end PadicSections
