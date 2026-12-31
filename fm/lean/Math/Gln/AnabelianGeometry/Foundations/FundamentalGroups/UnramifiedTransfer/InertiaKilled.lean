import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.ProcyclicClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedCharacterCriterion

open B Subgroup

theorem exists_pow_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (y : G) :
    ∃ n : ℕ, 1 ≤ n ∧ y ^ n ∈ H := by
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore.index, Nat.one_le_iff_ne_zero.2 FiniteIndex.index_ne_zero, ?_⟩
  exact H.normalCore_le (Subgroup.pow_index_mem _ y)

theorem unramifiedCharacter_of_ur {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (hB : twBase k L A l) {z : ℕ → k} (hz : twRoots k l z)
    {r : ℕ} (Wc : Fin r → towerPlace k L A l S) (c : Fin r → towerGaloisGroup₂ k L A l S)
    (hWu : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1)
    (hci : ∀ i, twCan z (Wc i) (c i))
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (ch : H →* Multiplicative (ZMod l)) (hch : IsOpen (ch.ker : Set H))
    (hur : UnramifiedCharacterTransfer.ur c H ch) : IsUnramifiedTowerCharacter H ch := by
  classical
  have hcpt := (compact_totallyDisconnected_towerGroup k L A l S).1
  intro W g hg
  by_cases hov : twOverSet k L S _ W.1
  · obtain ⟨V, hV, hWV⟩ := hov
    obtain ⟨i, hi, -⟩ := hWu V hV
    obtain ⟨w, hw⟩ := towerTransitiveOnPlaces_holds k L A l S hB (Wc i) W (hi.trans hWV.symm)
    have hcan := twCanConj k L A l S hB z hz (Wc i) W w (c i) hw (hci i)
    have hst := (canonical_inertia_generators k L A l S hB z hz W).2 _ hcan
    set y := w * c i * w⁻¹
    have hgy : (g : towerGaloisGroup₂ k L A l S) ∈ (zpowers y).topologicalClosure := by
      rw [← hst]; exact hg
    have hset : {n : ℕ | 1 ≤ n ∧ w * c i ^ n * w⁻¹ ∈ H} = {n : ℕ | 1 ≤ n ∧ y ^ n ∈ H} := by
      ext n; simp only [y, conj_pow]
    obtain ⟨n, hn1, hn⟩ := exists_pow_mem H hH y
    have hne : ({n : ℕ | 1 ≤ n ∧ y ^ n ∈ H} : Set ℕ).Nonempty := ⟨n, hn1, hn⟩
    obtain ⟨he1, he⟩ := Nat.sInf_mem hne
    set e := sInf {n : ℕ | 1 ≤ n ∧ y ^ n ∈ H}
    have hmin : ∀ j, 1 ≤ j → j < e → y ^ j ∉ H := fun j hj1 hje hj =>
      absurd (Nat.sInf_le (show j ∈ {n : ℕ | 1 ≤ n ∧ y ^ n ∈ H} from ⟨hj1, hj⟩)) (by omega)
    have hpl : placeElement₂ H (c i) w = y ^ e := by
      unfold placeElement₂; rw [hset, conj_pow]
    have h0 := hur i w
    unfold sdEval at h0
    rw [dif_pos (hpl ▸ he)] at h0
    have hk : ch ⟨y ^ e, he⟩ = 1 := by
      have : ch ⟨placeElement₂ H (c i) w, hpl ▸ he⟩ = 1 := by
        rw [← ofAdd_toAdd (ch _), h0]; rfl
      rw [← this]; congr 1; exact Subtype.ext hpl.symm
    have := OpenKernelCharacterClosure.cl_ker H hH ch hch y e he1 he hmin hk g g.2 hgy
    simpa using this
  · have hbot := (towerUnramifiedOutside_holds k L A l S hB).2.1 W hov
    rw [hbot, Subgroup.mem_bot] at hg
    have : g = 1 := Subtype.ext hg
    rw [this, map_one]

end UnramifiedCharacterCriterion
end G
end PadicSections

end
