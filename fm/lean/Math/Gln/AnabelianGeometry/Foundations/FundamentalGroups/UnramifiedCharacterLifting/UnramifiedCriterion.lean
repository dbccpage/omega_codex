import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedCharacterLifting.ProcyclicPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G

open B

theorem placeElement_one_eq_pow_sInf {G : Type} [Group G] (H : Subgroup G) (s : G) :
    placeElement₂ H s 1 = s ^ sInf {e : ℕ | 1 ≤ e ∧ s ^ e ∈ H} := by
  simp [placeElement₂]

theorem sInf_pow_mem_open_subgroup_spec {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) (s : G) :
    1 ≤ sInf {e : ℕ | 1 ≤ e ∧ s ^ e ∈ H} ∧ s ^ sInf {e : ℕ | 1 ≤ e ∧ s ^ e ∈ H} ∈ H :=
  Nat.sInf_mem (exists_pos_pow_mem_open_subgroup H hH s)

theorem sdEval_placeElement_eq_zero_of_unramified {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (z : ℕ → k) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ} (ch : H →* Multiplicative (ZMod n))
    (hur : IsUnramifiedTowerCharacter H ch) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) (hsi : twCan z W si) :
    sdEval H ch (placeElement₂ H si 1) = 0 := by
  have := (compact_totallyDisconnected_towerGroup k L A l S).1
  obtain ⟨-, hm⟩ := sInf_pow_mem_open_subgroup_spec H hH si
  rw [placeElement_one_eq_pow_sInf]
  unfold sdEval
  rw [dif_pos hm, hur W ⟨_, hm⟩ (Subgroup.pow_mem _ hsi.1 _), toAdd_one]

theorem unramified_of_sdEval_placeElement_eq_zero {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (hb : twBase k L A l) (z : ℕ → k)
    (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) {n : ℕ} (ch : H →* Multiplicative (ZMod n))
    (hch : IsOpen (ch.ker : Set H))
    (h : ∀ (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S), twCan z W si →
      sdEval H ch (placeElement₂ H si 1) = 0) : IsUnramifiedTowerCharacter H ch := by
  have := (compact_totallyDisconnected_towerGroup k L A l S).1
  intro W g hg
  obtain ⟨si, hsi⟩ := (canonical_inertia_generators k L A l S hb z hz W).1.exists
  have hst := (canonical_inertia_generators k L A l S hb z hz W).2 si hsi
  obtain ⟨he1, hm⟩ := sInf_pow_mem_open_subgroup_spec H hH si
  have hv := h W si hsi
  rw [placeElement_one_eq_pow_sInf] at hv
  unfold sdEval at hv
  rw [dif_pos hm] at hv
  refine map_eq_one_of_mem_closure_zpowers H hH si _ he1 hm (fun r hr1 hr2 hr => Nat.notMem_of_lt_sInf hr2 ⟨hr1, hr⟩)
    ch hch ?_ g (hst ▸ hg)
  apply Multiplicative.toAdd.injective
  rw [hv, toAdd_one]

end G
end PadicSections

end
