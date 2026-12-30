import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PlaceExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.LayerLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem pow_sInf_mem_open_subgroup {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (hB : twBase k L A l) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (si : towerGaloisGroup₂ k L A l S) :
    si ^ sInf {e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} ∈ H := by
  have : CompactSpace (towerGaloisGroup₂ k L A l S) := (galois_towerGroup_isProL k L A l S hB).2.1
  have hq := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H)) si
  have hne : ({e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} : Set ℕ).Nonempty :=
    ⟨n, hn, hmem⟩
  have := Nat.sInf_mem hne
  exact this.2

theorem unramifiedCharacter_kummer_mem_twUSet_empty (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (hB : twBase k L A l) (z : ℕ → k)
    (hz : twRoots k l z) (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (c : ℕ) (ch : H →* Multiplicative (ZMod (l ^ c))) (hU : IsUnramifiedTowerCharacter H ch) :
    letI := layerConstantAlgebra H
    ∀ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), IsLayerKummerCharacter z c H (f : towerLayerField H) ch →
      f ∈ twU k (towerLayerField H) ∅ (l ^ c) := by
  letI := layerConstantAlgebra H
  intro f hf hrel
  obtain ⟨-, -, -, -, -, hvi⟩ := hK k L A l S hB z hz H hH c
  haveI := hB.1
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hB.1 hB.2.1 H hH
  obtain ⟨-, hUn, -⟩ := PadicSections.V.CBaseT_base k (towerLayerField H) hFH
  obtain ⟨D, hD, -⟩ := id hf
  refine ⟨D, hD, fun V _ => ?_⟩
  obtain ⟨W, hW⟩ := layerPlace_extends_to_tower H V
  obtain ⟨si, hsi⟩ := ((canonical_inertia_generators k L A l S hB z hz W).1).exists
  have h6 := hvi f hf ch hrel W si hsi V hW
  have hp := pow_sInf_mem_open_subgroup hB H hH si
  have hst : si ^ sInf {e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} ∈ twStab W :=
    Subgroup.pow_mem _ hsi.1 _
  have he : placeElement₂ H si 1 = si ^ sInf {e : ℕ | 1 ≤ e ∧ si ^ e ∈ H} := by
    unfold placeElement₂
    simp only [one_mul, inv_one, mul_one]
  have h0 : sdEval H ch (placeElement₂ H si 1) = 0 := by
    rw [he]
    unfold sdEval
    rw [dif_pos hp, hU W ⟨_, hp⟩ hst]
    rfl
  rw [h0, ordAt_eq_of_isDivOf₂ hUn hD V] at h6
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h6.symm

end G
end PadicSections

end
