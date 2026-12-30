import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.UnramifiedKummerCharacter
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.KummerCharacterCount
import Gln.AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramified_chars_finite_of_kummer (hK : TowerKummerTheory) : UnramifiedCharsFinite₂ := by
  intro k L A _ _ _ _ _ l S hB hCI H hH c
  haveI := hB.1
  have hl : l.Prime := hB.2.2.2.2.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hB.2.2.2.2.2
  letI := layerConstantAlgebra H
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hB.1 hB.2.1 H hH
  obtain ⟨g, hg⟩ := PadicSections.K.exists_isGenus_of_isFunField k (towerLayerField H) hFH
  have hn : ((l ^ c : ℕ) : k) ≠ 0 := by
    push_cast; exact pow_ne_zero _ hB.2.2.2.2.2
  have hQ := (twS2Count k (towerLayerField H) ∅ g (l ^ c)
    ⟨hB.1, hFH, hg, Nat.one_le_pow _ _ hl.pos, hn⟩ hCI).1
  obtain ⟨hi, hii, hiii, -, hv, -⟩ := hK k L A l S hB z hz H hH c
  set s := {ch : H →* Multiplicative (ZMod (l ^ c)) | IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch}
  have hch : ∀ ch : s, ∃ f ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c), IsLayerKummerCharacter z c H f ch.1 :=
    fun ch => hii ch.1 ch.2.1
  let fs : s → (towerLayerField H)ˣ := fun ch => Classical.choose (hch ch)
  have hfs : ∀ ch : s, fs ch ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c) ∧
      IsLayerKummerCharacter z c H (fs ch : towerLayerField H) ch.1 := fun ch => Classical.choose_spec (hch ch)
  have hmem : ∀ ch : s, fs ch ∈ twU k (towerLayerField H) ∅ (l ^ c) := fun ch =>
    unramifiedCharacter_kummer_mem_twUSet_empty hK hB z hz H hH c ch.1 ch.2.2 (fs ch) (hfs ch).1 (hfs ch).2
  let φ : s → (twU k (towerLayerField H) ∅ (l ^ c) ⧸
      (twPow (towerLayerField H) (l ^ c)).subgroupOf (twU k (towerLayerField H) ∅ (l ^ c))) :=
    fun ch => QuotientGroup.mk ⟨fs ch, hmem ch⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 := QuotientGroup.eq.1 hab
    rw [Subgroup.mem_subgroupOf] at h1
    set p : (towerLayerField H)ˣ := (fs a)⁻¹ * fs b with hpdef
    have hpU : p ∈ twU k (towerLayerField H) ∅ (l ^ c) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem a)) (hmem b)
    have hpS : p ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) (l ^ c) := by
      obtain ⟨D, hD, hDn⟩ := hpU
      exact ⟨D, hD, fun V _ => hDn V (Finset.notMem_empty V)⟩
    have hp1 : IsLayerKummerCharacter z c H (p : towerLayerField H) 1 := (hiii p hpS).2 (by simpa [hpdef] using h1)
    have h2 := hv (fs a) (hfs a).1 p hpS a.1 1 (hfs a).2 hp1
    have hfb : ((fs a : towerLayerField H) * (p : towerLayerField H)) = (fs b : towerLayerField H) := by
      rw [← Units.val_mul, hpdef, mul_inv_cancel_left]
    rw [hfb, mul_one] at h2
    exact Subtype.ext (isKummerCharacter_unique₃ z hz hl.ne_zero c H (fs b) (fs b).ne_zero
      (hi (fs b) (hfs b).1) _ _ h2 (hfs b).2)
  exact Set.finite_coe_iff.1 (Finite.of_injective φ hinj)

end G
end PadicSections

end
