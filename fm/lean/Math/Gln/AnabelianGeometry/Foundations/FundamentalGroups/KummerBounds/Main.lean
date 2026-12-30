import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.PicardTorsionHypothesis
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.RootDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def UniformLayerBoundsOfPicTorsion : Prop :=
  ∀ (g : ℤ) (l n0 j : ℕ), l.Prime → ∃ N : ℕ,
  ∀ (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (S : Set (HPlace K F)),
    IsAlgClosed K → IsFunField K F → IsGenus K F g → picZeroTorsionBound K l → IsAlgClosed E →
    Algebra.IsAlgebraic F E → (l : K) ≠ 0 → S.Finite → S.ncard ≤ n0 →
    FiniteDimensional F (FrattiniLayerField K F E l j S) ∧ Module.finrank F (FrattiniLayerField K F E l j S) ≤ N ∧
    (∃ gM : ℤ, gM ≤ N ∧
      letI : Algebra K (FrattiniLayerField K F E l j S) := ((algebraMap F (FrattiniLayerField K F E l j S)).comp (algebraMap K F)).toAlgebra
      IsGenus K (FrattiniLayerField K F E l j S) gM) ∧
    ∃ ys : Fin N → twT K F E l S, (∀ t, ys t ^ l ∈ FrattiniLayerField K F E l j S ∧
        layerDegree₂ K F E l j S (ys t ^ l) ≤ N ∧ layerDegree₂ K F E l (j + 1) S (ys t) ≤ N) ∧
      FrattiniLayerField K F E l (j + 1) S =
        IntermediateField.adjoin F ((FrattiniLayerField K F E l j S : Set (twT K F E l S)) ∪ Set.range ys)

theorem uniformLayerBoundsOfPicTorsion_holds : UniformLayerBoundsOfPicTorsion := by
  intro g l n0 j hl
  refine ⟨(layerBounds l g.toNat n0 j).1 + (layerBounds l g.toNat n0 j).2.1 +
    l ^ (2 * (layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2) +
    l * ((layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2) +
    (layerBounds l g.toNat n0 (j + 1)).1 * (l * ((layerBounds l g.toNat n0 j).2.1 + (layerBounds l g.toNat n0 j).2.2)),
    ?_⟩
  intro K F E _ _ _ _ _ S hK hF hg hPic hEc hA hlK hS hn0
  have hall := layerSatisfiesBounds_layerBounds hK hF hg hPic hEc hA hl hlK hS hn0
  obtain ⟨hfd, hrk, ⟨gM, hgM, hgen⟩, hOv, hs⟩ := hall j
  obtain ⟨hfd1, hrk1, -, -, -⟩ := hall (j + 1)
  set b := layerBounds l g.toNat n0 j with hb
  set b' := layerBounds l g.toNat n0 (j + 1) with hb'
  set N := b.1 + b.2.1 + l ^ (2 * b.2.1 + b.2.2) + l * (b.2.1 + b.2.2) + b'.1 * (l * (b.2.1 + b.2.2))
    with hN
  have hlb : l * (gM + b.2.2) ≤ l * (b.2.1 + b.2.2) := Nat.mul_le_mul_left _ (by omega)
  haveI := hfd
  haveI := hfd1
  letI kM := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S)
  have hP := hPic (FrattiniLayerField K F E l j S) (isFunField_intermediateField hK hF _) gM hgen
  obtain ⟨r, hr, ys0, hys0, heq⟩ :=
    frattiniLayer_bounded_representatives TowerGaloisKummerLayer.towerGaloisKummerGenerated_holds kummerRootOrderDvdIntermediate_holds hK hF hEc hA hl hlK hS j hgen hP hOv hs
  have hrN : r ≤ N := by
    have : r ≤ l ^ (2 * b.2.1 + b.2.2) := hr.trans (Nat.pow_le_pow_right hl.pos (by omega))
    omega
  have hle : FrattiniLayerField K F E l j S ≤ FrattiniLayerField K F E l (j + 1) S := by rw [heq]; exact le_adjoinKummerRoots _ _
  let ys : Fin N → twT K F E l S := fun t => if h : t.1 < r then ys0 ⟨t.1, h⟩ else 1
  have hys_lt : ∀ (t : Fin N) (h : t.1 < r), ys t = ys0 ⟨t.1, h⟩ := fun t h => dif_pos h
  have hys_ge : ∀ (t : Fin N), ¬ t.1 < r → ys t = 1 := fun t h => dif_neg h
  refine ⟨hfd, by omega, ⟨gM, by push_cast; omega, hgen⟩, ys, fun t => ?_, ?_⟩
  · by_cases h : t.1 < r
    · rw [hys_lt t h]
      obtain ⟨hm, hd⟩ := hys0 ⟨t.1, h⟩
      have hmem : ys0 ⟨t.1, h⟩ ∈ FrattiniLayerField K F E l (j + 1) S := by rw [heq]; exact mem_adjoinKummerRoots _ _ _
      refine ⟨hm, (hd.trans hlb).trans (by omega), ?_⟩
      have hroot := functionDegree_root_le hK hF hle hl.pos (ys0 ⟨t.1, h⟩) hmem hm
      unfold layerDegree₂ at hd ⊢
      rw [dif_pos hm] at hd
      rw [dif_pos hmem]
      refine hroot.trans ?_
      calc Module.finrank F (FrattiniLayerField K F E l (j + 1) S) * _ ≤ b'.1 * (l * (b.2.1 + b.2.2)) :=
            Nat.mul_le_mul hrk1 (hd.trans hlb)
        _ ≤ N := by omega
    · rw [hys_ge t h, one_pow]
      refine ⟨(FrattiniLayerField K F E l j S).one_mem, ?_, ?_⟩
      · rw [mdeg_one_eq_zero hK hF j]; exact Nat.zero_le _
      · rw [mdeg_one_eq_zero hK hF (j + 1)]; exact Nat.zero_le _
  · rw [heq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (fun x hx => IntermediateField.subset_adjoin F _ (Or.inl hx)) ?_
      rintro _ ⟨i, rfl⟩
      refine IntermediateField.subset_adjoin F _ (Or.inr ⟨⟨i.1, lt_of_lt_of_le i.2 hrN⟩, ?_⟩)
      exact hys_lt _ i.2
    · rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset (fun x hx => IntermediateField.subset_adjoin F _ (Or.inl hx)) ?_
      rintro _ ⟨t, rfl⟩
      by_cases h : t.1 < r
      · rw [hys_lt t h]; exact mem_adjoinKummerRoots _ _ _
      · rw [hys_ge t h]; exact (adjoinKummerRoots (FrattiniLayerField K F E l j S) ys0).one_mem

theorem uniformLayerBounds_holds : UniformLayerBounds := by
  intro g l n0 j hl
  obtain ⟨N, hN⟩ := uniformLayerBoundsOfPicTorsion_holds g l n0 j hl
  refine ⟨N, fun K F E _ _ _ _ _ S hK hF hg hFb hEc hA hlK hS hn0 =>
    hN K F E S hK hF hg ?_ hEc hA hlK hS hn0⟩
  intro M _ _ hM g' hg'
  haveI := hK
  obtain ⟨h1, h2⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure K M hFb hM g' hg' l hl.one_lt.le hlK
  exact ⟨h1, h2.le⟩

end UltralimitFunctionField
end G
end PadicSections
