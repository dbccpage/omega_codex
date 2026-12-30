import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.PRank.Main
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.KummerCoverTransfer
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.KummerStep
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.NotPower

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def fixingSubgroupIn {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : Subgroup (fullTowerGaloisGroup k L A l) :=
  H ⊓ MulAction.stabilizer (fullTowerGaloisGroup k L A l) y

def LayerPrimeRootExists : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
      ∀ f : maximalProLExtension k L A l, ∃ y : maximalProLExtension k L A l, y ^ l = f

def LayerKummerStep : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (y : maximalProLExtension k L A l) (h : fixedLayer H), y ^ l = (h : maximalProLExtension k L A l) →
      (¬ ∃ c : fixedLayer H, c ^ l = h) →
      IsOpen (fixingSubgroupIn H y : Set (fullTowerGaloisGroup k L A l)) ∧
      fixedLayer (fixingSubgroupIn H y) = IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}) ∧
      ∀ w : maximalProLExtension k L A l, IsPrimitiveRoot w l → ∃ ta ∈ H, ta y = w * y

def SameImageConstantsTransport : Prop :=
  ∀ (k₀ k₁ F : Type) [Field k₀] [Field k₁] [Field F] [Algebra k₀ F] [Algebra k₁ F]
    (e : k₀ ≃+* k₁), (∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) →
    IsFunField k₁ F → IsFunField k₀ F ∧ (∀ g : ℤ, IsGenus k₀ F g ↔ IsGenus k₁ F g) ∧
      ∀ n : ℕ, Nat.card (Pic0Tors k₀ F n) = Nat.card (Pic0Tors k₁ F n)

def NestedLayerConstantsAgree : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) (G H : Subgroup (fullTowerGaloisGroup k L A l)),
    fixedLayer H ≤ fixedLayer G → ∃ e : fullTowerLayerConstants (fixedLayer H) ≃+* fullTowerLayerConstants (fixedLayer G), ∀ x,
      (((e x : fixedLayer G)) : maximalProLExtension k L A l) = ((x : fixedLayer H) : maximalProLExtension k L A l)

def FunFieldHasGenus : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsAlgClosed k → IsFunField k F →
    ∃ g : ℕ, IsGenus k F g

def KummerPartnerNotPow : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    l.Prime → isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) (f : fixedLayer H) (f' : maximalProLExtension k' L' A' l),
      TowerKummerRelation al z z' H 1 f f' → ∀ ta : fullTowerGaloisGroup k L A l, ta ∈ H → ∀ y : maximalProLExtension k L A l,
        y ^ l = f → ta y = proLTowerConstant k L A l (z 1) * y →
          ¬ ∃ c : fixedLayer (partnerSubgroup₂ al H), (c : maximalProLExtension k' L' A' l) ^ l = f'

def PartnerStabilizerFixesRoot : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    l.Prime → isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ (H : Subgroup (fullTowerGaloisGroup k L A l)) (f : fixedLayer H) (f' : maximalProLExtension k' L' A' l),
      TowerKummerRelation al z z' H 1 f f' → ∀ (y : maximalProLExtension k L A l) (y' : maximalProLExtension k' L' A' l),
        y ^ l = f → y' ^ l = f' → partnerSubgroup₂ al (fixingSubgroupIn H y) = fixingSubgroupIn (partnerSubgroup₂ al H) y'

theorem charTwoOrdinarity_le {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : fixedLayer H ≤ fixedLayer (fixingSubgroupIn H y) := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun g hg => hx g hg.1

theorem charTwoOrdinarity_mem {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : y ∈ fixedLayer (fixingSubgroupIn H y) := by
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  exact hg.2

theorem charTwoOrdinarity_prim {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} (z : ℕ → k) (hz : isCompatiblePrimitiveRoots l z) :
    IsPrimitiveRoot (proLTowerConstant k L A l (z 1)) l := by
  have h := (hz 1).1
  rw [pow_one] at h
  exact h.map_of_injective (f := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L))
    (RingHom.injective _)

theorem charTwoOrdinarity_char {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ} [CharP k 2]
    (H : Subgroup (fullTowerGaloisGroup k L A l)) : CharP (fullTowerLayerConstants (fixedLayer H)) 2 := by
  have : CharP (fixedLayer H) 2 := charP_of_injective_ringHom (RingHom.injective
    ((algebraMap L (fixedLayer H)).comp (algebraMap k L))) 2
  exact RingHom.charP (fullTowerLayerConstants (fixedLayer H)).subtype Subtype.val_injective 2

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem charTwoOrdinarity_of (hF : LayersAreFunFields) (hR : LayerPrimeRootExists) (hS : LayerKummerStep) (hT : SameImageConstantsTransport)
    (hC : NestedLayerConstantsAgree) (hG : FunFieldHasGenus) (hN : KummerPartnerNotPow) (hP : PartnerStabilizerFixesRoot) : CharTwoOrdinarity := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hp2 h hk hb ha H hHo f f' apply_eq_root_pow_mul t BB
    Df t' BB' Df' h1 h2 h3 h4 hV
  subst hp2
  obtain ⟨hp, hl, hlp, hs1, hs2, -, hR2⟩ := h
  have hl2 : l ≠ 2 := hlp
  obtain ⟨hz, hz', -⟩ := hk
  have : CharP k 2 := hs1.2.1
  have : CharP k' 2 := hs2.2.1
  have hHo' := isOpen_partnerSubgroup_of_isOpen al H hHo
  obtain ⟨hac1, hff1⟩ := hF 2 l k L A hp hl hlp hs1 H hHo
  obtain ⟨hac2, hff2⟩ := hF 2 l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo'
  have := hac1
  have := hac2
  have := charTwoOrdinarity_char (k := k) (L := L) (A := A) (l := l) H
  have := charTwoOrdinarity_char (k := k') (L := L') (A := A') (l := l) (partnerSubgroup₂ al H)
  have hnp := not_exists_pow_eq_of_not_dvd_divisor hff1 hl h2 hV
  obtain ⟨y, hy⟩ := hR 2 l k L A hp hl hlp hs1 (f : maximalProLExtension k L A l)
  obtain ⟨hGo, hGe, hGz⟩ := hS 2 l k L A hp hl hlp hs1 H hHo y f hy hnp
  obtain ⟨ta, hta, hmv⟩ := hGz _ (charTwoOrdinarity_prim (L := L) (A := A) z hz)
  have hle := charTwoOrdinarity_le H y
  have hyG := charTwoOrdinarity_mem H y
  obtain ⟨hgen, hdeg⟩ := kummer_extension_of_not_pow _ _ hle y hGe hl f hy hnp hyG
  let i1 : Algebra (fixedLayer H) (fixedLayer (fixingSubgroupIn H y)) := (IntermediateField.inclusion hle).toAlgebra
  let i2 : Algebra (fullTowerLayerConstants (fixedLayer H)) (fixedLayer (fixingSubgroupIn H y)) :=
    ((algebraMap (fixedLayer H) (fixedLayer (fixingSubgroupIn H y))).comp
      (algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H))).toAlgebra
  have i3 := @IsScalarTower.of_algebraMap_eq (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) (fixedLayer (fixingSubgroupIn H y))
    _ _ _ _ i1 i2 (fun _ => rfl)
  obtain ⟨y', hy'⟩ := hR 2 l k' L' A' hp hl hlp hs2 (f' : maximalProLExtension k' L' A' l)
  have hnp'0 := hN k L A k' L' A' al z z' hl hz hz' H f f' apply_eq_root_pow_mul ta hta y hy hmv
  have hnp' : ¬ ∃ c : fixedLayer (partnerSubgroup₂ al H), c ^ l = f' := by
    rintro ⟨c, hc⟩
    exact hnp'0 ⟨c, by rw [← hc]; rfl⟩
  obtain ⟨hGo', hGe', -⟩ := hS 2 l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo' y' f' hy' hnp'
  have hle' := charTwoOrdinarity_le (partnerSubgroup₂ al H) y'
  have hyG' := charTwoOrdinarity_mem (partnerSubgroup₂ al H) y'
  obtain ⟨hgen', hdeg'⟩ := kummer_extension_of_not_pow _ _ hle' y' hGe' hl f' hy' hnp' hyG'
  let j1 : Algebra (fixedLayer (partnerSubgroup₂ al H)) (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) :=
    (IntermediateField.inclusion hle').toAlgebra
  let j2 : Algebra (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) :=
    ((algebraMap (fixedLayer (partnerSubgroup₂ al H)) (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y'))).comp
      (algebraMap (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)))).toAlgebra
  have j3 := @IsScalarTower.of_algebraMap_eq (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))
    (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) _ _ _ _ j1 j2 (fun _ => rfl)
  have hEq := hP k L A k' L' A' al z z' hl hz hz' H f f' apply_eq_root_pow_mul y y' hy hy'
  obtain ⟨eE, heE⟩ := hC k L A l _ H hle
  obtain ⟨eE', heE'⟩ := hC k' L' A' l _ (partnerSubgroup₂ al H) hle'
  have hffG := (hF 2 l k L A hp hl hlp hs1 _ hGo).2
  have hffG' := (hF 2 l k' L' A' hp hl hlp hs2 _ hGo').2
  obtain ⟨hffE, hgenE, hcardE⟩ := hT (fullTowerLayerConstants (fixedLayer H)) _ (fixedLayer (fixingSubgroupIn H y)) eE
    (fun x => Subtype.ext (heE x)) hffG
  obtain ⟨hffE', hgenE', hcardE'⟩ := hT (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) _
    (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) eE' (fun x => Subtype.ext (heE' x)) hffG'
  obtain ⟨hgF, hP2F, -⟩ := hR2 H hHo
  obtain ⟨hgE, hP2E, -⟩ := hR2 _ hGo
  change ∀ g : ℤ, _ ↔ IsGenus (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (fixingSubgroupIn H y))))
    (fixedLayer (partnerSubgroup₂ al (fixingSubgroupIn H y))) g at hgE
  change _ = Nat.card (Pic0Tors (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al (fixingSubgroupIn H y))))
    (fixedLayer (partnerSubgroup₂ al (fixingSubgroupIn H y))) 2) at hP2E
  rw [hEq] at hgE hP2E
  obtain ⟨gF, hgF0⟩ := hG _ _ hac1 hff1
  obtain ⟨gE, hgE0⟩ := hG _ _ hac1 hffE
  obtain ⟨CF, hCF⟩ := (PadicSections.Z.cartier_properties 2).1 (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) Nat.prime_two hff1
  obtain ⟨CE, hCE⟩ := (PadicSections.Z.cartier_properties 2).1 (fullTowerLayerConstants (fixedLayer H)) (fixedLayer (fixingSubgroupIn H y)) Nat.prime_two hffE
  obtain ⟨CF', hCF'⟩ := (PadicSections.Z.cartier_properties 2).1 (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))
    Nat.prime_two hff2
  obtain ⟨CE', hCE'⟩ := (PadicSections.Z.cartier_properties 2).1 (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H)))
    (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) Nat.prime_two hffE'
  let c : KummerCyclicCover (k := fullTowerLayerConstants (fixedLayer H)) (F := fixedLayer H) l (fixedLayer (fixingSubgroupIn H y)) :=
    ⟨⟨y, hyG⟩, f, Subtype.ext (by
      show _ = (f : maximalProLExtension k L A l); rw [SubmonoidClass.coe_pow]; exact hy), hgen, hdeg⟩
  let c' : KummerCyclicCover (k := fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (F := fixedLayer (partnerSubgroup₂ al H)) l
      (fixedLayer (fixingSubgroupIn (partnerSubgroup₂ al H) y')) :=
    ⟨⟨y', hyG'⟩, f', Subtype.ext (by
      show _ = (f' : maximalProLExtension k' L' A' l); rw [SubmonoidClass.coe_pow]; exact hy'), hgen', hdeg'⟩
  exact bOut_main l _ _ _ _ _ _ hl hl2 hff1 hffE hff2 hffE' c c' CF CE CF' CE' hCF hCE hCF' hCE'
    (pullComm 2 _ _ _ Nat.prime_two hff1 hffE CF CE hCF hCE)
    (pullComm 2 _ _ _ Nat.prime_two hff2 hffE' CF' CE' hCF' hCE')
    gF gE hgF0 hgE0 ((hgF gF).1 hgF0)
    ((hgenE' gE).2 ((hgE gE).1 ((hgenE gE).1 hgE0)))
    hP2F ((hcardE 2).trans (hP2E.trans (hcardE' 2).symm))
    t BB Df t' BB' Df' h1 h2 h3 h4

end G
end PadicSections

end
