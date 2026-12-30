import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.KummerAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace DivisibleDivisorRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem top_mem (D : HDiv k L) (c : ℕ) (hDS : ∀ V, V ∉ S → ((l ^ c : ℕ) : ℤ) ∣ D V) (f : L)
    (hf : f ≠ 0) (hfD : IsDivOf k L f D) :
    letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
    Units.mk0 (ptTwBigK_e (A := A) (l := l) S f) ((map_ne_zero _).2 hf) ∈
      twUSet k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) (l ^ c) := by
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  set e := ptTwBigK_e (A := A) (l := l) S with he
  have hcomp : ∀ x : k, e (algebraMap k L x) =
      algebraMap k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) ((RingEquiv.refl k) x) := fun x => rfl
  refine ⟨PicZeroTorsionTransport.divEquiv (RingEquiv.refl k) e hcomp D,
    (PicZeroTorsionTransport.isDivOf_iff (RingEquiv.refl k) e hcomp f D).1 hfD, ?_⟩
  intro W hW
  obtain ⟨V, rfl⟩ := UnivB.pmap_surj (RingEquiv.refl k) e hcomp W
  rw [PicZeroTorsionTransport.divEquiv_apply]
  have hV : V ∉ S := by
    intro hV
    apply hW
    refine ⟨V, hV, ?_⟩
    ext x
    show e.symm (e x) ∈ V.1 ↔ x ∈ V.1
    rw [RingEquiv.symm_apply_apply]
  exact hDS V hV

theorem root (hB : twBase k L A l) (c : ℕ) (f : L) (hf : f ≠ 0) (D : HDiv k L) (hfD : IsDivOf k L f D)
    (hDS : ∀ V, V ∉ S → ((l ^ c : ℕ) : ℤ) ∣ D V) :
    ∃ y : twT k L A l S, y ^ (l ^ c) = algebraMap L _ f := by
  obtain ⟨hk, hF, hA, halg, hl, hl0⟩ := hB
  haveI := hk
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hK := towerKummerTheory_of_layerTowerEqTower twLayer k L A l S ⟨hk, hF, hA, halg, hl, hl0⟩ z hz ⊤
    (by rw [Subgroup.coe_top]; exact isOpen_univ) c
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  exact hK.1 _ (top_mem (A := A) (l := l) D c hDS f hf hfD)

end DivisibleDivisorRoot
end G
end PadicSections

end
