import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsOfConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerActionOnRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem top_mem (D : HDiv k L) (hDS : ∀ V, V ∉ S → D V = 0) (c : ℕ) (f : L)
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
  rw [hDS V hV]
  exact dvd_zero _

theorem div0 {f f0 : L} (hf0 : f0 ≠ 0) {D : HDiv k L} (hf : IsDivOf k L f D) (h0 : IsDivOf k L f0 D) :
    IsDivOf k L (f * f0⁻¹) 0 := by
  intro V t ht
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  rw [map_mul, map_inv₀, hf V t ht, h0 V t ht, Finsupp.zero_apply, zpow_zero,
    mul_inv_cancel₀ (zpow_ne_zero _ ht0)]

theorem kummer_action_on_root (hB : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z) (c : ℕ) (f0 : L) (hf0 : f0 ≠ 0)
    (D : HDiv k L) (hD : IsDivOf k L f0 D) (hDS : ∀ V, V ∉ S → D V = 0) :
    ∃ ka : towerGaloisGroup₂ k L A l S →* Multiplicative (ZMod (l ^ c)), IsOpen (ka.ker : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ f : L, f ≠ 0 → IsDivOf k L f D → (∃ y : twT k L A l S, y ^ (l ^ c) = algebraMap L _ f) ∧
        ∀ y : twT k L A l S, y ^ (l ^ c) = algebraMap L _ f → ∀ σ : towerGaloisGroup₂ k L A l S,
          σ y = algebraMap L _ (algebraMap k L (z c)) ^ (Multiplicative.toAdd (ka σ)).val * y := by
  obtain ⟨hk, hF, hA, halg, hl, hl0⟩ := hB
  haveI := hk
  have hK := towerKummerTheory_of_layerTowerEqTower twLayer k L A l S ⟨hk, hF, hA, halg, hl, hl0⟩ z hz ⊤
    (by rw [Subgroup.coe_top]; exact isOpen_univ) c
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  have hmem := fun f hf hfD => top_mem (A := A) (l := l) D hDS c f hf hfD
  obtain ⟨ch, hch, hrel⟩ := hK.2.2.2.1 _ (hmem f0 hf0 hD)
  let ι : towerGaloisGroup₂ k L A l S →* (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
    { toFun := fun σ => ⟨σ, Subgroup.mem_top σ⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hι : Continuous ι := Continuous.subtype_mk continuous_id _
  refine ⟨ch.comp ι, ?_, ?_⟩
  · have : ((ch.comp ι).ker : Set (towerGaloisGroup₂ k L A l S)) = ι ⁻¹' (ch.ker : Set _) := by
      ext σ; simp [MonoidHom.mem_ker]
    rw [this]; exact hch.preimage hι
  have hL : Module.finrank k (LSp (0 : HDiv k L)) = 1 := by
    obtain ⟨-, -, -, hL, -⟩ := PadicSections.V.CBaseT_base k L hF
    exact hL
  obtain ⟨y0, hy0⟩ := hK.1 _ (hmem f0 hf0 hD)
  have hy0' : y0 ^ (l ^ c) = algebraMap L _ f0 := hy0
  have hN : l ^ c ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hy00 : y0 ≠ 0 := by
    rintro rfl
    rw [zero_pow hN] at hy0'
    exact hf0 ((algebraMap L (twT k L A l S)).injective (by rw [← hy0', map_zero]))
  intro f hf hfD
  refine ⟨hK.1 _ (hmem f hf hfD), fun y hy σ => ?_⟩
  obtain ⟨c1, hc1⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hL (div0 hf0 hfD hD)
  have hw : (y / y0) ^ (l ^ c) = algebraMap L _ (algebraMap k L c1) := by
    rw [div_pow, hy, hy0', ← hc1, ← div_eq_mul_inv, map_div₀]
  obtain ⟨c2, hc2⟩ := KummerRootsOfConstants.root_const (Nat.one_le_iff_ne_zero.2 hN) (y / y0) c1 hw
  have hyw : y = algebraMap L _ (algebraMap k L c2) * y0 := by
    rw [← hc2, div_mul_cancel₀ _ hy00]
  have h1 := hrel ⟨σ, Subgroup.mem_top σ⟩ y0 hy0'
  rw [hyw, map_mul, AlgEquiv.commutes]
  change _ * σ y0 = _
  rw [h1]
  exact mul_left_comm _ _ _

end KummerActionOnRoot
end G
end PadicSections
