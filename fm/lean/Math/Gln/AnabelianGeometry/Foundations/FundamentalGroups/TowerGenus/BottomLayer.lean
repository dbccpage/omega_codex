import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def ptTwBigK_e (S : Set (HPlace k L)) : L ≃+* towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
  RingEquiv.ofBijective (algebraMap L (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))))
    ⟨(algebraMap L _).injective, fun x => by
      have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
      have h : IntermediateField.fixedField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) = ⊥ := by
        rw [← IntermediateField.fixingSubgroup_bot]
        exact InfiniteGalois.fixedField_fixingSubgroup ⊥
      have hx : (x : twT k L A l S) ∈ (⊥ : IntermediateField L (twT k L A l S)) := h ▸ x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨c, Subtype.ext hc⟩⟩

theorem ptTwBigK_e_apply (S : Set (HPlace k L)) (x : L) :
    ptTwBigK_e (A := A) (l := l) S x = algebraMap L _ x := rfl

theorem ptTwBigK_genus (S : Set (HPlace k L)) {g : ℤ} (hg : IsGenus k L g) :
    letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
    IsGenus k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) g := by
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  exact isGenus_of_ringEquiv₂ (RingEquiv.refl k) (ptTwBigK_e (A := A) (l := l) S) (fun c => rfl) hg

def bottomLayerPlace (S : Set (HPlace k L)) (V : HPlace k L) :
    letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
    HPlace k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) :=
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  ⟨V.1.comap (ptTwBigK_e (A := A) (l := l) S).symm.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      have : (ptTwBigK_e (A := A) (l := l) S).symm (algebraMap k _ c) = algebraMap k L c :=
        (ptTwBigK_e S).symm_apply_apply (algebraMap k L c)
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this]
      exact V.2.1 c,
    fun h => V.2.2 (by
      ext x
      simp only [ValuationSubring.mem_top, iff_true]
      have : ptTwBigK_e (A := A) (l := l) S x ∈
          V.1.comap (ptTwBigK_e (A := A) (l := l) S).symm.toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply] at this
      exact this)⟩

theorem bottomLayerPlace_comap (S : Set (HPlace k L)) (V : HPlace k L) :
    (bottomLayerPlace (A := A) (l := l) S V).1.comap
      (algebraMap L (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)))) = V.1 := by
  ext x
  show (ptTwBigK_e (A := A) (l := l) S).symm (ptTwBigK_e (A := A) (l := l) S x) ∈ V.1 ↔ x ∈ V.1
  rw [RingEquiv.symm_apply_apply]

theorem ptTwBigK_set (S : Set (HPlace k L)) :
    (letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)); layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) =
      bottomLayerPlace (A := A) (l := l) S '' S := by
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  ext W
  constructor
  · rintro ⟨V₀, hV₀, e⟩
    refine ⟨V₀, hV₀, Subtype.ext ?_⟩
    ext x
    show (ptTwBigK_e (A := A) (l := l) S).symm x ∈ V₀.1 ↔ x ∈ W.1
    rw [← e]
    show ptTwBigK_e (A := A) (l := l) S ((ptTwBigK_e (A := A) (l := l) S).symm x) ∈ W.1 ↔ x ∈ W.1
    rw [RingEquiv.apply_symm_apply]
  · rintro ⟨V₀, hV₀, rfl⟩
    exact ⟨V₀, hV₀, bottomLayerPlace_comap S V₀⟩

theorem ptTwBigK_inj (S : Set (HPlace k L)) :
    Function.Injective (bottomLayerPlace (A := A) (l := l) S) := by
  intro V V' h
  apply Subtype.ext
  rw [← bottomLayerPlace_comap (A := A) (l := l) S V, ← bottomLayerPlace_comap (A := A) (l := l) S V', h]

end G
end PadicSections

end
