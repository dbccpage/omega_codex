import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Conjugation
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem goodReduction_comap_ringEquiv {k₁ F F' : Type} [Field k₁] [Field F] [Field F'] (ι : k₁ →+* F)
    (ι' : k₁ →+* F') (O : ValuationSubring k₁) (w : ValuationSubring F) (τ : F' ≃+* F)
    (hτ : ∀ c, τ (ι' c) = ι c) {g : ℤ}
    (hw : grdOneGood ι O w g) : grdOneGood ι' O (w.comap τ.toRingHom) g := by
  obtain ⟨h, hF, hG⟩ := hw
  have h' : valuationLiesOverAlong ι' O (w.comap τ.toRingHom) := fun c => by
    rw [ValuationSubring.mem_comap]
    change τ (ι' c) ∈ w ↔ _
    rw [hτ]
    exact h c
  refine ⟨h', ?_⟩
  let e : (w.comap τ.toRingHom) ≃+* w :=
    { toFun := fun x => ⟨τ x, x.2⟩
      invFun := fun y => ⟨τ.symm y, by
        rw [ValuationSubring.mem_comap]
        change τ (τ.symm y) ∈ w
        rw [RingEquiv.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply (x : F'))
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply (y : F))
      map_mul' := fun x y => Subtype.ext (map_mul τ (x : F') (y : F'))
      map_add' := fun x y => Subtype.ext (map_add τ (x : F') (y : F')) }
  let eF : IsLocalRing.ResidueField w ≃+* IsLocalRing.ResidueField (w.comap τ.toRingHom) :=
    IsLocalRing.ResidueField.mapEquiv e.symm
  letI := (grdOneResHom ι O w h).toAlgebra
  letI := (grdOneResHom ι' O (w.comap τ.toRingHom) h').toAlgebra
  have hc : ∀ c, eF (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) c) =
      algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (w.comap τ.toRingHom))
        ((RingEquiv.refl _) c) := by
    intro c
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    show IsLocalRing.residue _ (e.symm (grdOneLoc ι O w h c0)) =
      IsLocalRing.residue _ (grdOneLoc ι' O _ h' c0)
    congr 1
    apply Subtype.ext
    change τ.symm (ι c0) = ι' c0
    exact τ.injective (by rw [RingEquiv.apply_symm_apply, hτ])
  exact ⟨UnivA.isFunField_transfer (RingEquiv.refl _) eF hc hF,
    grdOne2Conj_genus (RingEquiv.refl _) eF hc hG⟩

theorem residueCurve_isFunField_of_stable (hSt : StableRingGoodOnFiniteLayers) : ResidueCurveFunctionFieldGenus := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  let M := twT k₁ L A l (Set.range S)
  let B : IntermediateField L M := ⊥
  let τ : L ≃+* B := (IntermediateField.botEquiv L M).symm.toRingEquiv
  have hτv : ∀ x : L, ((τ x : B) : M) = algebraMap L M x := fun x => rfl
  have hτ : ∀ c : k₁, τ (algebraMap k₁ L c) = grdOneIota (k₁ := k₁) B c := fun c =>
    Subtype.ext (hτv _)
  have hgen : grdOneGen (k₁ := k₁) B (g : ℤ) := by
    letI := (grdOneIota (k₁ := k₁) B).toAlgebra
    exact grdOne2Conj_genus (RingEquiv.refl k₁) τ (fun c => hτ c) hC.2.1
  have hgood := hSt hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS B inferInstance (g : ℤ) hgen
  have h2 := goodReduction_comap_ringEquiv (grdOneIota (k₁ := k₁) B) (algebraMap k₁ L) O _ τ hτ hgood
  have hw : (W.comap B.val.toRingHom).comap τ.toRingHom = towerRingComapBase W := by
    ext x
    simp only [ValuationSubring.mem_comap]
    rfl
  rw [hw] at h2
  obtain ⟨h, hF, hGn⟩ := h2
  exact ⟨hF, hGn⟩

end G
end PadicSections
