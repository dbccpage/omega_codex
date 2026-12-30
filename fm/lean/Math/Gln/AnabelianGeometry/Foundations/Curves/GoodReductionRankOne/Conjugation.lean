import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2Conj_genus {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F']
    [Algebra K' F'] (eK : K ≃+* K') (eF : F ≃+* F')
    (h : ∀ c, eF (algebraMap K F c) = algebraMap K' F' (eK c)) {g : ℤ} (hg : IsGenus K F g) :
    IsGenus K' F' g := by
  have hc : ∀ D : HDiv K F, ∀ (r : K) (m : LSp D),
      UnivC.lequiv eK eF h D (r • m) = eK r • UnivC.lequiv eK eF h D m :=
    fun D r m => Subtype.ext (UnivA.ringEquiv_map_smul_of_algebraMap_comm eK eF h r (m : F))
  refine ⟨fun D' => ?_, ?_⟩
  · obtain ⟨D, rfl⟩ := Finsupp.mapDomain_surjective (UnivB.pmap_surj eK eF h) D'
    obtain ⟨hfin, hle⟩ := hg.1 D
    have := hfin
    refine ⟨UnivA.finite_semi eK (UnivC.lequiv eK eF h D) (hc D), ?_⟩
    rw [UnivC.deg_map eK eF h, ← UnivA.finrank_semi eK (UnivC.lequiv eK eF h D) (hc D)]
    exact hle
  · obtain ⟨D, hD⟩ := hg.2
    refine ⟨D.mapDomain (UnivB.pmap eK eF h), ?_⟩
    rw [UnivC.deg_map eK eF h, ← UnivA.finrank_semi eK (UnivC.lequiv eK eF h D) (hc D)]
    exact hD

theorem grdOne2Conj_good {k₁ F : Type} [Field k₁] [Field F] (ι : k₁ →+* F) (O : ValuationSubring k₁)
    (w : ValuationSubring F) (τ : F ≃+* F) (hτ : ∀ c, τ (ι c) = ι c) {g : ℤ}
    (hw : grdOneGood ι O w g) : grdOneGood ι O (w.comap τ.toRingHom) g := by
  obtain ⟨h, hF, hG⟩ := hw
  have h' : valuationLiesOverAlong ι O (w.comap τ.toRingHom) := fun c => by
    rw [ValuationSubring.mem_comap]
    change τ (ι c) ∈ w ↔ _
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
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply (x : F))
      right_inv := fun y => Subtype.ext (τ.apply_symm_apply (y : F))
      map_mul' := fun x y => Subtype.ext (map_mul τ (x : F) (y : F))
      map_add' := fun x y => Subtype.ext (map_add τ (x : F) (y : F)) }
  let eF : IsLocalRing.ResidueField w ≃+* IsLocalRing.ResidueField (w.comap τ.toRingHom) :=
    IsLocalRing.ResidueField.mapEquiv e.symm
  letI := (grdOneResHom ι O w h).toAlgebra
  letI := (grdOneResHom ι O (w.comap τ.toRingHom) h').toAlgebra
  have hc : ∀ c, eF (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) c) =
      algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (w.comap τ.toRingHom))
        ((RingEquiv.refl _) c) := by
    intro c
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    show IsLocalRing.residue _ (e.symm (grdOneLoc ι O w h c0)) =
      IsLocalRing.residue _ (grdOneLoc ι O _ h' c0)
    congr 1
    apply Subtype.ext
    change τ.symm (ι c0) = ι c0
    exact τ.injective (by rw [RingEquiv.apply_symm_apply, hτ])
  exact ⟨UnivA.isFunField_transfer (RingEquiv.refl _) eF hc hF,
    grdOne2Conj_genus (RingEquiv.refl _) eF hc hG⟩

theorem grdOne2Conj_comap {L M : Type} [Field L] [Field M] [Algebra L M] (N : IntermediateField L M)
    [Normal L N] (σ : M ≃ₐ[L] M) (W : ValuationSubring M) :
    (W.comap σ.toRingEquiv.toRingHom).comap N.val.toRingHom =
      (W.comap N.val.toRingHom).comap (σ.restrictNormal N).toRingEquiv.toRingHom := by
  ext x
  simp only [ValuationSubring.mem_comap]
  change σ (x : M) ∈ W ↔ ((σ.restrictNormal N x : N) : M) ∈ W
  rw [show ((σ.restrictNormal N x : N) : M) = σ (x : M) from AlgEquiv.restrictNormal_commutes σ N x]

theorem grdOne2Conj_holds : GoodReductionConjugateRing := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW σ N hN gN _ _ hgood
  have hGal : IsGalois L N := hN.2
  haveI hNo : Normal L N := @IsGalois.to_normal _ _ _ _ _ hGal
  have e := grdOne2Conj_comap N σ W
  have hτ : ∀ c : k₁, (σ.restrictNormal N).toRingEquiv
      (grdOneIota (k₁ := k₁) N c) = grdOneIota (k₁ := k₁) N c :=
    fun c => AlgEquiv.commutes _ (algebraMap k₁ L c)
  rw [e]
  exact grdOne2Conj_good (grdOneIota (k₁ := k₁) N) O _ _ hτ hgood

end G
end PadicSections
