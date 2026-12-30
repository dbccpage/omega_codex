import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.DoubleAdjointStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AdjointMaps.HomAfterMorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

private theorem adjoin_subset_of_constants_le {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (L : IntermediateField K Ω) (hL : k0 K k Ω ≤ L) :
    ((IntermediateField.adjoin k (L : Set Ω) : IntermediateField k Ω) : Set Ω) ⊆ L := by
  let L' : IntermediateField k Ω :=
    { L.toSubfield with algebraMap_mem' := fun c => hL ⟨c, rfl⟩ }
  have : IntermediateField.adjoin k (L : Set Ω) ≤ L' :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => hx)
  exact fun x hx => this hx

theorem jacobianGaloisAuxiliaryE_of_adjointHomomorphism (hReturnMapEqPowerMultiple : ReturnMapEqPowerMultiple) (hHM1 : HomMor1) (hZm : FixedAdjoinField.AbelJacobiIsMorphism) (hSwH : SwH) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts)
    (hH0 : ZarhinThetaJacobians.H0) (hGv : ThetaVarieties.GenericValuesStatement) (hC0 : ThetaVarieties.C0) : JacobianGaloisAuxiliaryE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC C' hMd hMd' T₀ Φ d η i hJd T₀' Φ' d' η' i' hJd' hT₀ hT₀' v hv
  have hnp : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)
  have hCl := (hC0 p K k Ω hp hU).1
  obtain ⟨AJ, hAJm, hAJ⟩ := hZm p K k Ω hp hU C hMd T₀ hT₀ Φ d η i hJd
  obtain ⟨AJ', hAJm', hAJ'⟩ := hZm p K k Ω hp hU C' hMd' T₀' hT₀' Φ' d' η' i' hJd'
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC (k0 K k Ω)).1 hCl.2
  obtain ⟨P', hP'⟩ := (hGv p K k Ω hp hU C' hMd'.1 (k0 K k Ω)).1 hCl.2
  obtain ⟨z, hzAJ, hiz⟩ := hAJ P
  obtain ⟨z', hzAJ', hiz'⟩ := hAJ' P'
  have hGc := hJG.1 p K k Ω hp hU C.g T₀ hT₀ C Φ d η i hMd hJd P hP z hiz
  have hGc' := hJG.1 p K k Ω hp hU C'.g T₀' hT₀' C' Φ' d' η' i' hMd' hJd' P' hP' z' hiz'
  have hptF : ∀ (D : Cv K Ω) (Q : D.CurvePlace₂), k0 K k Ω ≤ D.ptF (k0 K k Ω) Q :=
    fun D Q a ha => IntermediateField.subset_adjoin _ _ (Or.inl ha)
  obtain ⟨e, hu₁⟩ := (hH0 p K k Ω hp hU C.g C'.g T₀ T₀' hT₀ hT₀' 1 _ _ 1 hGc hnp).2.1 v hv
  have hMor1 : Mor k C T₀' ((p ^ e • v) ∘ AJ) :=
    hHM1 p K k Ω hp hU C hC T₀ Φ d η i hJd C.g C'.g T₀ T₀' hT₀ hT₀' _ hu₁.1 AJ hAJm P hP
      (fun y hy => fun a ha => adjoin_subset_of_constants_le _ (hptF C P) (hu₁.2 0 y (by show (p ^ e • v) (ZarhinThetaJacobians.cl T₀ z) = _; rw [← hzAJ]; exact hy) ha))
  obtain ⟨v₁, hv₁H, hv₁⟩ :=
    hSwH p K k Ω hp hU C'.g T₀' hT₀' C hC T₀ Φ d η i hJd hT₀ _ hMor1
  obtain ⟨e', hu₂⟩ := (hH0 p K k Ω hp hU C'.g C.g T₀' T₀ hT₀' hT₀ 1 _ _ 1 hGc' hnp).2.1 v₁ hv₁H
  have hMor2 : Mor k C' T₀ ((p ^ e' • v₁) ∘ AJ') :=
    hHM1 p K k Ω hp hU C' hMd'.1 T₀' Φ' d' η' i' hJd' C'.g C.g T₀' T₀ hT₀' hT₀ _ hu₂.1 AJ' hAJm' P' hP'
      (fun y hy => fun a ha => adjoin_subset_of_constants_le _ (hptF C' P') (hu₂.2 0 y (by show (p ^ e' • v₁) (ZarhinThetaJacobians.cl T₀' z') = _; rw [← hzAJ']; exact hy) ha))
  obtain ⟨v₂, hv₂H, hv₂⟩ :=
    hSwH p K k Ω hp hU C.g T₀ hT₀ C' hMd'.1 T₀' Φ' d' η' i' hJd' hT₀' _ hMor2
  have hEq := hReturnMapEqPowerMultiple p K k Ω hp hU C C' hMd hMd' T₀ Φ d η i hJd T₀' Φ' d' η' i' hJd' hT₀ hT₀'
    AJ AJ' hAJ hAJ' _ v₁ v₂ e' hu₁.1 hv₁H hv₂H hMor1 hMor2 hv₁ hv₂
  have hinf : AJ' C'.inf = 0 := by
    obtain ⟨y, hy, hiy⟩ := hAJ' C'.inf
    rw [sub_self] at hiy
    have : y = 0 := i'.injective (Subtype.ext (by rw [hiy, map_zero]; rfl))
    rw [hy, this]; rfl
  refine ⟨((p ^ (e' + e) : ℕ) : ℤ), by exact_mod_cast (pow_pos hp.pos _).ne', _, hMor2, ?_, ?_⟩
  · show (p ^ e' • v₁) (AJ' C'.inf) = 0
    rw [hinf, map_zero]
  · intro a X'
    rw [← hv₂, hEq, natCast_zsmul]
    simp only [AddMonoidHom.smul_apply, smul_smul, ← pow_add]

end PadicSections.G.Mv
