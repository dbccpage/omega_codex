import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.FrobeniusWeilElement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.EmbeddingsOverPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.InertiaFrobeniusChebotarev
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.MarkedLimitPrimes
open NumberField DworkFamily.St
open LocalCorrespondence (lf)
open scoped Pointwise

variable {F : Fld} [NumberField F]

theorem card_eq_absNorm (u : RamanujanSelberg.Pl F) (P : Ideal Zb) (hP : P.under (𝓞 F) = u.asIdeal) :
    Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Ideal.absNorm u.asIdeal := by
  rw [hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem absNorm_ne_zero (u : RamanujanSelberg.Pl F) : Ideal.absNorm u.asIdeal ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]; exact u.ne_bot

theorem emb_at (u : RamanujanSelberg.Pl F) (P : Ideal Zb) [hPm : P.IsMaximal] (hP : P.under (𝓞 F) = u.asIdeal) :
    ∃ i : Qb →+* (lf u).Kb, RegularReciprocity.St.Over u i ∧ ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i = P := by
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.ArtinInductionFamilies.exists_over F u
  obtain ⟨h, hh, e⟩ := ArtinGaloisProofs.ArtinFiniteLevels.trans (F := F) (ArtinGaloisProofs.decLayer.AlgebraicClosurePlaceIdeal u i0) P (ArtinGaloisProofs.decLayer.PZ_isPrime u i0)
    hPm.isPrime ((ArtinGaloisProofs.decLayer.PZ_under_eq_asIdeal hi0).trans hP.symm)
  refine ⟨i0.comp (h⁻¹ : AbsGaloisRat).toRingEquiv.toRingHom, fun a => ?_, ?_⟩
  · have : (h⁻¹ : AbsGaloisRat) (a : Qb) = a := (inv_mem hh) a
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← hi0 a]
    exact congrArg i0 this
  · rw [e]
    ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

theorem local_data (u : RamanujanSelberg.Pl F) (P : Ideal Zb) [hPm : P.IsMaximal] (hP : P.under (𝓞 F) = u.asIdeal) :
    ∃ i : Qb →+* (lf u).Kb, RegularReciprocity.St.Over u i ∧
      (∀ (w : (lf u).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g → g • P = P) ∧
      (∀ g : AbsGaloisRat, g ∈ CharactersWithLocalConditions.Ine P → g ∈ Gal F → ∃ w : (lf u).W, LocalCorrespondence.LF.deg w = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i w g) ∧
      (∀ g : AbsGaloisRat, g ∈ Gal F → (∀ x : Zb, g⁻¹ • x - x ^ Ideal.absNorm u.asIdeal ∈ P) →
        ∃ w : (lf u).W, LocalCorrespondence.LF.deg w = -1 ∧ RegularReciprocity.St.IsWeilGroupImage i w g) := by
  obtain ⟨i, hi, hPZ⟩ := emb_at u P hP
  let pt : WeilDeligneTheory.Pt := ⟨F, inferInstance, u, P, hPm, hP⟩
  have hpre : LocalCorrespondence.Pre (lf u) pt (RingEquiv.refl _) i :=
    ⟨LocalCorrespondence.model_aux_statement_holds (lf u) (lf u) (RingEquiv.refl _) continuous_id, fun a => hi a, fun z => by
      show z ∈ P ↔ _
      rw [← hPZ]; exact Iff.rfl⟩
  obtain ⟨θ, hθ, hdeg, -⟩ := LocalCorrespondence.Fin0.dw3 (lf u) pt (RingEquiv.refl _) i hpre
  have img : ∀ w : (lf u).W, RegularReciprocity.St.IsWeilGroupImage i w (θ w : AbsGaloisRat) := fun w z => hθ w z
  have hq := card_eq_absNorm u P hP
  have stab : ∀ φ : AbsGaloisRat, CharactersWithLocalConditions.IsFrob F P φ → φ • P = P := fun φ hφ =>
    ArtinSatoTate.UnramifiedEulerFactors.stab_of hPm.isPrime (q := Nat.card (𝓞 F ⧸ P.under (𝓞 F))) (by rw [hq]; exact absNorm_ne_zero u) hφ.2
  have Wstab : ∀ g ∈ pt.W, g • P = P := by
    intro g hg
    have : pt.W ≤ MulAction.stabilizer AbsGaloisRat P := (Subgroup.closure_le _).2 fun φ hφ => stab φ hφ
    exact this hg
  refine ⟨i, hi, fun w g hg => ?_, fun g hgI hgF => ?_, fun g hgF hfr => ?_⟩
  · rw [ArtinGaloisProofs.e_loc3.img_uniq hg (img w)]
    exact Wstab _ (θ w).2
  · obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.decLayer.frob_ex (F := F) P (by rw [hP]; exact u.ne_bot)
    have hφg : CharactersWithLocalConditions.IsFrob F P (φ * g) := by
      refine ⟨mul_mem hφ.1 hgF, fun x => ?_⟩
      have h1 : g • x - x ∈ P := hgI x
      have h2 : φ • (g • x - x) ∈ P := by
        have := Ideal.smul_mem_pointwise_smul φ _ P h1
        rwa [stab φ hφ] at this
      have := P.add_mem h2 (hφ.2 x)
      rw [smul_sub, ← mul_smul] at this
      convert this using 1; ring
    have hmem : g ∈ pt.W := by
      have := mul_mem (inv_mem (Subgroup.subset_closure hφ : φ ∈ pt.W)) (Subgroup.subset_closure hφg : φ * g ∈ pt.W)
      rwa [inv_mul_cancel_left] at this
    refine ⟨θ.symm ⟨g, hmem⟩, ?_, ?_⟩
    · rw [← hdeg, MulEquiv.apply_symm_apply]
      exact ((WeilDeligneTheory.weil.ker pt g hmem).1).2 ⟨hgI, hgF⟩
    · have := img (θ.symm ⟨g, hmem⟩)
      rwa [MulEquiv.apply_symm_apply] at this
  · have hfrob : CharactersWithLocalConditions.IsFrob F P g⁻¹ := ⟨inv_mem hgF, fun x => by rw [hq]; exact hfr x⟩
    have hmem : g⁻¹ ∈ pt.W := Subgroup.subset_closure hfrob
    have hmem' : g ∈ pt.W := by simpa using inv_mem hmem
    refine ⟨(θ.symm ⟨g⁻¹, hmem⟩)⁻¹, ?_, ?_⟩
    · have h1 : LocalCorrespondence.LF.deg (θ.symm ⟨g⁻¹, hmem⟩) = 1 := by
        rw [← hdeg, MulEquiv.apply_symm_apply]
        exact ((WeilDeligneTheory.weil.ker pt g⁻¹ hmem).2).2 hfrob
      have : LocalCorrespondence.LF.deg (θ.symm ⟨g⁻¹, hmem⟩)⁻¹ = -LocalCorrespondence.LF.deg (θ.symm ⟨g⁻¹, hmem⟩) := rfl
      rw [this, h1]
    · have e : (θ.symm ⟨g⁻¹, hmem⟩)⁻¹ = θ.symm ⟨g, hmem'⟩ := by
        rw [← map_inv]; congr 1
      rw [e]
      have := img (θ.symm ⟨g, hmem'⟩)
      rwa [MulEquiv.apply_symm_apply] at this

end ArtinGaloisProofs.MarkedLimitPrimes
