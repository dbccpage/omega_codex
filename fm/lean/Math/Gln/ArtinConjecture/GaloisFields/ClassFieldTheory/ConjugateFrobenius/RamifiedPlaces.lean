import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.HeckeCharacterOnUnits
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.FrobeniusDegrees
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.ReductionToSelfConjugate
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

lemma under_eq_iff {K : Fld} {Q Q' : Ideal Zb} :
    Q.under (𝓞 K) = Q'.under (𝓞 K) ↔ ∀ z : Zb, (z : DworkFamily.St.Qb) ∈ K → (z ∈ Q ↔ z ∈ Q') := by
  constructor
  · intro h z hz
    have hint : IsIntegral ℤ (⟨z, hz⟩ : K) :=
      (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 z.2
    let a : 𝓞 K := ⟨⟨z, hz⟩, hint⟩
    have ha : algebraMap (𝓞 K) Zb a = z := NumberField.RingOfIntegers.ext rfl
    have := congrArg (fun I : Ideal (𝓞 K) => a ∈ I) h
    simp only [Ideal.under, Ideal.mem_comap, ha] at this
    exact Iff.of_eq this
  · intro h
    ext a
    simp only [Ideal.under, Ideal.mem_comap]
    exact h _ (a : K).2

lemma under_smul_stab {K : Fld} {s : AbsGaloisRat} (hs' : ∀ x ∈ K, s⁻¹ x ∈ K) {Q Q' : Ideal Zb}
    (h : Q.under (𝓞 K) = Q'.under (𝓞 K)) : (s • Q).under (𝓞 K) = (s • Q').under (𝓞 K) := by
  rw [under_eq_iff] at h ⊢
  intro z hz
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact h _ (hs' _ hz)

lemma exists_ind {p : ℕ} [Fact p.Prime] (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) : ∃ P0 : Ideal Zb, DworkFamily.St.Ind j P0 := by
  refine ⟨{ carrier := {x | ‖j x‖ < 1}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun x => Iff.rfl⟩
  · intro a b ha hb
    show ‖j ((a + b : Zb) : DworkFamily.St.Qb)‖ < 1
    push_cast
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  · show ‖j ((0 : Zb) : DworkFamily.St.Qb)‖ < 1
    simp
  · intro c x hx
    show ‖j ((c * x : Zb) : DworkFamily.St.Qb)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    calc ‖j c‖ * ‖j x‖ ≤ 1 * ‖j x‖ := mul_le_mul_of_nonneg_right (ArtinGaloisProofs.LocalArtinImage.ind_le_one j c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx

section G
variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D)

lemma complexConj_mul_self : A.c0 * A.c0 = 1 := cc_sq A.hc0
lemma complexConj_inv : A.c0⁻¹ = A.c0 := cc_inv A.hc0

lemma c0_stab {L : Fld} (hL : L ≤ D.kF ⊔ A.M) : ∀ x ∈ L, A.c0⁻¹ x ∈ L := by
  intro x hx; rw [complexConj_inv]; exact ArtinGaloisProofs.CMFieldArtinMap.stab A hL hx

def wb (v : D.P) : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)) :=
  (WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) (A.c0⁻¹ • (ref A v).P) (smul_max _ (ref A v).max)).v

lemma under_smul_ref_eq_wb_asIdeal (v : D.P) : (A.c0⁻¹ • (ref A v).P).under (𝓞 ↥(D.kF ⊔ A.M)) = (wb A v).asIdeal :=
  (WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) (A.c0⁻¹ • (ref A v).P) (smul_max _ (ref A v).max)).ov

lemma kk_le_Gv_of_datum : D.kk ≤ A.Gv := A.hGv.1
lemma coefficientField_le_auxiliaryField : B.E ≤ A.Gv := A.hE.trans A.hGv.1

theorem small_mem (R : Ideal Zb) (hR : R.IsMaximal) (hs : LieOverSamePlace A.Gv R A.Pv) :
    ∃ v : D.P, R.under (𝓞 ↥(D.kF ⊔ A.M)) = (wv A v).asIdeal := by
  have hkk : R.under (𝓞 D.kk) = D.vv.asIdeal :=
    (ArtinGaloisProofs.LocalArtinImage.under_tower (kk_le_Gv_of_datum A) hs).trans A.hPv.2
  let vF := (WeilDeligneTheory.ptP D.F inferInstance R hR).v
  have hvF : R.under (𝓞 D.F) = vF.asIdeal := (WeilDeligneTheory.ptP D.F inferInstance R hR).ov
  obtain ⟨P0, hP0⟩ := exists_ind B.jp
  have hE : LieOverSamePlace B.E R P0 := A.vp R P0 ⟨hR, hkk⟩ hP0
  have hv : vF ∈ D.P := by
    simp only [ArtinGalois.Fam.Datum.P, A.usesPlaceSet, if_true]
    refine ⟨(WeilDeligneTheory.ptP D.kF inferInstance R hR).v, ⟨R, hR, (WeilDeligneTheory.ptP D.kF inferInstance R hR).ov, hvF⟩,
      ⟨(WeilDeligneTheory.ptP B.E inferInstance R hR).v, ⟨R, hR, (WeilDeligneTheory.ptP D.kF inferInstance R hR).ov,
        (WeilDeligneTheory.ptP B.E inferInstance R hR).ov⟩, fun x => ?_⟩, ⟨R, hR, (WeilDeligneTheory.ptP D.kF inferInstance R hR).ov, hkk⟩⟩
    rw [← (WeilDeligneTheory.ptP B.E inferInstance R hR).ov]
    show algebraMap (𝓞 B.E) Zb x ∈ R ↔ _
    have := congrArg (fun I : Ideal (𝓞 B.E) => x ∈ I) hE
    simp only [Ideal.under, Ideal.mem_comap] at this
    rw [Iff.of_eq this]
    exact hP0 _
  let v : D.P := ⟨vF, hv⟩
  refine ⟨v, ?_⟩
  set r := ref A v
  have hpr : (B.p : Zb) ∈ r.P := ArtinGaloisProofs.LocalArtinImage.prime_mem_refEmbedding_ideal A r
  obtain ⟨τ, hτ, hτP⟩ := ArtinGalois.Fam.LocalArtinImage.galTrans_holds D.F inferInstance r.P R r.max hR
    (r.underF.trans hvF.symm)
  have hEτ : (τ • r.P).under (𝓞 B.E) = r.P.under (𝓞 B.E) := by
    rw [hτP]
    exact ArtinGaloisProofs.LocalArtinImage.under_tower (coefficientField_le_auxiliaryField A) (hs.trans r.small.symm)
  have τE : τ ∈ Gal B.E := ArtinGaloisProofs.LocalArtinImage.splitE ArtinGalois.Fam.LocalArtinImage.galTrans_holds B r.P r.max hpr τ hEτ
  have τkF : τ ∈ Gal D.kF := by
    show τ ∈ (B.E ⊔ D.F).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨τE, hτ⟩
  have hkF : LieOverSamePlace D.kF r.P R := by
    rw [← hτP]; exact (ArtinGaloisProofs.LocalArtinImage.under_smul τkF r.P).symm
  have := r.uniq R hR (r.kf.trans hkF) hs
  rw [← under_ref_eq_wv_asIdeal A v]
  exact this.symm

lemma c0_stab' {L : Fld} (hL : L ≤ D.kF ⊔ A.M) : ∀ x ∈ L, (A.c0⁻¹)⁻¹ x ∈ L := by
  intro x hx; rw [inv_inv]; exact ArtinGaloisProofs.CMFieldArtinMap.stab A hL hx

theorem exists_under_eq_conjugatePlace (R : Ideal Zb) (hR : R.IsMaximal) (hs : LieOverSamePlace A.Gv R (A.c0 • A.Pv)) :
    ∃ v : D.P, R.under (𝓞 ↥(D.kF ⊔ A.M)) = (wb A v).asIdeal := by
  have hs' : LieOverSamePlace A.Gv (A.c0⁻¹ • R) A.Pv := by
    have := under_smul_stab (s := A.c0⁻¹) (c0_stab' A A.hGv.2) hs
    rwa [inv_smul_smul] at this
  obtain ⟨v, hv⟩ := small_mem A (A.c0⁻¹ • R) (smul_max _ hR) hs'
  refine ⟨v, ?_⟩
  have := under_smul_stab (s := A.c0⁻¹) (c0_stab' A le_rfl) (hv.trans (under_ref_eq_wv_asIdeal A v).symm)
  rw [← under_smul_ref_eq_wb_asIdeal A v, ← this, smul_smul, complexConj_inv, complexConj_mul_self, one_smul]

theorem place_wv_ne_place_wb (v v' : D.P) : wv A v ≠ wb A v' := by
  intro e
  obtain ⟨_, _, -, -, -, -, -, -, hdist⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have h1 : LieOverSamePlace A.Gv (A.c0⁻¹ • (ref A v').P) (A.c0 • A.Pv) := by
    have := under_smul_stab (s := A.c0⁻¹) (c0_stab' A A.hGv.2) (ref A v').small
    rwa [complexConj_inv] at this ⊢
  exact hdist _ _ (ref A v).small h1 ((under_ref_eq_wv_asIdeal A v).trans ((congrArg HeightOneSpectrum.asIdeal e).trans (under_smul_ref_eq_wb_asIdeal A v').symm))

lemma F_le_k : D.F ≤ D.kF ⊔ A.M := le_trans le_sup_right le_sup_left

theorem eq_of_reference_under_eq {v v' : D.P} (h : (ref A v).P.under (𝓞 ↥(D.kF ⊔ A.M)) = (ref A v').P.under (𝓞 ↥(D.kF ⊔ A.M))) :
    v = v' := by
  have := ArtinGaloisProofs.LocalArtinImage.under_tower (F_le_k A) h
  rw [(ref A v).underF, (ref A v').underF] at this
  exact Subtype.ext (HeightOneSpectrum.ext this)

theorem smallPlace_injective : Function.Injective (wv A) := fun v v' e =>
  eq_of_reference_under_eq A ((under_ref_eq_wv_asIdeal A v).trans ((congrArg HeightOneSpectrum.asIdeal e).trans (under_ref_eq_wv_asIdeal A v').symm))

theorem conjugateSmallPlace_injective : Function.Injective (wb A) := fun v v' e => by
  have h := (under_smul_ref_eq_wb_asIdeal A v).trans ((congrArg HeightOneSpectrum.asIdeal e).trans (under_smul_ref_eq_wb_asIdeal A v').symm)
  have := under_smul_stab (s := A.c0) (by
    intro x hx; rw [complexConj_inv]; exact ArtinGaloisProofs.CMFieldArtinMap.stab A le_rfl hx) h
  rw [smul_inv_smul, smul_inv_smul] at this
  exact eq_of_reference_under_eq A this

theorem p_mem_smallPlace (v : D.P) : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (wv A v).asIdeal := by
  rw [← under_ref_eq_wv_asIdeal, ArtinGaloisProofs.LocalArtinImage.natCast_mem_under]; exact ArtinGaloisProofs.LocalArtinImage.prime_mem_refEmbedding_ideal A (ref A v)

theorem p_mem_conjugateSmallPlace (v : D.P) : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ (wb A v).asIdeal := by
  rw [← under_smul_ref_eq_wb_asIdeal, ArtinGaloisProofs.LocalArtinImage.natCast_mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : (A.c0⁻¹)⁻¹ • (B.p : Zb) = B.p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb (A.c0⁻¹)⁻¹) B.p
  rw [e]; exact ArtinGaloisProofs.LocalArtinImage.prime_mem_refEmbedding_ideal A (ref A v)

end G
end ArtinGaloisProofs.RamifiedPrimeReciprocity
