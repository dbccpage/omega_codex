import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.PrincipalUnitPowers
import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalarsWithDescent
import Gln.ArtinConjecture.GaloisFields.Assembly.LargeScalars.ScalarField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeIndex
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.HeckeAlgebraMap
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical NumberField
open Polynomial
open ArtinSoluble.Main (Data FamilyTheorems Ground)
open DworkFamily.St (Fld Gal Ql)

namespace ArtinGaloisProofs.LocalCharacterNearOne

lemma fields {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (Gr : Ground Δ c) (hGrF : Gr.D.F = Δ.d9.F)
    (K0 : Fld) (hSol : ArtinGalois.BEnd.Sol K0 Δ.d1.L) :
    Gr.D.K = Δ.d9.K ∧ K0 ⊔ Δ.d2.k ⊔ Δ.d9.F ≤ Gr.D.K ∧ Gr.D.kF ≤ K0 ⊔ Δ.d2.k ⊔ Δ.d9.F := by
  have hDK : Gr.D.K = Δ.d9.K := by rw [Gr.datumOf.2.1, hGrF]; rfl
  refine ⟨hDK, ?_, ?_⟩
  · rw [hDK]
    show K0 ⊔ Δ.d2.k ⊔ Δ.d9.F ≤ Δ.d1.L ⊔ Δ.d2.k ⊔ Δ.d9.F ⊔ DworkFamily.St.cyc B.p
    exact sup_le (sup_le (hSol.1.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (le_sup_right.trans (le_sup_left.trans le_sup_left))) (le_sup_right.trans le_sup_left)
  · show B.E ⊔ Gr.D.F ≤ K0 ⊔ Δ.d2.k ⊔ Δ.d9.F
    rw [Δ.base.2.2.2.2, hGrF]
    refine sup_le ?_ le_sup_right
    show Δ.d2.E ≤ _
    exact (le_sup_left.trans le_sup_left : Δ.d2.E ≤ Δ.d2.k).trans (le_sup_right.trans le_sup_left)

end ArtinGaloisProofs.LocalCharacterNearOne

namespace ArtinGaloisProofs.LocalCharacterNearOne
open ArtinGalois.Data (IndRep)

lemma psiEta_one {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (g : DworkFamily.St.AbsGaloisRat) :
    (A.psiEta 1 g).val 0 0 = (A.ψ g).val 0 0 := by
  simp [ArtinGalois.Fam.F0.psiEta]

lemma main_at {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (hF : FamilyTheorems) (hD : ArtinGalois.Fam.DescentsExistUnique)
    (Gr : Ground Δ c) (hGrF : Gr.D.F = Δ.d9.F) (K0 : Fld) [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)]
    (hSol : ArtinGalois.BEnd.Sol K0 Δ.d1.L) (Eψ : IntermediateField ℚ_[B.p] (Ql B.p))
    (hψ : ∀ g ∈ Gal Δ.d7.frakKCompositumM, (Δ.d8.ψ g).val 0 0 ∈ Eψ) (E' : IntermediateField ℚ_[B.p] (Ql B.p))
    (hE' : ∀ y : Ql B.p, y ^ (2 * B.p.factorial * (Gal Δ.d9.K).index) ∈ Eψ →
      ‖y ^ (2 * B.p.factorial * (Gal Δ.d9.K).index) - 1‖ < 1 → y ∈ E') (hc : E' ≤ c.Ep) :
    ArtinGalois.IntegralGermMap.H1G Gr K0 ∧ ArtinGalois.IntegralGermMap.H2G Gr K0 := by
  obtain ⟨hDK, hK1K, hkF⟩ := fields Gr hGrF K0 hSol
  set K1 := K0 ⊔ Δ.d2.k ⊔ Δ.d9.F with hK1
  set D := Gr.D
  set A := Gr.A
  set I := (Gal Δ.d9.K).index
  set m := 2 * B.p.factorial * I with hm
  obtain ⟨σ, hσK, hcc, hω⟩ := A.onto 1 1 (Or.inl rfl)
  have hRot : A.Rot K1 := ⟨hkF, σ, IntermediateField.fixingSubgroup_antitone hK1K hσK, hcc, hω⟩
  have hMid : A.Mid K1 := ⟨hRot, hK1K.trans le_sup_left⟩
  have hAri : A.Ari 1 := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A hF.f10_0 IsOfFinOrder.one
  obtain ⟨-, -, -, hdesc⟩ := hD B D A 1 hAri K1 hMid
  have hI0 : 0 < I := by
    have := ArtinGaloisProofs.LargeCoefficientField.fd_K Δ.d9
    have e1 : (Gal Δ.d9.K).index = Module.finrank ℚ Δ.d9.K :=
      (IntermediateField.finrank_eq_fixingSubgroup_index (E' := DworkFamily.St.Qb) Δ.d9.K).symm
    show 0 < (Gal Δ.d9.K).index
    rw [e1]; exact Module.finrank_pos
  have hm0 : 0 < m := Nat.mul_pos (Nat.mul_pos two_pos (Nat.factorial_pos _)) hI0
  refine ⟨?_, ?_⟩
  · intro φ1 hφ1 w a i hpw hsat
    obtain ⟨P, f, hP, hf⟩ := ArtinGaloisProofs.CharFieldExtFamilyAxis.exists_frob (K2 := K1) w
    obtain ⟨hdet, polarization_condition⟩ := hdesc φ1 w P f a hφ1 hpw hP hf hsat
    have hfkF : f ∈ Gal D.kF := IntermediateField.fixingSubgroup_antitone hkF hf.1
    have hg0 : f⁻¹ ∈ Gal D.kF := inv_mem hfkF
    have hdet0 : a.prod ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hdet
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero hdet.symm
    set e := if A.ω f = 1 then 1 else 2 with he
    rw [ArtinGaloisProofs.DescentsExistUnique.pol_pow A hAri hg0 e] at polarization_condition
    set M := (IndRep A.t (D.kF ⊔ A.M) (A.psiEta 1) f⁻¹).val with hM
    have hrot : A.Rot D.kF := ⟨le_rfl, σ, ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hσK, hcc, hω⟩
    have hrel := ArtinGaloisProofs.LocalInductionOfCharacter.relIndex_p A hrot
    have hcos := ArtinGaloisProofs.DescentsExistUnique.cosets_kF_sup A
    have hrep := ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hAri.1
    have hkM : Δ.d7.frakKCompositumM ≤ D.kF ⊔ A.M := by
      show Δ.d7.kk ⊔ Δ.d6.M ≤ D.kF ⊔ A.M
      rw [Gr.initialFamilyOf.2.2.2.1]
      exact sup_le ((Gr.datumOf.2.2.1 ▸ D.hkk).trans le_sup_left) (le_sup_right.trans le_sup_right)
    have key : ∀ z ∈ a, B.iC.symm z ∈ c.Ep ∧ ‖B.iC.symm z‖ ≤ 1 := by
      intro z hz
      have hz0 : z ≠ 0 := fun h => hdet0 (Multiset.prod_eq_zero (h ▸ hz))
      set y := B.iC.symm z with hy
      have hy0 : y ≠ 0 := by rw [hy]; exact (_root_.map_ne_zero _).2 hz0
      have hroot : eval (y ^ e)⁻¹ ((M ^ e).charpolyRev) = 0 := by
        rw [← polarization_condition, ArtinGalois.Fam.hp, eval_multiset_prod]
        apply Multiset.prod_eq_zero
        rw [Multiset.map_map, Multiset.map_map]
        refine Multiset.mem_map.2 ⟨z, hz, ?_⟩
        simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_X, map_pow, eval_pow, eval_C]
        rw [← hy, mul_inv_cancel₀ (pow_ne_zero e hy0), sub_self]
      obtain ⟨v, hv, hNv⟩ := eig_of_charpolyRev (M ^ e) (pow_ne_zero e hy0) hroot
      have hpw' := eig_pow (M ^ e) hNv B.p.factorial
      have hh : f⁻¹ ^ e ∈ Gal D.kF := pow_mem hg0 e
      have hd : ∀ x, (A.t x)⁻¹ * (f⁻¹ ^ e) ^ B.p.factorial * A.t x ∈ Gal (D.kF ⊔ A.M) := fun x =>
        conj_pow_mem hrel (Fact.out : B.p.Prime).ne_zero hh (hcos.1 x)
      rw [← pow_mul, hM, ← ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hAri hg0, pow_mul,
        ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep_diag hrep hcos (pow_mem hh _) hd] at hpw'
      obtain ⟨x, hx⟩ := eig_diag _ hv hpw'
      rw [psiEta_one] at hx
      have hu1 : ‖(A.ψ ((A.t x)⁻¹ * (f⁻¹ ^ e) ^ B.p.factorial * A.t x)).val 0 0 - 1‖ < 1 := A.prop _ (hd x)
      have huE : (A.ψ ((A.t x)⁻¹ * (f⁻¹ ^ e) ^ B.p.factorial * A.t x)).val 0 0 ∈ Eψ := by
        rw [Gr.initialFamilyOf.1]; exact hψ _ (IntermediateField.fixingSubgroup_antitone hkM (hd x))
      set u := (A.ψ ((A.t x)⁻¹ * (f⁻¹ ^ e) ^ B.p.factorial * A.t x)).val 0 0
      have hym : ∃ s, y ^ m = u ^ s := by
        rcases (show e = 1 ∨ e = 2 by rw [he]; split_ifs <;> simp) with h1 | h2
        · refine ⟨2 * I, ?_⟩; rw [hx, h1, hm]; ring
        · refine ⟨I, ?_⟩; rw [hx, h2, hm]; ring
      obtain ⟨s, hs⟩ := hym
      have hyE := hE' y (by rw [hs]; exact pow_mem huE s) (by rw [hs]; exact norm_pow_sub_one_lt_one₇ hu1 s)
      have hyn : ‖y‖ = 1 := by
        have h1 : ‖y‖ ^ m = 1 := by rw [← norm_pow, hs, norm_pow, norm_one_of_sub_lt hu1, one_pow]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 h1
      exact ⟨hc hyE, hyn.le⟩
    have hpa : ArtinGalois.Fam.hp B a = ((a.map B.iC.symm).map fun y => 1 - C y * X).prod := by
      rw [ArtinGalois.Fam.hp, Multiset.map_map]; rfl
    rw [hpa]
    refine coeff_prod_mem (ArtinGalois.Fam.Oof B c.Ep) _ (fun y hy => ?_) i
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact ArtinGaloisProofs.LargeCoefficientField.mem_Oof (key z hz).1 (key z hz).2
  · intro z hz
    have hle : Gal D.K ≤ Gal K1 := IntermediateField.fixingSubgroup_antitone hK1K
    obtain ⟨q, hq⟩ := Subgroup.relIndex_dvd_index_of_le hle
    have hI : z ^ I = 1 := by
      have : (Gal D.K).index = I := by rw [hDK]
      rw [← this, hq, pow_mul, hz, one_pow]
    have hzm : z ^ m = 1 := by rw [hm, mul_comm, pow_mul, hI, one_pow]
    have hzE : z ∈ E' := hE' z (by rw [hzm]; exact one_mem _) (by rw [hzm, sub_self, norm_zero]; exact one_pos)
    have hzn : ‖z‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 (by rw [← norm_pow, hzm, norm_one])
    exact ArtinGaloisProofs.LargeCoefficientField.mem_Oof (hc hzE) hzn.le

end ArtinGaloisProofs.LocalCharacterNearOne
