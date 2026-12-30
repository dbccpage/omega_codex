import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.InertiaFromWeil
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.TotallyRealComposite
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.InertiaWeilLift
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Fam ArtinGalois.Data ArtinGaloisProofs.F10_two

variable {B : Base} {D : Datum B}

theorem nat_mem_of_same {k : Fld} {P Q : Ideal Zb} (e : LieOverSamePlace k P Q) (n : ℕ) (h : (n : Zb) ∈ Q) :
    (n : Zb) ∈ P := by
  have h1 : (n : 𝓞 k) ∈ Q.under (𝓞 k) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h
  have h2 : (n : 𝓞 k) ∈ P.under (𝓞 k) := by
    have e' : P.under (𝓞 k) = Q.under (𝓞 k) := e
    rw [e']; exact h1
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h2
  exact h2

theorem nat_mem_smul (g : AbsGaloisRat) (I : Ideal Zb) (n : ℕ) : (n : Zb) ∈ g • I ↔ (n : Zb) ∈ I := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) n
  rw [this]

theorem e_ind (A : F0 D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : Lies P D.vv) :
    Ind (B.jp.comp (algebraMap B.E Qb)) (WeilDeligneTheory.ptP B.E inferInstance P hP).v := by
  obtain ⟨P0, hP0, -, hj⟩ := TotallyRealModularity.GoodModelTransport.ind_ex B.jp
  have e : LieOverSamePlace B.E P P0 := A.vp P P0 hl (fun z => hj z)
  intro x
  show x ∈ P.under (𝓞 B.E) ↔ _
  have e' : P.under (𝓞 B.E) = P0.under (𝓞 B.E) := e
  rw [e', Ideal.under_def, Ideal.mem_comap]
  exact hj _

theorem case1 (A : F0 D) {ar : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt ar) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPv : LieOverSamePlace A.Gv P A.Pv) {h : AbsGaloisRat} (hh : h ∈ Ine P ⊓ Gal (D.kF ⊔ A.M)) :
    A.xi h ∈ ArtinGalois.Fam.InertiaFiniteIndex.S A ar := by
  have hkk : D.kk ≤ A.Gv := A.hGv.1
  have hl : Lies P D.vv := ⟨hP, (under_mono hkk hPv).trans A.hPv.2⟩
  have hp : (B.p : Zb) ∈ P := (over_p_of_lies_vv hl).2
  have fdk : FiniteDimensional ℚ D.kF := by unfold Datum.kF; infer_instance
  have hmem : (WeilDeligneTheory.ptP D.F inferInstance P hP).v ∈ D.P := by
    unfold Datum.P
    rw [if_pos A.usesPlaceSet]
    exact ⟨(WeilDeligneTheory.ptP D.kF fdk P hP).v, ⟨P, hP, rfl, rfl⟩,
      ⟨(WeilDeligneTheory.ptP B.E inferInstance P hP).v, ⟨P, hP, rfl, rfl⟩, e_ind A hP hl⟩, ⟨P, hP, rfl, hl.2⟩⟩
  obtain ⟨i, hi, hiP, hlift⟩ := loc_lift P hP (WeilDeligneTheory.ptP D.F inferInstance P hP).v rfl
  have hF : D.F ≤ D.kF ⊔ A.M := le_sup_of_le_left le_sup_right
  obtain ⟨hI, hG⟩ := Subgroup.mem_inf.1 hh
  obtain ⟨w, hw0, hw⟩ := hlift h (Subgroup.mem_inf.2 ⟨hI, gal_anti hF hG⟩)
  obtain ⟨σ, hσ⟩ := AutomorphyLifting.KrasnerCrystalline.exInd (l := B.p) hP hp
  obtain ⟨x, hx⟩ := exists_unit_eq_artin_of_deg_zero ha w hw0
  exact ⟨⟨_, hmem⟩, x, i, σ, P, w, h, hi, ⟨hσ, hiP⟩, hPv, hw, hx, rfl⟩

theorem cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

theorem c_mem_M (A : F0 D) : A.c0 ∈ Gal A.M := by
  have hMt : A.c0 ∈ Gal A.Mt := (IntermediateField.mem_fixingSubgroup_iff _ _).2 (A.real A.c0 A.hc0)
  obtain ⟨h1, h2, -⟩ := (A.hMt A.c0).1 hMt
  exact (A.hM A.c0).2 ⟨h1, h2⟩

theorem complexConj_conj_mem_gal_compositum (A : F0 D) {g : AbsGaloisRat} (hg : g ∈ Gal (D.kF ⊔ A.M)) : A.c0 * g * A.c0 ∈ Gal (D.kF ⊔ A.M) := by
  have hc := A.hc0
  have hcF : A.c0 ∈ Gal D.F := (IntermediateField.mem_fixingSubgroup_iff _ _).2 (cc_F (D := D) hc)
  have hcM := c_mem_M A
  rw [mem_sup] at hg ⊢
  obtain ⟨hk, hm⟩ := hg
  have hk' : g ∈ Gal (B.E ⊔ D.F) := hk
  rw [mem_sup] at hk'
  refine ⟨?_, mul_mem (mul_mem hcM hm) hcM⟩
  show _ ∈ Gal (B.E ⊔ D.F)
  rw [mem_sup]
  refine ⟨?_, mul_mem (mul_mem hcF hk'.2) hcF⟩
  rcases E_two (B := B) hc (A.c0 * g * A.c0) with h1 | h1
  · exact h1
  · exfalso
    have e : A.c0⁻¹ * (A.c0 * g * A.c0) = g * A.c0 := by group
    rw [e] at h1
    have h2 := mul_mem (inv_mem hk'.1) h1
    rw [inv_mul_cancel_left] at h2
    exact complexConj_notMem_gal (B := B) hc h2

theorem case2 (A : F0 D) {ar : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt ar) {P : Ideal Zb} (hP : P.IsMaximal)
    (hPc : LieOverSamePlace A.Gv P (A.c0 • A.Pv)) {h : AbsGaloisRat} (hh : h ∈ Ine P ⊓ Gal (D.kF ⊔ A.M)) :
    A.xi h ∈ Subgroup.closure (ArtinGalois.Fam.InertiaFiniteIndex.S A ar) := by
  have hc : RegularReciprocity.St.IsComplexConjugationElement A.c0 := A.hc0
  have hcc : A.c0⁻¹ = A.c0 := inv_eq_of_mul_eq_one_right (cc_sq hc)
  obtain ⟨hI, hG⟩ := Subgroup.mem_inf.1 hh
  have hG' : A.c0 * h * A.c0 ∈ Gal (D.kF ⊔ A.M) := complexConj_conj_mem_gal_compositum A hG
  have hI' : A.c0 * h * A.c0 ∈ Ine (A.c0 • P) := by
    have := conj_mem_inertia_smul₁₅ (g := A.c0) hI
    rwa [hcc] at this
  have hback : A.c0 * (A.c0 * h * A.c0) * A.c0⁻¹ = h := by
    rw [hcc, show A.c0 * (A.c0 * h * A.c0) * A.c0 = (A.c0 * A.c0) * h * (A.c0 * A.c0) by group, cc_sq hc,
      one_mul, mul_one]
  have hxi : A.xi h = (A.xi (A.c0 * h * A.c0))⁻¹ := by
    have e := A.isW.inv _ hG'
    rw [hback] at e
    show Multiplicative.ofAdd (A.a h) = (Multiplicative.ofAdd (A.a (A.c0 * h * A.c0)))⁻¹
    rw [e, ofAdd_neg]
  have hQ : (A.c0 • P).IsMaximal := by
    have := hP
    rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
  by_cases h1 : LieOverSamePlace A.Gv (A.c0 • P) A.Pv
  · rw [hxi]
    exact inv_mem (Subgroup.subset_closure (case1 A ha hQ h1 (Subgroup.mem_inf.2 ⟨hI', hG'⟩)))
  by_cases h2 : LieOverSamePlace A.Gv (A.c0 • P) (A.c0 • A.Pv)
  · exfalso
    have hEG : B.E ≤ A.Gv := A.hE.trans A.hGv.1
    have e3 : LieOverSamePlace B.E P (A.c0 • P) := (under_mono hEG hPc).trans (under_mono hEG h2).symm
    have hpP : (B.p : Zb) ∈ P :=
      nat_mem_of_same hPc B.p ((nat_mem_smul A.c0 A.Pv B.p).2 (over_p_of_lies_vv A.hPv).2)
    exact cc_moves hc hP hpP e3
  · have h0 : A.a (A.c0 * h * A.c0) = 0 :=
      A.isW.ram (A.c0 • P) hQ h1 h2 _ (Subgroup.mem_inf.2 ⟨hI', hG'⟩)
    have h3 : A.xi (A.c0 * h * A.c0) = 1 := by
      show Multiplicative.ofAdd (A.a (A.c0 * h * A.c0)) = 1
      rw [h0]; rfl
    rw [hxi, h3, inv_one]
    exact one_mem _

end ArtinGaloisProofs.InertiaWeilLift
