import Gln.ArtinConjecture.GaloisFields.Families.AxisInduction.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.PlacesOverP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SplitDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.AdditiveCharacter

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.PlacesOverCompositum
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGaloisProofs.F10_two (under_mono smul_same)
open ArtinGaloisProofs.DescendedBaseChange (gal_sup gal_anti cc_one cc_pow F_le_kF)
open ArtinGaloisProofs.UniqueSmallPlace (max_smul p_smul natCast_under)

variable {B : Base} {D : Datum B} (A : F0 D) {K : Fld}

theorem mem_H {g : AbsGaloisRat} : g ∈ Gal (D.kF ⊔ A.M) ↔ g ∈ Gal D.kF ∧ A.cc g = 0 := by
  rw [gal_sup, A.hM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, gal_anti F_le_kF h.1, h.2⟩⟩

theorem mem_L (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {g : AbsGaloisRat} :
    g ∈ Gal (K ⊔ A.Mt) ↔ g ∈ Gal K ∧ A.cc g = 0 := by
  rw [gal_sup, A.hMt]
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun h => ⟨h.1, gal_anti hF h.1, h.2, hw g h.1⟩⟩

theorem cc_div (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {g s : AbsGaloisRat} (hg : g ∈ Gal D.F) (hs : s ∈ Gal K) :
    A.cc (g * s⁻¹) = A.cc g - (A.ω g : ZMod B.p) * A.cc s := by
  have h := A.cocyc _ hg _ (gal_anti hF (inv_mem hs))
  have h2 := A.cocyc _ (gal_anti hF (inv_mem hs)) _ (gal_anti hF hs)
  rw [inv_mul_cancel, cc_one A, hw _ (inv_mem hs), Int.cast_one, one_mul] at h2
  rw [h]
  linear_combination -(A.ω g : ZMod B.p) * h2

theorem ω_sq (g : AbsGaloisRat) : (A.ω g : ZMod B.p) * (A.ω g : ZMod B.p) = 1 := by
  rcases A.ωpm g with h | h <;> rw [h] <;> simp

theorem reps (hK : A.Mid K) (hw : ∀ g ∈ Gal K, A.ω g = 1) :
    ∃ s : ZMod B.p → AbsGaloisRat, ∀ a, s a ∈ Gal K ∧ A.cc (s a) = a := by
  obtain ⟨hkF, σ, hσ, hc, -⟩ := hK.1
  refine ⟨fun a => σ ^ a.val, fun a => ⟨pow_mem hσ _, ?_⟩⟩
  rw [(cc_pow A (gal_anti (F_le_kF.trans hkF) hσ) (hw σ hσ) _).1, hc, mul_one, ZMod.natCast_zmod_val]

theorem sep (hkF : D.kF ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {a b : AbsGaloisRat} (ha : a ∈ Gal K) (hb : b ∈ Gal K)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) (h : LieOverSamePlace (D.kF ⊔ A.M) (a • P) (b • P)) :
    A.cc a = A.cc b := by
  have hF : D.F ≤ K := F_le_kF.trans hkF
  haveI := (max_smul a hP).isPrime
  haveI := (max_smul b hP).isPrime
  obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes (D.kF ⊔ A.M) (a • P) (b • P) h
  have hx : g * a * b⁻¹ ∈ DworkFamily.St.DecompositionGroupAt (b • P) ⊓ Gal D.F := by
    refine ⟨?_, (show g * a * b⁻¹ ∈ Gal D.F from
      mul_mem (mul_mem (gal_anti F_le_kF ((mem_H A).1 hg).1) (gal_anti hF ha)) (inv_mem (gal_anti hF hb)))⟩
    show (g * a * b⁻¹) • b • P = b • P
    rw [← mul_smul, inv_mul_cancel_right, mul_smul, ← e]
  have hm := ArtinGaloisProofs.LocalArtinImage.spl_H A (b • P) ⟨max_smul b hP, p_smul b hp⟩ hx
  have hab : a * b⁻¹ ∈ Gal (D.kF ⊔ A.M) := by
    have := mul_mem (inv_mem hg) hm
    rwa [mul_assoc g, inv_mul_cancel_left] at this
  have h0 := ((mem_H A).1 hab).2
  rw [cc_div A hF hw (gal_anti hF ha) hb, hw a ha, Int.cast_one, one_mul] at h0
  exact sub_eq_zero.1 h0

theorem coverL (hF : D.F ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {s : ZMod B.p → AbsGaloisRat}
    (hs : ∀ a, s a ∈ Gal K ∧ A.cc (s a) = a) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (h : LieOverSamePlace K P Q) : ∃ a, LieOverSamePlace (K ⊔ A.Mt) Q (s a • P) := by
  haveI := hP.isPrime
  haveI := hQ.isPrime
  obtain ⟨g, hg, rfl⟩ := CharactersWithLocalConditions.trans_primes K P Q h
  refine ⟨A.cc g, ?_⟩
  have hm : g * (s (A.cc g))⁻¹ ∈ Gal (K ⊔ A.Mt) := (mem_L A hF hw).2 ⟨mul_mem hg (inv_mem (hs _).1), by
    rw [cc_div A hF hw (gal_anti hF hg) (hs _).1, hw g hg, Int.cast_one, one_mul, (hs _).2, sub_self]⟩
  have := smul_same hm (s (A.cc g) • P)
  rwa [← mul_smul, inv_mul_cancel_right] at this

theorem coverM (hkF : D.kF ≤ K) (hw : ∀ g ∈ Gal K, A.ω g = 1) {s : ZMod B.p → AbsGaloisRat}
    (hs : ∀ a, s a ∈ Gal K ∧ A.cc (s a) = a) {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (h : LieOverSamePlace D.kF P Q) : ∃ a, LieOverSamePlace (D.kF ⊔ A.M) Q (s a • P) := by
  haveI := hP.isPrime
  haveI := hQ.isPrime
  obtain ⟨g, hg, rfl⟩ := CharactersWithLocalConditions.trans_primes D.kF P Q h
  refine ⟨(A.ω g : ZMod B.p) * A.cc g, ?_⟩
  have hm : g * (s ((A.ω g : ZMod B.p) * A.cc g))⁻¹ ∈ Gal (D.kF ⊔ A.M) :=
    (mem_H A).2 ⟨mul_mem hg (inv_mem (gal_anti hkF (hs _).1)), by
      rw [cc_div A (F_le_kF.trans hkF) hw (gal_anti F_le_kF hg) (hs _).1, (hs _).2, ← mul_assoc, ω_sq, one_mul,
        sub_self]⟩
  have := smul_same hm (s ((A.ω g : ZMod B.p) * A.cc g) • P)
  rwa [← mul_smul, inv_mul_cancel_right] at this

theorem under_place_under {E1 E2 : Fld} [NumberField E1] [NumberField E2] (hle : E1 ≤ E2) (P : Ideal Zb) [P.IsMaximal] :
    letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    (ArtinGaloisProofs.DescentsExistUnique.plU E2 P).under (𝓞 E1) = ArtinGaloisProofs.DescentsExistUnique.plU E1 P := by
  letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  refine HeightOneSpectrum.ext ?_
  ext x
  show algebraMap (𝓞 E2) Zb (algebraMap (𝓞 E1) (𝓞 E2) x) ∈ P ↔ algebraMap (𝓞 E1) Zb x ∈ P
  rw [ArtinGaloisProofs.InductionAtP.algebraMap_integers_tower hle]

end ArtinGaloisProofs.PlacesOverCompositum

open ArtinGaloisProofs.PlacesOverCompositum ArtinGalois.Data ArtinGalois.Fam in
open ArtinGaloisProofs.DescendedBaseChange (gal_anti F_le_kF) in
open ArtinGaloisProofs.F10_two (under_mono smul_same) in
open ArtinGaloisProofs.DescentsExistUnique (plU exists_lies lies_unique) in
open ArtinGaloisProofs.UniqueSmallPlace (max_smul p_smul natCast_under) in
theorem ArtinGalois.Fam.InductionAtP.placesOfCompositumAboveP_holds : ArtinGalois.Fam.InductionAtP.PlacesOfCompositumAboveP := by
  unfold ArtinGalois.Fam.InductionAtP.PlacesOfCompositumAboveP
  intro B D A _ K _ _ hML hK hw w hwp
  have hkF : D.kF ≤ K := hK.1.1
  have hF : D.F ≤ K := F_le_kF.trans hkF
  letI : Algebra K ↥(K ⊔ A.Mt) := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ A.Mt)).toRingHom.toAlgebra
  letI : Algebra ↥(D.kF ⊔ A.M) ↥(K ⊔ A.Mt) := (IntermediateField.inclusion hML).toRingHom.toAlgebra
  haveI : NumberField ↥D.kF := by
    have : FiniteDimensional ℚ ↥D.kF := by unfold Datum.kF; infer_instance
    exact ⟨⟩
  obtain ⟨s, hs⟩ := reps A hK hw
  obtain ⟨P, hP, hPw⟩ := exists_lies w
  have hp : (B.p : DworkFamily.St.Zb) ∈ P := by
    rw [← natCast_under (k := K), hPw]; exact hwp
  haveI hm : ∀ a, (s a • P).IsMaximal := fun a => max_smul _ hP
  have hsK : ∀ a, LieOverSamePlace K (s a • P) P := fun a => smul_same (hs a).1 P
  have hzw : ∀ a, (plU (K ⊔ A.Mt) (s a • P)).under (𝓞 K) = w := fun a => by
    rw [under_place_under le_sup_left]
    exact lies_unique (⟨hm a, rfl⟩ : Lies (s a • P) _) ⟨hm a, (hsK a).trans hPw⟩
  have hinj : Function.Injective fun a => plU (D.kF ⊔ A.M) (s a • P) := fun a b h => by
    have e : plU (D.kF ⊔ A.M) (s a • P) = plU (D.kF ⊔ A.M) (s b • P) := h
    have := sep A hkF hw (hs a).1 (hs b).1 hP hp (congrArg HeightOneSpectrum.asIdeal e)
    rwa [(hs a).2, (hs b).2] at this
  let f : ZMod B.p → {z : RamanujanSelberg.Pl ↥(K ⊔ A.Mt) // z.under (𝓞 K) = w} := fun a => ⟨plU _ (s a • P), hzw a⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => hinj ?_, fun z => ?_⟩
    · have h1 := congrArg (fun z => z.1.under (𝓞 ↥(D.kF ⊔ A.M))) h
      simpa only [f, under_place_under hML] using h1
    · obtain ⟨Q, hQ, hQz⟩ := exists_lies z.1
      haveI := hQ
      have hzQ : z.1 = plU (K ⊔ A.Mt) Q := lies_unique (K := K ⊔ A.Mt) (⟨hQ, hQz⟩ : Lies Q z.1) ⟨hQ, rfl⟩
      have h1 : plU K Q = w := by rw [← under_place_under (le_sup_left : K ≤ K ⊔ A.Mt) Q, ← hzQ]; exact z.2
      obtain ⟨a, ha⟩ := coverL A hF hw hs hP hQ (hPw.trans (congrArg (·.asIdeal) h1).symm)
      exact ⟨a, Subtype.ext (lies_unique (K := K ⊔ A.Mt) (show Lies Q (plU (K ⊔ A.Mt) (s a • P)) from ⟨hQ, ha⟩) ⟨hQ, hQz⟩)⟩
  let e : Fin D.N ≃ ZMod B.p := (ZMod.finEquiv B.p).toEquiv
  refine ⟨e.trans (Equiv.ofBijective f hf), fun j => plU _ (s (e j) • P), hinj.comp e.injective, ?_, fun j => ?_⟩
  · rintro t ⟨u, ⟨Q1, hQ1, hQ1w, hQ1u⟩, ⟨Q2, hQ2, hQ2t, hQ2u⟩⟩
    have h : LieOverSamePlace D.kF P Q2 :=
      (under_mono hkF (hPw.trans hQ1w.symm)).trans (hQ1u.trans hQ2u.symm)
    obtain ⟨a, ha⟩ := coverM A hkF hw hs hP hQ2 h
    refine ⟨e.symm a, ?_⟩
    simp only [Equiv.apply_symm_apply]
    exact lies_unique (show Lies Q2 (plU (D.kF ⊔ A.M) (s a • P)) from ⟨hQ2, ha⟩) ⟨hQ2, hQ2t⟩
  · refine ⟨under_place_under hML _, (natCast_under B.p _).2 (p_smul _ hp), fun u hu => ?_⟩
    obtain ⟨Q1, hQ1, hQ1w, hQ1u⟩ := hu
    exact ⟨s (e j) • P, hm _, rfl, (under_mono hkF ((hsK _).trans (hPw.trans hQ1w.symm))).trans hQ1u⟩
