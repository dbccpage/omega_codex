import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.InductionBaseChangeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescentsExistUnique (mid_le_F mem_gal_kF_of_mid omega_inv)

theorem lies_p {K : Fld} [NumberField K] {p : ℕ} {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (hP : Lies P w) :
    (p : 𝓞 K) ∈ w.asIdeal ↔ (p : Zb) ∈ P := by
  rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]

theorem mem_smul_nat {s : AbsGaloisRat} {P : Ideal Zb} {q : ℕ} : (q : Zb) ∈ s • P ↔ (q : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : s⁻¹ • (q : Zb) = (q : Zb) := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s⁻¹) q
  rw [e]

variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}
  {K K2 : Fld} [NumberField K] [NumberField K2]

theorem ur (hK : A.Mid K) (hK2 : A.Mid K2) (P : Ideal Zb) (hP : P.IsMaximal) : ArtinGaloisProofs.b1_b91.IsUnramifiedExtensionAt K K2 P := fun g hg =>
  IntermediateField.fixingSubgroup_antitone hK2.2 (A.unr P hP ⟨hg.1, mid_le_F A hK hg.2⟩)

theorem omega_sq (hK : A.Mid K) {g : AbsGaloisRat} (hg : g ∈ Gal K) : A.ω (g ^ 2) = 1 := by
  rw [pow_two, A.ωmul g (mid_le_F A hK hg) g (mid_le_F A hK hg)]
  rcases A.ωpm g with h | h <;> rw [h] <;> norm_num

theorem up (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {P : Ideal Zb} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K2}
    (h : Lies P w) (h' : Lies P w') {f : AbsGaloisRat} (hf : IsFrob K P f) :
    LiesOverWithResidueDegree w' w (if A.ω f = 1 then 1 else 2) ∧ IsFrob K2 P (f ^ (if A.ω f = 1 then 1 else 2)) ∧
      A.ω (f ^ (if A.ω f = 1 then 1 else 2)) = 1 := by
  have hpow : ∀ g ∈ Gal K, g ^ 2 ∈ Gal K2 := fun g hg => (mem _).2 ⟨pow_mem hg 2, omega_sq A hK hg⟩
  obtain ⟨q, hF⟩ := ArtinGaloisProofs.b1_b91.frob_up Nat.prime_two hc hpow h.1 (ur A hK hK2 P h.1) hf
  have de : ArtinGaloisProofs.b1_b91.dg K2 2 f = if A.ω f = 1 then 1 else 2 := by
    unfold ArtinGaloisProofs.b1_b91.dg
    by_cases e : A.ω f = 1
    · exact (if_pos ((mem f).2 ⟨hf.1, e⟩)).trans (if_pos e).symm
    · exact (if_neg fun x => e ((mem f).1 x).2).trans (if_neg e).symm
  rw [de] at q hF
  refine ⟨⟨⟨P, h.1, h'.2, h.2⟩, ?_⟩, hF, ((mem _).1 hF.1).2⟩
  rw [ArtinGaloisProofs.DescentsExistUnique.norm_lies h', ArtinGaloisProofs.DescentsExistUnique.norm_lies h]
  exact q

theorem ovDeg_eq (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {P : Ideal Zb} {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K2}
    (h : Lies P w) (h' : Lies P w') {f : AbsGaloisRat} (hf : IsFrob K P f) {d : ℕ} (hd : LiesOverWithResidueDegree w' w d) :
    d = if A.ω f = 1 then 1 else 2 := by
  refine ArtinGaloisProofs.DescentsExistUnique.ovDeg_lies hd h h' ?_
  have := (up A hK hK2 hc mem h h' hf).1.2
  rwa [ArtinGaloisProofs.DescentsExistUnique.norm_lies h', ArtinGaloisProofs.DescentsExistUnique.norm_lies h] at this

theorem det_pow' (hη : A.Ari η) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (k : ℕ) :
    (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) (g ^ k)⁻¹).val.det =
      (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g⁻¹).val.det ^ k := by
  rw [← inv_pow, ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hη (inv_mem hg), Matrix.det_pow]

theorem pol_conj (hη : A.Ari η) {s g : AbsGaloisRat} (hs : s ∈ Gal D.kF) (hg : g ∈ Gal D.kF) :
    A.Pol η (s * g * s⁻¹) = A.Pol η g := by
  have hi : ArtinGaloisProofs.DescendedBaseChange.ir A η s⁻¹ = (ArtinGaloisProofs.DescendedBaseChange.ir A η s)⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη (inv_mem hs) hs, inv_mul_cancel, ArtinGaloisProofs.DescendedBaseChange.inducedRep_one A hη])
  show (ArtinGaloisProofs.DescendedBaseChange.ir A η (s * g * s⁻¹)).val.charpolyRev = (ArtinGaloisProofs.DescendedBaseChange.ir A η g).val.charpolyRev
  rw [ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη (mul_mem hs hg) (inv_mem hs), ArtinGaloisProofs.DescendedBaseChange.inducedRep_mul A hη hs hg, hi,
    ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

end ArtinGaloisProofs.QuadraticDescentOffP
