import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.HeckeGenerators
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.AutomorphismOnPlaces
set_option autoImplicit false
open NumberField Filter Polynomial
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeAlgebraTwist
open ArtinGalois.Fam ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb Ine qN)

lemma frobenius_mul_inv_mem_inertia₄ {k : Fld} {P : Ideal Zb} {g1 g2 : AbsGaloisRat} (h1 : IsFrob k P g1) (h2 : IsFrob k P g2) :
    g1 * g2⁻¹ ∈ Ine P := by
  show ∀ x, _ ∈ P
  intro x
  have a := h1.2 (g2⁻¹ • x)
  have b := h2.2 (g2⁻¹ • x)
  rw [smul_inv_smul] at b
  have c := P.sub_mem a b
  rw [mul_smul]
  convert c using 1; ring

lemma character_frobenius_eq_of_unramified {K1 : Fld} [NumberField K1] (η : Gal K1 →* ℂˣ)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal K1, g.1 ∈ Ine P → η g = 1)
    {w : RamanujanSelberg.Pl K1} {P P' : Ideal Zb} {f f' : Gal K1} (hP : Lies P w) (hP' : Lies P' w)
    (hf : IsFrob K1 P f.1) (hf' : IsFrob K1 P' f'.1) : η f = η f' := by
  have := hP.1.isPrime
  have := hP'.1.isPrime
  obtain ⟨g, hg, hQ⟩ := ArtinGaloisProofs.ImageUnderFieldExtension.trans_primes K1 P P' (by rw [hP.2, hP'.2])
  have hN : ArtinGaloisProofs.DescentDualInvariance.PreservesSubfield K1 g := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have e : g x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx
      rw [e]; exact hx
    · have e : g⁻¹ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) x hx
      rw [e]; exact hx
  have h1 : IsFrob K1 P' (g * f.1 * g⁻¹) := hQ ▸ hN.frob hf
  have h2 := frobenius_mul_inv_mem_inertia₄ hf' h1
  let gg : Gal K1 := ⟨g, hg⟩
  have e : η (f' * (gg * f * gg⁻¹)⁻¹) = 1 := hI P' hP'.1 _ h2
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, mul_comm (η gg), mul_assoc, mul_inv_cancel, mul_one,
    mul_inv_eq_one] at e
  exact e.symm

lemma fr_spec {K : Fld} {w : RamanujanSelberg.Pl K} {P : Ideal Zb} {f : Gal K} (hP : Lies P w) (hf : IsFrob K P f.1) :
    ∃ P' : Ideal Zb, Lies P' w ∧ IsFrob K P' (fr w).1 :=
  Classical.epsilon_spec (p := fun f : Gal K => ∃ P : Ideal Zb, Lies P w ∧ IsFrob K P f.1) ⟨f, P, hP, hf⟩

lemma isTh_Th {B : Base} {D : Datum B} {c : Coef B} (η : Gal D.K →* ℂˣ)
    (hU : ∀ (w : RamanujanSelberg.Pl D.K) (P P' : Ideal Zb) (f f' : Gal D.K), Lies P w → Lies P' w → IsFrob D.K P f.1 →
      IsFrob D.K P' f'.1 → η f = η f')
    (hO : ∀ g, B.iC.symm (((η g)⁻¹ : ℂˣ) : ℂ) ∈ Oof B c.Ep ∧ B.iC.symm ((η g : ℂˣ) : ℂ) ∈ Oof B c.Ep) :
    IsTh η (HeckeAlgebraTwist₂ D c (zeta D c η)) := by
  refine ⟨heckeAlgebraTwist_comp_levelwiseAlgebraMap D c _, fun n => (twT D c n (zeta D c η n)).toRingHom, fun t n => rfl,
    fun n s => AlgHom.commutes _ _, ?_⟩
  intro n w i P f z hP hf hz
  show twT D c n (zeta D c η n) (T D c n w i) = _
  by_cases hi : i ≤ D.N
  · rw [twT_heckeOperator D c n _ w i hi]
    congr 2
    rw [Units.val_pow_eq_pow_val]
    congr 1
    obtain ⟨P', hP', hf'⟩ := fr_spec hP hf
    have hη : η (fr w.1) = η f := hU w.1 P' P _ _ hP' hP hf' hf
    apply Subtype.ext
    show ((zv D c η w.1 : c.O) : Ql B.p) = (z : Ql B.p)
    unfold zv
    rw [dif_pos (hO _), hz]
    show B.iC.symm (((η (fr w.1))⁻¹ : ℂˣ) : ℂ) = _
    rw [hη]
  · have h0 : T D c n w i = 0 := by
      have h1 : ¬ (0 < i ∧ i ≤ D.N) := fun h => hi h.2
      have h2 : i ≠ 0 := by omega
      simp only [T, dif_neg h1, if_neg h2]
    rw [h0, map_zero, mul_zero]
end ArtinGaloisProofs.HeckeAlgebraTwist
