import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.RankOneTransfer
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.GaloisInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FrobeniusTraces
set_option autoImplicit false
open NumberField Filter
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugatePlaceSatake
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep Ine IsFrob)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescentDualInvariance (PreservesSubfield)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem c0_c0 (x : Qb) : A.c0 (A.c0 x) = x := by
  rw [← AlgEquiv.mul_apply, ArtinGaloisProofs.DescentDualInvariance.cc_mul_self A.hc0]
  rfl

theorem c0_stab {x : Qb} (hx : x ∈ D.kF ⊔ A.M) : A.c0 x ∈ D.kF ⊔ A.M := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (D.kF ⊔ A.M), IntermediateField.mem_fixedField_iff]
  intro g hg
  have h2 := ArtinGaloisProofs.DescentDualInvariance.c0_conj_G A hg
  have hgx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h2 x hx
  have e : A.c0 (g (A.c0 x)) = x := hgx
  calc g (A.c0 x) = A.c0 (A.c0 (g (A.c0 x))) := (c0_c0 A _).symm
    _ = A.c0 x := by rw [e]

theorem nz_L : PreservesSubfield (D.kF ⊔ A.M) A.c0 :=
  ⟨fun x hx => c0_stab A hx, fun x hx => by rw [ArtinGaloisProofs.DescentDualInvariance.c0_inv]; exact c0_stab A hx⟩

theorem c0_smul_smul (P : Ideal Zb) : A.c0 • A.c0 • P = P := by
  rw [smul_smul, ArtinGaloisProofs.DescentDualInvariance.cc_mul_self A.hc0, one_smul]

variable {η : A.Wax →* (Ql B.p)ˣ} [CanP] [NumberField ↥(D.kF ⊔ A.M)]

omit [CanP] in
theorem sat_conj (hη : A.Ari η) (hI : AutomorphicInputs) {χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ} {hχ : RamanujanSelberg.IsCuspForm χ}
    (hb : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η)) :
    ∀ᶠ u : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M) in cofinite, ∀ (P : Ideal Zb) u' a b, Lies P u → Lies (A.c0 • P) u' →
      RamanujanSelberg.Sat u χ a → RamanujanSelberg.Sat u' χ b → b = a.map (·⁻¹) := by
  have cχ : IsAlmostSphericalCuspForm χ := ⟨hχ, hb.1⟩
  have hN := nz_L A
  have hIne : ∀ P : Ideal Zb, P.IsMaximal → (B.p : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (D.kF ⊔ A.M), A.psiEta η g = 1 :=
    fun P hP hp g hg => Units.ext (m_ext (by
      rw [ArtinGaloisProofs.DescentRationality.psiEta_inertia A η hP hp hg]; rfl))
  have hpl := ArtinGalois.Fam.InducedDetHeckeCharacter.pLoc_holds hI B.p B.iC (D.kF ⊔ A.M) (A.psiEta η) χ cχ hb.2.1 hIne
    (fun ar ε r hL w V i hp hV hi => isWeilDeligneAwayFromP_of_belongs hb hL hp hV hi)
  have off : ∀ᶠ w : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M) in cofinite, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ w.asIdeal :=
    ArtinGaloisProofs.DescentsExistUnique.ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)
  filter_upwards [off, hN.ev_mv off] with u hu hu' P u' a b hP hP' ha hb'
  have hpu' : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ u'.asIdeal := hu' P hP u' (by rwa [ArtinGaloisProofs.DescentDualInvariance.c0_inv])
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
  have h1 := (hpl u hu).2 P f a hP hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cχ ha)
  have h2 := (hpl u' hpu').2 (A.c0 • P) (A.c0 * f * A.c0⁻¹) b hP' (hN.frob hf) (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cχ hb')
  have e3 : (A.c0 * f * A.c0⁻¹)⁻¹ = A.c0 * f⁻¹ * A.c0 := by
    simp only [mul_inv_rev, ArtinGaloisProofs.DescentDualInvariance.c0_inv, mul_assoc]
  have fL : f⁻¹ ∈ Gal (D.kF ⊔ A.M) := inv_mem hf.1
  have h3 : (A.psiEta η (A.c0 * f * A.c0⁻¹)⁻¹).val 0 0 = ((A.psiEta η f⁻¹).val 0 0)⁻¹ := by
    rw [e3]
    exact ArtinGaloisProofs.DescentDualInvariance.ch_conj_c0_eq_inv A hη fL
  rw [h3, ← h1] at h2
  have h4 : b.prod = (a.prod)⁻¹ := by
    apply B.iC.symm.injective
    rw [h2, map_inv₀]
  obtain ⟨α, rfl⟩ := Multiset.card_eq_one.1 ha.1
  obtain ⟨β, rfl⟩ := Multiset.card_eq_one.1 hb'.1
  simp only [Multiset.prod_singleton] at h4
  simp [h4]

theorem eventually_satake_conjugate_dual (hη : A.Ari η) (hI : AutomorphicInputs) {χ χc χd : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ} {hχ : RamanujanSelberg.IsCuspForm χ}
    (hb : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η)) (cc : IsAlmostSphericalCuspForm χc) (hcc : IsGaloisConjugateForm A.c0 χ χc) (hdu : IsContragredientForm χ χd) :
    ∀ᶠ u : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M) in cofinite, ∀ a, RamanujanSelberg.Sat u χc a → RamanujanSelberg.Sat u χd a := by
  have cχ : IsAlmostSphericalCuspForm χ := ⟨hχ, hb.1⟩
  have hN := nz_L A
  filter_upwards [cχ.2, hdu, sat_conj A hη hI hb, hN.ev_mv cχ.2, hN.ev_mv hcc] with u hs hd hS hs' hcj' a ha
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies u
  have hP0 : Lies (A.c0 • P) (hN.mv u) := hN.mv_lies hP
  have hP0' : Lies (A.c0⁻¹ • P) (hN.mv u) := by rwa [ArtinGaloisProofs.DescentDualInvariance.c0_inv]
  obtain ⟨b, hb'⟩ := hs' P hP _ hP0'
  have hcjb : RamanujanSelberg.Sat u χc b := hcj' P hP _ hP0' (A.c0 • P) u b hP0 (by rw [c0_smul_smul]; exact hP) hb'
  have hab : a = b := ArtinGaloisProofs.DescentDualInvariance.satAt_unique hI one_pos cc (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cc ha)
    (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cc hcjb)
  obtain ⟨a', ha'⟩ := hs
  rw [hab, hS P _ a' b hP hP0 ha' hb']
  exact hd a' ha'

end ArtinGaloisProofs.ConjugatePlaceSatake
