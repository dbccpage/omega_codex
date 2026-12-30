import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.InducedCharacteristicPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.Character
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
set_option autoImplicit false
open Polynomial Filter NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SeedInducedCharpoly
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob IsRep Ql Rep)
open ArtinGalois.Fam
open ArtinGaloisProofs.DescendedBaseChange (gal_sup gal_anti ir inducedRep_mul ir_eq_one_of_mem_inertia inducedRep_pow)

variable {B : Base}

theorem arithmetic_one [CanP] (hF : ArtinGalois.ReciprocityTheoremAssembly.FIn) {D : Datum B} {A : F0 D} {c : Coef B} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hs : ArtinGalois.Fam.Seed A c φ) : A.Ari 1 := by
  obtain ⟨⟨j, hj, -⟩, -⟩ := hF.axisWeightMapUnique₂ B D A
  obtain ⟨⟨⟨χ, hχ, -⟩, -⟩, -⟩ := hF.familyAxis B D A c φ hs
  exact ⟨by simpa using continuous_const, j, χ, hj, by rw [hχ.1, MonoidHom.one_comp]⟩

theorem hp_eq (a : Multiset ℂ) : hp B a = ArtinGaloisProofs.DescendedBaseChange.lp (a.map B.iC.symm) := by
  unfold hp ArtinGaloisProofs.DescendedBaseChange.lp
  rw [Multiset.map_map]
  rfl

theorem ir_frobenius_inv_eq_pow {D : Datum B} (A : F0 D) (hη : A.Ari 1) {K' : Fld} [NumberField K'] (hK : D.K ≤ K')
    {P : Ideal Zb} [P.IsMaximal] (hp : (B.p : Zb) ∉ P) {g f : AbsGaloisRat} (hg : IsFrob D.K P g) (hf : IsFrob K' P f)
    {d : ℕ} (hq : GaloisComparison.qq K' P = GaloisComparison.qq D.K P ^ d) : ir A 1 f⁻¹ = ir A 1 g⁻¹ ^ d := by
  have hdeg : WeilDeligneTheory.IsDeg D.K P f (d : ℤ) :=
    ⟨gal_anti hK hf.1, d, 0, by simp, fun x => by rw [pow_zero, pow_one, ← hq]; exact hf.2 x⟩
  have hi := (WeilDeligneTheory.isDeg_iff (k := D.K) (P := P) hg).1 hdeg
  rw [zpow_natCast] at hi
  have hkF : D.kF ≤ D.K := sup_le D.hEK D.hFK
  have gk : g ∈ Gal D.kF := gal_anti hkF hg.1
  have hik : (g ^ d)⁻¹ * f ∈ Ine P ⊓ Gal D.kF := ⟨hi.1, gal_anti hkF hi.2⟩
  have hfe : f = g ^ d * ((g ^ d)⁻¹ * f) := (mul_inv_cancel_left _ _).symm
  rw [hfe, mul_inv_rev, inducedRep_mul A hη (inv_mem hik.2) (inv_mem (pow_mem gk d)),
    ir_eq_one_of_mem_inertia A hη hp (inv_mem hik), one_mul, ← inv_pow, inducedRep_pow A hη (inv_mem gk)]

theorem zero_free {n : ℕ} (M : GL (Fin n) (Ql B.p)) {a : Multiset ℂ} (hc : Multiset.card a = n)
    (h : hp B a = M.val.charpolyRev) : (0 : Ql B.p) ∉ a.map B.iC.symm := fun hm => by
  have h1 := (ArtinGaloisProofs.TwistedFormsAreAnchors.sqDet_holds B n M a hc h).1
  refine Matrix.GeneralLinearGroup.det_ne_zero M ?_
  rw [← h1, map_multiset_prod, Multiset.prod_eq_zero_iff]
  exact hm

theorem sat_pow [CanP] (hF : ArtinGalois.ReciprocityTheoremAssembly.FIn) {D D' : Datum B} (A : F0 D) (A' : F0 D') (hK : D.K ≤ D'.K)
    (hψ : A'.ψ = A.ψ) (hcc : A'.cc = A.cc) (hη : A.Ari 1)
    {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hpi : A.IsPi 1 φ) (hpi' : A'.IsPi 1 φ')
    {w' : RamanujanSelberg.Pl D'.K} {w : RamanujanSelberg.Pl D.K} {d : ℕ} (hov : LiesOverWithResidueDegree w' w d) (hw' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal)
    {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) (hb : RamanujanSelberg.Sat w' φ' b) : b = a.map (· ^ d) := by
  obtain ⟨P, hP', hP, hq⟩ := ArtinGaloisProofs.DescendedBaseChange.exists_lies_of_liesOverWithResidueDegree hov
  have := hP.1
  have hw : (B.p : 𝓞 D.K) ∉ w.asIdeal := fun h => hw' ((ArtinGaloisProofs.FamilyBaseChangeExistence.natCast_mem hov.1 B.p).1 h)
  have hpP : (B.p : Zb) ∉ P := fun h => hw' (by
    rw [← hP'.2]
    show (B.p : 𝓞 D'.K) ∈ P.comap (algebraMap (𝓞 D'.K) Zb)
    rw [Ideal.mem_comap, map_natCast]
    exact h)
  obtain ⟨g, hg⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := D.K) P hP.1
  obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := D'.K) P hP.1
  have e1 : hp B a = A.Pol 1 g⁻¹ := ArtinGalois.Fam.TwistedFormsAreAnchors.satAll_holds B D A 1 φ hF.ins hpi w P g a hw hP hg
    ⟨φ, ArtinGaloisProofs.DescendedBaseChange.self_mem_span_of_spherical hpi.1 hpi.2.1.1, hpi.1.ne, ha⟩
  have e2 : hp B b = A'.Pol 1 f⁻¹ := ArtinGalois.Fam.TwistedFormsAreAnchors.satAll_holds B D' A' 1 φ' hF.ins hpi' w' P f b hw' hP' hf
    ⟨φ', ArtinGaloisProofs.DescendedBaseChange.self_mem_span_of_spherical hpi'.1 hpi'.2.1.1, hpi'.1.ne, hb⟩
  have e3 := pol_eq A A' hK hψ hcc (inv_mem hf.1)
  have e4 := ir_frobenius_inv_eq_pow A hη hK hpP hg hf hq
  set M := ir A 1 g⁻¹ with hM
  have hA : hp B a = M.val.charpolyRev := e1
  have hB : hp B b = (M ^ d).val.charpolyRev := by
    rw [e2, e3, show A.Pol 1 f⁻¹ = (ir A 1 f⁻¹).val.charpolyRev from rfl, e4]
  have h0 := zero_free M ha.1 hA
  have hpow := ArtinGaloisProofs.DescendedBaseChange.pow_step M h0 1 d (by simp only [pow_one, Multiset.map_id']; rw [← hp_eq]; exact hA)
  rw [one_mul] at hpow
  have hmap : (a.map (· ^ d)).map B.iC.symm = (a.map B.iC.symm).map (· ^ d) := by
    simp only [Multiset.map_map, Function.comp_def, map_pow]
  have hAd : hp B (a.map (· ^ d)) = (M ^ d).val.charpolyRev := by rw [hp_eq, hmap, hpow]
  have hb0 := zero_free (M ^ d) hb.1 hB
  have ha0 := zero_free (M ^ d) (by rw [Multiset.card_map]; exact ha.1) hAd
  rw [hp_eq] at hB hAd
  exact Multiset.map_injective B.iC.symm.injective (ArtinGaloisProofs.DescendedBaseChange.lp_inj hb0 ha0 (hB.trans hAd.symm))

theorem bc [CanP] (hF : ArtinGalois.ReciprocityTheoremAssembly.FIn) (Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B) {D D' : Datum B} {A : F0 D} {A' : F0 D'} (L : DatumLiesOver D D')
    {c : Coef B} {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} (hg : ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A) (hg' : ArtinGalois.ReciprocityTheoremAssembly.BelongsToGroundField Δ A')
    (hs : ArtinGalois.Fam.Seed A c φ) (hs' : ArtinGalois.Fam.Seed A' c φ') : IsCuspidalBaseChange₃ φ φ' := by
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.DescendedBaseChange.reach_le L.reach
  have hψ : A'.ψ = A.ψ := hg'.2.1.1.trans hg.2.1.1.symm
  have hcc : A'.cc = A.cc := hg'.2.1.2.2.1.trans hg.2.1.2.2.1.symm
  have hη := arithmetic_one hF hs
  have hpi := hs.2.2.2
  have hpi' := hs'.2.2.2
  refine ⟨hpi.1, hpi'.1, hpi.2.1.1, hpi'.2.1.1, ?_⟩
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_off (K := D'.K) B.p B.fp.out.ne_zero, hpi'.2.1.1] with w' hw' hb0 w d a hov ha
  obtain ⟨b, hb⟩ := hb0
  exact (sat_pow hF A A' hK hψ hcc hη hpi hpi' hov hw' ha hb) ▸ hb

end ArtinGaloisProofs.SeedInducedCharpoly
