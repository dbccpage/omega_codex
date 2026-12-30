import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.GaloisActionOnPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main Polynomial Filter NumberField

theorem pi_zero_of_ev (hF : FamilyTheorems) (hI : ArtinGalois.Fam.AutomorphicInputs) {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (z : ArtinGalois.Fam.bT D c)
    (hz : ∀ᶠ n in ArtinSoluble.NatHyperfilter, z n = 0) : 𝓕.π z = 0 := by
  have hApi := ArtinGalois.Fam.n_ApiFake_holds hF.up hI ArtinGalois.Fam.coefficientRingProperties_holds (ArtinGalois.Fam.weightRingImplication_holds ArtinGalois.Fam.coefficientRingProperties_holds)
  obtain ⟨H, C, rfl, h0, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hzero, -⟩ := (hApi B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hzero z hz

theorem HW_coeff_congr {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} (w w' : ℕ → RamanujanSelberg.Pl D.K) (n : ℕ)
    (hn : w n = w' n) (i : ℕ) : (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n = (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i n := by
  classical
  let ev : ArtinGalois.Fam.bT D c →+* ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n := Pi.evalRingHom (fun n => ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) n
  show ev ((ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i) = ev ((ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i)
  unfold ArtinGalois.Fam.LimitHeckePolynomial₂
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hev : ∀ f : ArtinGalois.Fam.bT D c, ev f = f n := fun f => rfl
  rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases hij : j = i
  · rw [if_pos hij, if_pos hij, hev, hev]
    exact congrArg (fun x => if h : ¬D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) x then (ArtinGalois.Fam.LevelHeckePolynomial D c n ⟨x, h⟩).coeff j
      else if j = 0 then 1 else 0) hn
  · rw [if_neg hij, if_neg hij]

theorem HT_congr (hF : FamilyTheorems) (hI : ArtinGalois.Fam.AutomorphicInputs) {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {w w' : ℕ → RamanujanSelberg.Pl D.K}
    (h : ∀ᶠ n in ArtinSoluble.NatHyperfilter, w n = w' n) : 𝓕.FamilyHeckePolynomial w = 𝓕.FamilyHeckePolynomial w' := by
  ext i
  simp only [ArtinGalois.Fam.FamilyThroughAnchor.FamilyHeckePolynomial, coeff_map]
  rw [← sub_eq_zero, ← map_sub]
  show algebraMap 𝓕.A 𝓕.TT (𝓕.π _) = 0
  rw [pi_zero_of_ev hF hI 𝓕 _ (h.mono fun n hn => ?_), map_zero]
  show (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n - (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i n = 0
  rw [HW_coeff_congr w w' n hn i, sub_self]

theorem wd {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {S : ArtinSoluble.R.Setting B.p}
    (hS : G.Fits S) {g1 g2 : ArtinSoluble.𝔾 B.p} (h1 : g1 ∈ S.K) (h2 : g2 ∈ S.K) {v1 v2 : ℕ → ArtinSoluble.QPlace}
    (he : g1 • ArtinSoluble.Place.ofSeq B.p v1 = g2 • ArtinSoluble.Place.ofSeq B.p v2) :
    ∀ᶠ n in ArtinSoluble.NatHyperfilter, (v1 n).ideal.under (𝓞 G.D.K) = (v2 n).ideal.under (𝓞 G.D.K) := by
  rw [ArtinSoluble.Place.Aux.eq_iff] at he
  obtain ⟨s, hs, hd⟩ := he
  have hGK : IsOpen (DworkFamily.St.Gal G.D.K : Set DworkFamily.St.AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen _
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (⟨Subgroup.isClosed_of_isOpen _ hGK, hGK⟩ : IsClopen (DworkFamily.St.Gal G.D.K : Set DworkFamily.St.AbsGaloisRat)) (one_mem _)
  let L : ArtinSoluble.LimitField B.p :=
    OpenSubgroup.comap (ArtinSoluble.toAbsoluteGalois B.p).toMonoidHom (ArtinSoluble.toAbsoluteGalois B.p).continuous N.toOpenSubgroup
  obtain ⟨t, ht, htL⟩ := ArtinSoluble.exists_ofSeq_of_mem_limSub hd L
  have hy : ArtinSoluble.toAbsoluteGalois B.p ((g1⁻¹ * g2 * ArtinSoluble.ofSeq B.p s)⁻¹ * ArtinSoluble.ofSeq B.p t) ∈ N := htL
  have ha : ArtinSoluble.toAbsoluteGalois B.p (g1⁻¹ * g2) ∈ DworkFamily.St.Gal G.D.K := (hS.K _).1 (mul_mem (inv_mem h1) h2)
  have hy' : (ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s))⁻¹ * (ArtinSoluble.toAbsoluteGalois B.p (g1⁻¹ * g2))⁻¹ *
      ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p t) ∈ N := by
    simpa only [map_mul, map_inv, mul_inv_rev, mul_assoc] using hy
  have hts : ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p t) * (ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s))⁻¹ ∈ DworkFamily.St.Gal G.D.K := by
    have e : ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p t) * (ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s))⁻¹ =
        ArtinSoluble.toAbsoluteGalois B.p (g1⁻¹ * g2) * (ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s) * ((ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s))⁻¹ *
          (ArtinSoluble.toAbsoluteGalois B.p (g1⁻¹ * g2))⁻¹ * ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p t)) * (ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p s))⁻¹) := by
      group
    rw [e]
    exact mul_mem ha (hN (N.isNormal'.conj_mem _ hy' _))
  let E : OpenSubgroup DworkFamily.St.AbsGaloisRat := ⟨DworkFamily.St.Gal G.D.K, hGK⟩
  have hev : ∀ᶠ m in ArtinSoluble.NatHyperfilter, t m * (s m)⁻¹ ∈ DworkFamily.St.Gal G.D.K := by
    have : ArtinSoluble.toAbsoluteGalois B.p (ArtinSoluble.ofSeq B.p (t * s⁻¹)) ∈ E := by
      rw [map_mul, map_inv, map_mul, map_inv]
      exact hts
    exact (ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually E _).1 this
  filter_upwards [hs, hev] with m hm hk
  have hfix : (t m)⁻¹ • v1 m = v1 m := inv_smul_eq_iff.2 (ht m).symm
  have e2 : v2 m = (t m * (s m)⁻¹)⁻¹ • v1 m := by
    rw [mul_inv_rev, inv_inv, mul_smul, hfix, hm]
  rw [e2, ArtinSoluble.QPlace.smul_ideal, ArtinGaloisProofs.F8_pol.under_smul_fix (inv_mem hk)]

theorem hPart_of_automorphicInputs (hI : ArtinGalois.Fam.AutomorphicInputs) : HeckePolynomialOnPlaces := by
  intro B Δ c G hF S hS
  classical
  have key : ∀ (g1 g2 : ArtinSoluble.𝔾 B.p) (v1 v2 : ℕ → ArtinSoluble.QPlace) (w1 w2 : ℕ → RamanujanSelberg.Pl G.D.K), g1 ∈ S.K → g2 ∈ S.K →
      g1 • ArtinSoluble.Place.ofSeq B.p v1 = g2 • ArtinSoluble.Place.ofSeq B.p v2 → (∀ n, ArtinGalois.Fam.Lies (v1 n).ideal (w1 n)) →
      (∀ n, ArtinGalois.Fam.Lies (v2 n).ideal (w2 n)) → G.fam.FamilyHeckePolynomial w1 = G.fam.FamilyHeckePolynomial w2 :=
    fun g1 g2 v1 v2 w1 w2 h1 h2 he hw1 hw2 => HT_congr hF hI G.fam ((wd hS h1 h2 he).mono fun n hn =>
      IsDedekindDomain.HeightOneSpectrum.ext ((hw1 n).2.symm.trans (hn.trans (hw2 n).2)))
  let P : ArtinSoluble.Place B.p → Prop := fun x => ∃ (v : ℕ → ArtinSoluble.QPlace) (w : ℕ → RamanujanSelberg.Pl G.D.K),
    ArtinSoluble.Place.ofSeq B.p v ∉ S.pR ∧ (∃ g ∈ S.K, x = g • ArtinSoluble.Place.ofSeq B.p v) ∧ ∀ n, ArtinGalois.Fam.Lies (v n).ideal (w n)
  refine ⟨fun x => if h : P x then G.fam.FamilyHeckePolynomial (Classical.choose (Classical.choose_spec h)) else 0, ?_, ?_⟩
  · intro v w hv hw
    have hP : P (ArtinSoluble.Place.ofSeq B.p v) := ⟨v, w, hv, ⟨1, one_mem _, (one_smul _ _).symm⟩, hw⟩
    simp only [dif_pos hP]
    obtain ⟨-, ⟨g, hg, hx⟩, hw'⟩ := Classical.choose_spec (Classical.choose_spec hP)
    exact key _ _ _ _ _ _ hg (one_mem _) (hx.symm.trans (one_smul _ _).symm) hw' hw
  · intro x g hg
    by_cases hPx : P x
    · have hPg : P (g • x) := by
        obtain ⟨v, w, hv, ⟨g0, hg0, hx⟩, hw⟩ := hPx
        exact ⟨v, w, hv, ⟨g * g0, mul_mem hg hg0, by rw [hx, mul_smul]⟩, hw⟩
      simp only [dif_pos hPx, dif_pos hPg]
      obtain ⟨-, ⟨g1, hg1, hx1⟩, hw1⟩ := Classical.choose_spec (Classical.choose_spec hPg)
      obtain ⟨-, ⟨g2, hg2, hx2⟩, hw2⟩ := Classical.choose_spec (Classical.choose_spec hPx)
      refine key _ _ _ _ _ _ hg1 (mul_mem hg hg2) ?_ hw1 hw2
      rw [← hx1, mul_smul, ← hx2]
    · have hPg : ¬ P (g • x) := fun ⟨v, w, hv, ⟨g0, hg0, hx⟩, hw⟩ => hPx
        ⟨v, w, hv, ⟨g⁻¹ * g0, mul_mem (inv_mem hg) hg0, by rw [mul_smul, ← hx, inv_smul_smul]⟩, hw⟩
      simp only [dif_neg hPx, dif_neg hPg]

end ArtinGaloisProofs.DeformationModelRings
