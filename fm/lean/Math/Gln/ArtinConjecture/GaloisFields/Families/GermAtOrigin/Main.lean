import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.Surjectivity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F9_germ
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem exists_family_d2_isOrigin (hU : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) {𝔊 : Loci D c} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (ho : 𝓕.χ0.IsOrigin) (e : DatumChange D) :
    ∃ (𝔊2 : Loci (d2 D e) c) (𝓕2 : FamilyThroughAnchor 𝔊2 φ0), 𝓕2.χ0.IsOrigin := by
  obtain ⟨H, C, hC, hH0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨-, -, -, hOH, -⟩ := (hF B D c H C 𝓕.can hH0).2 φ0 𝓕
  obtain ⟨χ2, hμ2, hδ2, -⟩ := (hS B (d2 D e) c).2.2.2.1 1 1 IsOfFinOrder.one IsOfFinOrder.one
  have hyp229 := admissibility_aux e 𝓕.ok.1
  obtain ⟨hinv, ⟨hold0, holdn⟩, -, -, hna, htor⟩ := 𝓕.anc
  have hsph := sph_anchor 𝓕.anc
  have hd : χ2.δ = 𝓕.χ0.δ := hδ2.trans ho.2.symm
  have hform : ∀ n, IsForm n 𝓕.χ0 φ0 → IsForm n χ2 φ0 := fun n h =>
    lev_d2 hI hS c e 𝓕.ok.1 ho.1 hμ2 hd h hsph htor
  have hanc : Anchor χ2 φ0 :=
    ⟨hinv, ⟨hform 0 hold0, holdn.mono hform⟩, by rw [hμ2]; exact IsOfFinOrder.one, hδ2, hna, htor⟩
  have hoh : ContainsEigenvalues c χ2 φ0 := by
    refine ⟨fun n f hf t => ?_, fun g => by rw [hμ2]; simpa using one_mem (Oof B c.Ep)⟩
    obtain ⟨f1, hf1, rfl⟩ := exists_eigensystem_extension hS ho.1 hμ2 hd (fun x => by rw [ho.2]; simp) hf
    exact hOH.1 n f1 hf1 _
  obtain ⟨𝔊2, hcan⟩ := hU.ex B (d2 D e) c hyp229
  obtain ⟨H2, C2, rfl, hH2, -⟩ := hU.spec B (d2 D e) c 𝔊2 hyp229 hcan
  have hico : ∀ w : RamanujanSelberg.Pl D.K, (d2 D e).LiesAbovePlaceSet₂ (↑(d2 D e).S0 \ (d2 D e).P) w → IcO c (D := d2 D e) w φ0 := by
    rintro w ⟨v, ⟨hv, -⟩, hwv⟩ ar ε r hL V hV U hsum i x z hx hch
    by_cases hP : v ∈ D.P
    · obtain ⟨g, hg⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
      have hdeg : LocalCorrespondence.LF.deg g = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 g).2 (by rw [hg]; exact hx)
      have h1 := ord_one (D := D) hI ⟨hold0.1, hsph⟩ (v := (⟨v, hP⟩ : D.P)) hwv ((origin_m hS c ho.1).2 _)
        (hold0.2.2.2.2.2.1 ⟨v, hP⟩ w hwv) hL hV hdeg
      rw [← hch g hg, one_sum hsum h1 i]
      simpa using one_mem (Oof B c.Ep)
    · exact 𝓕.ico w ⟨v, ⟨hv, hP⟩, hwv⟩ ar ε r hL V hV U hsum i x z hx hch
  obtain ⟨𝓕2, h2⟩ := (hF B (d2 D e) c H2 C2 hcan hH2).1 χ2 φ0 hyp229 𝓕.ok.2 hanc hoh hico
  exact ⟨_, 𝓕2, by rw [h2]; exact ⟨hμ2, hδ2⟩⟩

end ArtinGaloisProofs.F9_germ

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F9_germ in
theorem germAtOriginImplication_holds : GermAtOriginImplication := by
  intro _ hU hI hO hS hd hF hR _ B D c 𝔊 φ0 𝓕 ho
  have hD := data_of 𝓕 hU hO hS hF
  refine ⟨existsUnique_toGerm₂ hD ho, hD.uniq, fun x hx => existsUnique_toGerm hD ho hx, ?_⟩
  intro kk hkk vv hvv u nn hnn 𝔊' 𝓕' g g' ho' hg hg' w _
  have hne : D.nn * nn ≠ ⊥ := mul_ne_zero D.hnn hnn
  have hsupp : ∀ v : RamanujanSelberg.Pl D.F, D.nn * nn ≤ v.asIdeal → v ∈ D.S0 := fun v hv =>
    (v.isPrime.mul_le.1 hv).elim (fun h => (𝓕.ok.1.1 v h).1) fun h => (𝓕'.ok.1.1 v h).1
  let e : DatumChange D := ⟨kk, hkk, vv, hvv, D.nn * nn, hne, Ideal.mul_le_inf.trans inf_le_left, hsupp⟩
  let e' : DatumChange (D.chg kk hkk vv hvv u nn hnn) := ⟨kk, hkk, vv, hvv, D.nn * nn, hne, Ideal.mul_le_inf.trans inf_le_right, hsupp⟩
  obtain ⟨𝔊2, 𝓕2, ho2⟩ := exists_family_d2_isOrigin hU hI hS hF 𝓕 ho e
  obtain ⟨g2, hg2, -⟩ := existsUnique_toGerm₂ (data_of 𝓕2 hU hO hS hF) ho2
  exact (germ_d2 hU hI hO hS hd hF hR 𝓕 ho hg e 𝓕2 ho2 hg2 w).trans
    (germ_d2 (D := D.chg kk hkk vv hvv u nn hnn) hU hI hO hS hd hF hR 𝓕' ho' hg' e' (𝔊2 := 𝔊2) 𝓕2 ho2 hg2 w).symm

end ArtinGalois.Fam
