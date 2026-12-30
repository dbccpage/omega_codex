import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DomainQuotient
import Gln.ArtinConjecture.GaloisFields.Families.FixedComponent.OccurringPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.GoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentGaloisAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem gal_le {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem galK_sub_of_mem_gal {B : Base} (D : Datum B) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) {l : ℕ} (hcyc : ArtinGalois.Data.CycExt l K1 K2) {g : AbsGaloisRat} (hg : g ∈ Gal K1) :
    GalK (D.sub K2 (h1.trans h12) h2) g :=
  ⟨gal_le (le_sup_right.trans h1 : D.F ≤ K1) hg, fun x hx => hcyc.2.2.2.1 g hg x hx⟩

theorem gal_E {B : Base} (D : Datum B) {K1 : Fld} (h1 : D.kF ≤ K1) {g : AbsGaloisRat} (hg : g ∈ Gal K1) : g ∈ Gal B.E :=
  gal_le (le_sup_left.trans h1 : B.E ≤ K1) hg

theorem conjugate_self_of_evaluation_fixed {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hF : IsForm n χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) {g : AbsGaloisRat}
    (hg : GalK D g) (hgE : g ∈ Gal B.E) (hfix : f.comp (ArtinGaloisProofs.f7_71.heckeGaloisAction n hg) = f) : IsGaloisConjugateForm g φ φ := by
  have hinj : Function.Injective (mvF (D := D) g) := fun a b e => by
    rw [← ArtinGaloisProofs.f7_71.mvF_inv_mvF₂ hg a, ← ArtinGaloisProofs.f7_71.mvF_inv_mvF₂ hg b, e]
  have hS' : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (mvF g w) φ a := hinj.tendsto_cofinite.eventually hS
  filter_upwards [ArtinGaloisProofs.f7_71.eventually_not_in_badPlaces (D := D) n, hS'] with w hw hb'
  obtain ⟨b, hb⟩ := hb'
  intro P w' a hP hP' ha
  have hm : MapsPlaceTo₅ D g w w' := ⟨P, hP.1, hP.2, hP'.2⟩
  obtain rfl := ArtinGaloisProofs.f7_71.mv_eq hg hm
  have hsa : HasSatakeParameters₂ w φ a := ⟨φ, ArtinGaloisProofs.f7_71.mem_sp_self₂ hF.1 hS, hF.1.ne, ha⟩
  have hsb : HasSatakeParameters₂ (mvF g w) φ b := ⟨φ, ArtinGaloisProofs.f7_71.mem_sp_self₂ hF.1 hS, hF.1.ne, hb⟩
  obtain ⟨hc, hv⟩ := ArtinGaloisProofs.f7_71.act_val hE hg ⟨w, hw⟩ hsb
  rw [if_pos hgE] at hc hv
  have e : a = b := ArtinGaloisProofs.f7_71.sat_ext w ha.1 hc fun i hi hN => by
    exact (hE.2 ⟨w, hw⟩ i a hi hN hsa).symm.trans ((RingHom.congr_fun hfix _).symm.trans (hv i hi hN))
  rw [e]; exact hb

theorem overS_of_lim (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {y : bT D c →+* Ql B.p}
    {Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ} (hy : LimOf χ y Fs) (hμ : IsOfFinOrder χ.μ) : LiesOverCharacter χ y := by
  obtain ⟨-, -, hch, -⟩ := hS B D c
  obtain ⟨⟨fS, hfS, -⟩, hlev⟩ := hch χ
  refine ⟨fS, hfS, fun s x hsx => ?_⟩
  obtain ⟨f, hf, hlim⟩ := hy
  refine tendsto_nhds_unique (hlim (levelwiseAlgebraMap D c s)) ((ArtinGaloisProofs.f2_21xa.tend hμ hfS hsx).congr' ?_)
  filter_upwards [hf] with n hn
  exact ((hlev n hn.1.2.1).2 fS ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) hfS hn.2.1 (s n)).symm

theorem natCast_p_notMem_asIdeal {B : Base} {D : Datum B} (hS0 : D.S0p) {n : ℕ} {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : (B.p : 𝓞 D.K) ∉ w.asIdeal := by
  intro hp
  let _ := ArtinGaloisProofs.F8B_loc.alg D.hFK
  have hov := ArtinGaloisProofs.F8B_loc.liesOver_under₄ D.hFK w
  have e := ArtinGaloisProofs.F8B_loc.under_of_liesOver D.hFK hov
  apply hw
  refine ⟨w.under (𝓞 D.F), Or.inl ((hS0 _).2 ?_), hov⟩
  rw [← e, Ideal.under_def, Ideal.mem_comap, map_natCast]
  exact hp

end ArtinGaloisProofs.DescentGaloisAction
