import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeData
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PlaceTranslation
import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.MovingPrimes
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Conclusion
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.HeckePolynomialPowers
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l6
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off)

variable {B : Base}

theorem char_eq_p {v : QPlace} : (B.p : DworkFamily.St.Zb) ∈ v.ideal ↔ v.char = B.p :=
  ⟨fun h => (QPlace.char_eq_of_mem B.fp.out h), fun h => h ▸ v.char_mem⟩

theorem tame_ofQ {v : QPlace} (hp : (B.p : DworkFamily.St.Zb) ∉ v.ideal) : ArtinGalois.ReciprocityTheoremAssembly.Tame (Place.ofQ B.p v) := by
  refine ⟨⟨v.char, ?_⟩, fun h => hp (char_eq_p.2 ?_)⟩
  · rw [Place.ofQ, Place.char_ofSeq]
    rfl
  · have h' : (Place.ofSeq B.p fun _ => v).char = _ := h
    rw [Place.char_ofSeq] at h'
    exact (Germ.coe_eq.1 h').exists.choose_spec

theorem p_not_mem {D : Datum B} {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hv : Lies v.ideal w) (hp : (B.p : 𝓞 D.K) ∉ w.asIdeal) :
    (B.p : DworkFamily.St.Zb) ∉ v.ideal := fun h => hp ((ArtinGaloisProofs.CoordinateCoefficientChange.nat_mem hv B.p).2 h)

theorem in_sr (D : Datum B) {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hv : Lies v.ideal w) (h : D.LiesAbovePlaceSet₂ D.S0 w) :
    Place.ofQ B.p v ∈ FamilyThroughAnchor.SR D := by
  obtain ⟨s, hs, hl⟩ := (ArtinGaloisProofs.CoordinateCoefficientChange.in_iff D hv _).1 h
  exact ⟨1, fun _ => v, one_mem _, (one_smul _ _).symm, .inl ⟨s, hs, fun _ => hl⟩⟩

theorem not_sr {Δ : FamilySystemData B} {D : Datum B} {A : ArtinGalois.Fam.F0 D} {S : Setting B.p} (hg : BelongsToGroundField Δ A) (f : Fits Δ A S)
    {v : QPlace} (hp : (B.p : DworkFamily.St.Zb) ∉ v.ideal) : Place.ofQ B.p v ∉ FamilyThroughAnchor.SR D := by
  rintro ⟨g, u, hgK, e, ⟨s, hs, hl⟩ | ⟨i, hi⟩⟩
  · refine (tame_ofQ hp).2 ?_
    rw [e]
    exact (ArtinGaloisProofs.rk5_h.smul_pPlaces g _).2 (ArtinGaloisProofs.rk5_h.ofSeq_pPlaces
      (.of_forall fun m => ArtinGaloisProofs.rk5_h.p_mem (hl m) ((hg.1.2.2.2.2.2.1 s).1 hs)))
  · refine ArtinGaloisProofs.DecompositionInertiaTransport.not_fixed (D := D) hi g ?_
    rw [← e]
    exact (tame_ofQ hp).1

theorem off_const (D : Datum B) {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hv : Lies v.ideal w) (hp : (B.p : DworkFamily.St.Zb) ∉ v.ideal)
    (hS : ¬ D.LiesAbovePlaceSet₂ D.S0 w) : Off D (fun _ => w) := by
  by_contra hc
  have hc' : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w :=
    (Ultrafilter.eventually_not.2 hc).mono fun n hn => not_not.1 hn
  have h : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∃ i, Lies v.ideal (D.q i n) := by
    filter_upwards [hc'] with n hn
    obtain ⟨s, hs, hl⟩ := (ArtinGaloisProofs.CoordinateCoefficientChange.in_iff D hv _).1 hn
    rcases hs with hs | hs
    · exact absurd ((ArtinGaloisProofs.CoordinateCoefficientChange.in_iff D hv _).2 ⟨s, hs, hl⟩) hS
    · unfold Datum.AuxiliaryPlaceSet₂ at hs
      split at hs
      · exact hs.elim
      · obtain ⟨i, rfl⟩ := hs
        exact ⟨i, hl⟩
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
  refine ArtinGaloisProofs.DecompositionInertiaTransport.not_fixed (D := D) (v := fun _ => v) hi 1 ?_
  rw [one_smul]
  exact (tame_ofQ hp).1

theorem place_off {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ}
    {S : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m} (l : IsFam 𝓕 e X)
    {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hv : Lies v.ideal w) (hp : (B.p : DworkFamily.St.Zb) ∉ v.ideal)
    (hlev : Place.ofQ B.p v ∉ X.lev) : ¬ D.LiesAbovePlaceSet₂ D.S0 w := fun h =>
  hlev ((l.lev _).2 ⟨tame_ofQ hp, in_sr D hv h⟩)

theorem unr_all {D : Datum B} {c : Coef B} [CanP] {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ}
    {S : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m} (l : IsFam 𝓕 e X)
    (hr : X.ram = ∅) {w : RamanujanSelberg.Pl D.K} (hp : (B.p : 𝓞 D.K) ∉ w.asIdeal) : ArtinGalois.Fam.UnrAt w φ := by
  by_cases hS : D.LiesAbovePlaceSet₂ D.S0 w
  · by_contra hn
    obtain ⟨P, hP⟩ := ArtinGaloisProofs.F8T_form.ex_lies w
    let v : QPlace := ⟨P, hP.1⟩
    have hv : Lies v.ideal w := hP
    have hnp := p_not_mem hv hp
    have : Place.ofQ B.p v ∈ X.ram :=
      (l.ram _).2 ⟨(l.lev _).2 ⟨tame_ofQ hnp, in_sr D hv hS⟩, 1, one_mem _, v, w, (one_smul _ _).symm, hv, hn⟩
    rw [hr] at this
    exact this.elim
  · exact ArtinGaloisProofs.DescentMatchAlmostAll.satAt_of_unr (ArtinGaloisProofs.FamilyBaseChangeExistence.unr 𝓕 w hS)

theorem exists_under {Δ : FamilySystemData B} {D : Datum B} {A : ArtinGalois.Fam.F0 D} {S : Setting B.p} (f : Fits Δ A S) (u : Place B.p)
    (hu : ArtinGalois.ReciprocityTheoremAssembly.Tame u) : ∃ s : RamanujanSelberg.Pl D.F, ∀ (v : QPlace) (w : RamanujanSelberg.Pl D.K), Lies v.ideal w → ¬ PlaceLiesAbove w s →
      Place.ofQ B.p v ∉ u.prime S.F := by
  obtain ⟨g, hgK, v, rfl⟩ := ArtinGaloisProofs.rk5_h.exists_smul_ofSeq S u
  obtain ⟨l, hl⟩ := hu.1
  rw [Place.char_smul, Place.char_ofSeq] at hl
  have hl' : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, (v n).char = l := Germ.coe_eq.1 hl
  obtain ⟨n1, hn1⟩ := hl'.exists
  have hl0 : l ≠ 0 := hn1 ▸ (v n1).char_prime.ne_zero
  have hfin : {s : RamanujanSelberg.Pl D.F | s.asIdeal ∣ Ideal.span {(l : 𝓞 D.F)}}.Finite :=
    Ideal.finite_factors (by simpa [Ideal.span_singleton_eq_bot] using hl0)
  haveI := hfin.to_subtype
  have h : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, ∃ s : {s : RamanujanSelberg.Pl D.F | s.asIdeal ∣ Ideal.span {(l : 𝓞 D.F)}}, Lies (v n).ideal s.1 := by
    filter_upwards [hl'] with n hn
    obtain ⟨s, hs⟩ := ArtinGaloisProofs.CoordinateCoefficientChange.exists_place_lies_qPlace D.F (v n)
    refine ⟨⟨s, Ideal.dvd_span_singleton.2 ((ArtinGaloisProofs.CoordinateCoefficientChange.nat_mem hs l).2 ?_)⟩, hs⟩
    rw [← hn]
    exact (v n).char_mem
  obtain ⟨s, hs⟩ : ∃ s : RamanujanSelberg.Pl D.F, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, Lies (v n).ideal s := by
    obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact ⟨s.1, hs⟩
  obtain ⟨n0, hn0⟩ := Filter.Eventually.exists hs
  refine ⟨s, fun v' w hv' hns hmem => hns ?_⟩
  obtain ⟨a, ha, e⟩ := hmem
  let u' : ℕ → QPlace := fun n => if Lies (v n).ideal s then v n else v n0
  have hu' : ∀ n, Lies (u' n).ideal s := fun n => by
    show Lies (if _ then _ else _ : QPlace).ideal s
    split_ifs with hn
    exacts [hn, hn0]
  rw [Place.ofSeq_congr (v' := u') (hs.mono fun n hn => (if_pos hn).symm), smul_smul] at e
  obtain ⟨n, hn⟩ := (ArtinGaloisProofs.CoordinateCoefficientChange.ev_lies f.F (mul_mem ha (S.K_le_F hgK)) hu' e).exists
  obtain ⟨s', hs', P, hP⟩ := (ArtinGaloisProofs.CoordinateCoefficientChange.in_iff D hv' {s}).2 ⟨s, rfl, hn⟩
  exact (Set.mem_singleton_iff.1 hs') ▸ ⟨P, hP⟩

end ArtinGaloisProofs.rk_l6
