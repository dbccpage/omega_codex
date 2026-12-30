import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.ResidueDegrees
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange

variable {B : ArtinGalois.Fam.Base}

theorem mem_GK_of_toGQ_eq_one (D : ArtinGalois.Fam.Datum B) {g : 𝔾 B.p} (hg : toAbsoluteGalois B.p g = 1) : g ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D := by
  show toAbsoluteGalois B.p g ∈ (D.K).fixingSubgroup
  rw [hg]; exact one_mem _

theorem ofQ_notMem_SR_of_smul_notMem (D : ArtinGalois.Fam.Datum B) {w : Place B.p} {v : QPlace} {g : 𝔾 B.p} (hg : toAbsoluteGalois B.p g = 1)
    (hw : w = g • Place.ofQ B.p v) (h : w ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D) : Place.ofQ B.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D := by
  rintro ⟨g', v', hg', e, hv⟩
  exact h ⟨g * g', v', mul_mem (mem_GK_of_toGQ_eq_one D hg) hg', by rw [hw, e, mul_smul], hv⟩

theorem under_smul {F : DworkFamily.St.Fld} {s : CharactersWithLocalConditions.G} (hs : s ∈ CharactersWithLocalConditions.Gal F) (P : Ideal CharactersWithLocalConditions.Zb) :
    Ideal.under (𝓞 F) (s • P) = Ideal.under (𝓞 F) P := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, CharactersWithLocalConditions.smul_alg (inv_mem hs)]

theorem lies_of_lies_of_liesOver_datum (D : ArtinGalois.Fam.Datum B) {P : Ideal CharactersWithLocalConditions.Zb} {w0 : RamanujanSelberg.Pl D.K} (hP : ArtinGalois.Fam.Lies P w0)
    {u : RamanujanSelberg.Pl D.F} (h : ArtinGalois.Fam.PlaceLiesAbove w0 u) : ArtinGalois.Fam.Lies P u := by
  obtain ⟨P', hP', e1, e2⟩ := h
  have := hP.1
  obtain ⟨s, hs, rfl⟩ := CharactersWithLocalConditions.trans_primes D.K P P' (hP.2.trans e1.symm)
  exact ⟨hP.1, (under_smul (CharactersWithLocalConditions.Gal_anti D.hFK hs) P).symm.trans e2⟩

theorem off_const (D : ArtinGalois.Fam.Datum B) {v : QPlace} (hv : Place.ofQ B.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D)
    {w0 : RamanujanSelberg.Pl D.K} (hw0 : ArtinGalois.Fam.Lies v.ideal w0) : ArtinGalois.Fam.Off D (fun _ => w0) := by
  have hS : ∀ s ∈ D.S0, ¬ ArtinGalois.Fam.Lies v.ideal s := fun s hs hl =>
    hv ⟨1, fun _ => v, one_mem _, (one_smul _ _).symm, Or.inl ⟨s, hs, fun _ => hl⟩⟩
  have hsub : {n : ℕ | ∃ i, ArtinGalois.Fam.Lies v.ideal (D.q i n)}.Subsingleton := by
    rintro n ⟨i, hi⟩ m ⟨j, hj⟩
    have e : D.q i n = D.q j m := IsDedekindDomain.HeightOneSpectrum.ext (hi.2.symm.trans hj.2)
    exact congrArg Prod.snd (D.hq (a₁ := (i, n)) (a₂ := (j, m)) e)
  have hev : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, n ∉ {n : ℕ | ∃ i, ArtinGalois.Fam.Lies v.ideal (D.q i n)} := by
    have hc : ∀ᶠ n in Filter.cofinite, n ∉ {n : ℕ | ∃ i, ArtinGalois.Fam.Lies v.ideal (D.q i n)} :=
      Filter.eventually_cofinite.2 (by simpa using hsub.finite)
    exact hc.filter_mono Filter.hyperfilter_le_cofinite
  filter_upwards [hev] with n hn
  rintro ⟨u, hu, hov⟩
  have hl := lies_of_lies_of_liesOver_datum D hw0 hov
  rcases hu with hu | hu
  · exact hS u hu hl
  · unfold ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂ at hu
    split_ifs at hu with h0
    · exact hu
    · obtain ⟨i, rfl⟩ := hu
      exact hn ⟨i, hl⟩

end ArtinGaloisProofs.ModelBaseChange
