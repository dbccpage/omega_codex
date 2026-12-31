import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
open NumberField Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
variable {k : Fld} [NumberField k]

theorem satake_heckeCharIsobaric {K : Fld} [NumberField K] (χ : Hecke K) (w : AutomorphicTensorProduct.Pl K) : satI (heckeCharIsobaric χ) w = sat (χ.cusp.loc w) := by
  simp [satI, heckeCharIsobaric]

theorem hecke_unramified_of_inertia_le {E L : Fld} [NumberField E] {χ : Gal E →* ℂˣ} {η : Hecke E} (hc : Continuous χ) (a : IsArt χ η)
    (h : ∀ g : Gal E, (g : G) ∈ Gal L → χ g = 1) (hI : ∀ Q : Ideal Zb, Q.IsMaximal → LocalInertiaGroup E Q ≤ Gal L) (w : AutomorphicTensorProduct.Pl E) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc w) := by
  have e0 : (PolarisedDeformation.pt E (ptV E w).P (ptV E w).max).v = w := IsDedekindDomain.HeightOneSpectrum.ext (ptV E w).ov
  suffices key : ∀ Q (hQ : Q.IsMaximal), LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (η.loc (PolarisedDeformation.pt E Q hQ).v) by
    have := key _ (ptV E w).max
    rwa [e0] at this
  intro Q hQ u hu
  obtain ⟨g, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt E Q hQ) u
  have e : ‖((weilReciprocityMap (PolarisedDeformation.pt E Q hQ) g : (PolarisedDeformation.pt E Q hQ).Kˣ) : (PolarisedDeformation.pt E Q hQ).K)‖ = SymplecticTransfer.qv (PolarisedDeformation.pt E Q hQ).v ^ (-(-deg (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P g)) := by
    rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt E Q hQ) g)
  have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt E Q hQ)
  have d0 : deg (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P g = 0 := by
    rw [hu, neg_neg] at e
    have q1 := SymplecticTransfer.one_lt_residueCard₇ (PolarisedDeformation.pt E Q hQ).v
    exact (zpow_eq_one_iff_right₀ (by linarith) q1.ne').1 e.symm
  have gi : (g : G) ∈ LocalInertiaGroup (PolarisedDeformation.pt E Q hQ).k (PolarisedDeformation.pt E Q hQ).P := (WeilDeligneTheory.weil.ker _ _ g.2).1.1 d0
  have gE : (g : G) ∈ Gal E := (Subgroup.mem_inf.1 gi).2
  have l := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.reciprocityChar_loc_eq_artinChar hc a hQ (g : G) g.2 gE
  rw [h ⟨g, gE⟩ (hI Q hQ gi), chQ, subgroupExtendByZero_of_mem₂ _ g.2] at l
  exact Units.ext l

theorem exists_eulerPolynomial_eq_inducedEulerFactor (c : UnitaryHeckeCharacterOver k) (hU : ∀ w, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (c.χ.loc w)) (hI : ∀ Q : Ideal Zb, Q.IsMaximal → LocalInertiaGroup k Q ≤ Gal c.K)
    (P : Ideal Zb) (hP : P.IsMaximal) : ∃ t : Multiset ℂ, 0 ∉ t ∧ eulerPolynomial₂ t = inducedEulerFactor c.le (heckeCharIsobaric c.χ) (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ (PolarisedDeformation.pt k P hP).W, c.R P g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨s, hs, e⟩ := LocalLanglandsCorrespondence.ml.decomp c P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = expand ℂ (AutomorphicTensorProduct.fd c.le w) (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.sat (c.χ.cusp.loc w))) ∧ ∀ g ∈ (PolarisedDeformation.pt k P hP).W,
        restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (LocalLanglandsCorrespondence.hq c.χ (s w • P))) g =
          (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    exact LocalLanglandsCorrespondence.ml.eul_term c P hP hsk hsu (hU w) (hI _ (WeilDeligneTheory.max_smul (s w) hP))
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, h⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 h
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, inducedEulerFactor]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [(ht w hw).2.1, satake_heckeCharIsobaric]
  · rw [e, Finset.sum_apply, LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    exact Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg
end CMBaseChange
