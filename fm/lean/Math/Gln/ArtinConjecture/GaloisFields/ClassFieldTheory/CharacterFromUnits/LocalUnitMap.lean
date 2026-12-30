import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
noncomputable section
namespace ArtinGaloisProofs.LocalUnitMap

theorem rec : T.Rec := (WeilDeligneTheory.reciprocity_and_hecke_of_classFieldTheory ClassFieldsTheory.classFieldTheory_of_reciprocity).1

abbrev pt (F : Fld) [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hv : P.under (𝓞 F) = v.asIdeal) : Pt := ⟨F, inferInstance, v, P, hP, hv⟩

theorem mem_weil_of_decomposition_le {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal)
    (hD : ∀ g : G, g ∈ Dec P → g ∈ Gal F → g ∈ Gal k) {g : G} (hg : g ∈ WW F P) : g ∈ WW k P := by
  have l : (pt F v P hP hv).IsLocalExtension (pt k w P hP hw) := ⟨hFk, rfl⟩
  have e := (weil.sub _ _ l).1
  have hD' : g ∈ (pt F v P hP hv).D := (weil.le _).2 hg
  have h2 := Subgroup.mem_inf.1 hD'
  have : g ∈ (pt F v P hP hv).W ⊓ Gal k := Subgroup.mem_inf.2 ⟨hg, hD _ h2.1 h2.2⟩
  rw [← e] at this
  exact this

theorem val_one {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal) {g : G} (hF : g ∈ WW F P) (hk : g ∈ WW k P)
    (h : Valued.v (weilReciprocityMap (pt F v P hP hv) ⟨g, hF⟩ : v.adicCompletion F) = 1) :
    Valued.v (weilReciprocityMap (pt k w P hP hw) ⟨g, hk⟩ : w.adicCompletion k) = 1 := by
  have l : (pt F v P hP hv).IsLocalExtension (pt k w P hP hw) := ⟨hFk, rfl⟩
  obtain ⟨-, f, hf, -, hdeg, -⟩ := weil.sub _ _ l
  have h1 := rec.val (pt F v P hP hv) ⟨g, hF⟩
  have h2 := rec.val (pt k w P hP hw) ⟨g, hk⟩
  erw [h1, WithZero.exp_eq_one] at h
  erw [h2, WithZero.exp_eq_one]
  have h3 := hdeg g hk
  rw [h] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (by exact_mod_cast hf.ne')

theorem unit_val {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    (b : (v.adicCompletionIntegers K)ˣ) : Valued.v ((b : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
  have h1 : Valued.v ((b : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 := (b : v.adicCompletionIntegers K).2
  have h2 : Valued.v (((b⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 :=
    (b⁻¹ : (v.adicCompletionIntegers K)ˣ).1.2
  have h3 : ((b : v.adicCompletionIntegers K) : v.adicCompletion K) *
      (((b⁻¹ : (v.adicCompletionIntegers K)ˣ) : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
    congrArg Subtype.val b.mul_inv
  have h4 := congrArg Valued.v h3
  rw [map_mul, map_one] at h4
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h4.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

def intU {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} (a : (v.adicCompletion K)ˣ)
    (h : Valued.v (a : v.adicCompletion K) = 1) : (v.adicCompletionIntegers K)ˣ where
  val := ⟨a, h.le⟩
  inv := ⟨↑a⁻¹, by
    show Valued.v ((a⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]⟩
  val_inv := Subtype.ext (by simp)
  inv_val := Subtype.ext (by simp)

theorem valued_nW_toK_eq_one {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 k)) (b : (w.adicCompletionIntegers k)ˣ) :
    Valued.v (ClassFieldsTheory.B.localNormAtPlace hFk v w (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w b) : v.adicCompletion F) = 1 :=
  WeilDeligneTheory.F.mem_completionUnits_iff_valued.1 (ClassFieldsTheory.B.localUnitNorm_mem_integerUnits (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (unit_val b)))

def nu {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 k)) : (w.adicCompletionIntegers k)ˣ →* (v.adicCompletionIntegers F)ˣ where
  toFun b := intU (ClassFieldsTheory.B.localNormAtPlace hFk v w (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w b)) (valued_nW_toK_eq_one hFk v w b)
  map_one' := Units.ext (Subtype.ext (by simp [intU]))
  map_mul' a b := Units.ext (Subtype.ext (by simp [intU]))

theorem nu_val {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 k)) (b : (w.adicCompletionIntegers k)ˣ) :
    ((nu hFk v w b : v.adicCompletionIntegers F) : v.adicCompletion F) =
      (ClassFieldsTheory.B.localNormAtPlace hFk v w (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w b) : v.adicCompletion F) := rfl

theorem continuous_toK₂ {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (ArtinGalois.Fam.GaloisReciprocityTransfer.toK v (k := K)) :=
  Continuous.units_map _ continuous_subtype_val

theorem nu_cont {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 k)) : Continuous (nu hFk v w) := by
  have c1 : Continuous fun b => ClassFieldsTheory.B.localNormAtPlace hFk v w (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w b) := ClassFieldsTheory.B.continuous_localUnitNorm.comp (continuous_toK₂ w)
  refine Units.continuous_iff.2 ⟨continuous_induced_rng.2 ?_, continuous_induced_rng.2 ?_⟩
  · exact Units.continuous_val.comp c1
  · exact Units.continuous_coe_inv.comp c1

theorem mem_over {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 k)} {P : Ideal Zb} (hv : P.under (𝓞 F) = v.asIdeal)
    (hw : P.under (𝓞 k) = w.asIdeal) : w ∈ WeilDeligneTheory.placesOver₅ hFk v := by
  rw [WeilDeligneTheory.mem_plOver, ← hv, ← hw]
  ext x
  exact Iff.rfl

theorem carriesReciprocity_nu {F k : Fld} [NumberField F] [NumberField k] (hFk : F ≤ k) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 k)) (hvw : w ∈ WeilDeligneTheory.placesOver₅ hFk v) :
    ArtinGalois.Fam.GaloisReciprocityTransfer.CarriesReciprocity F k v w (nu hFk v w) := by
  refine ⟨nu_cont hFk v w, fun P hP hv hw g hF hk b e => ?_⟩
  have l : (pt F v P hP hv).IsLocalExtension (pt k w P hP hw) := ⟨hFk, rfl⟩
  have h1 := rec.norm _ _ l ⟨g, hF⟩ ⟨g, hk⟩ rfl
  change ((ClassFieldsTheory.B.localNormAtPlace hFk v w (ArtinGalois.Fam.GaloisReciprocityTransfer.toK w b) : (v.adicCompletion F)ˣ) : v.adicCompletion F) = _
  rw [ClassFieldsTheory.B.coe_localUnitNorm hvw]
  erw [h1, e]
  rfl

end ArtinGaloisProofs.LocalUnitMap
