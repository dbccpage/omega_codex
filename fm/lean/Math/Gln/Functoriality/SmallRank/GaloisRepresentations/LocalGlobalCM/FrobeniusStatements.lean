import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.FieldModel
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.DegreeShiftingStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace LocalGlobalTorsion.T
def FrobeniusCharpolyIndependent : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ρb : Rep 2 (kl l)) (w : TameTaylorWilesSystems.Pl F)
  (P P' : Ideal Zb) (φ φ' : G), IsHom (Gal F) ρb → TameTaylorWilesSystems.Ov w P → TameTaylorWilesSystems.Ov w P' → Unram F P' ρb → IsFrob F P φ →
  IsFrob F P' φ' → (ρb φ⁻¹).val.charpoly = (ρb φ'⁻¹).val.charpoly
def TaylorWilesConditionModMaximal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (φ : G) (α β β' : OE E) (A : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep 2 A.R) (d₁ d₂ : G → A.R), rs E β = rs E β' → TaylorWilesSplitCondition F P φ α β A ρ d₁ d₂ → TaylorWilesSplitCondition F P φ α β' A ρ d₁ d₂
end LocalGlobalTorsion.T
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching
namespace PrimesOverSamePlace
variable {l : ℕ} [Fact l.Prime] {F : Fld}

theorem hecke_polynomial_eq_of_over_same_place [NumberField F] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (hP : P.IsMaximal)
    (hP' : P'.IsMaximal) (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') : TotallyRealModularity.hp2 π P hP = TotallyRealModularity.hp2 π P' hP' := by
  unfold TotallyRealModularity.hp2
  rw [TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o, TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ o', TameTaylorWilesSystems.S1.place_eq_of_over o hP, TameTaylorWilesSystems.S1.place_eq_of_over o' hP']

theorem ex_D [NumberField F] {U : Set (Ideal Zb)} (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) : ∃ D : Finset (TameTaylorWilesSystems.Pl F), IsPlacesUnder U D := by
  obtain ⟨B, hB⟩ := lv.fin
  have hf : {w : TameTaylorWilesSystems.Pl F | ∃ P ∈ U, TameTaylorWilesSystems.Ov w P}.Finite := by
    refine (B.finite_toSet.biUnion (t := fun p => {w : TameTaylorWilesSystems.Pl F | p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal}) fun p _ => ?_).subset ?_
    · by_cases hp : p.Prime
      · refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) ?_).subset fun w hw => ?_
        · simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
        · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw.2)
      · simp [hp]
    · rintro w ⟨P, hU, o⟩
      have h := hB P hU
      simp only [Off, not_forall, not_not] at h
      obtain ⟨p, hp, pp, hm⟩ := h
      exact Set.mem_biUnion hp ⟨pp, (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).1 hm⟩
  exact ⟨hf.toFinset, fun w => by simp⟩

theorem ex_unif [NumberField F] : ∃ ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ, ∀ w, TameTaylorWilesSystems.Unif (ϖ w) :=
  Classical.skolem.1 fun w => TameTaylorWilesSystems.IntegralEigenvalues₂.exists_unif w

theorem tame_characters_one_of_uniformizer [NumberField F] {S : Type} [CommRing S] (D : Finset (TameTaylorWilesSystems.Pl F)) {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    (h : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) : Tm D (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → S) ϖ :=
  ⟨fun _ _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩, h⟩

theorem compatibility_of_over_same_place [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {w : TameTaylorWilesSystems.Pl F}
    {P P' : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (c : ModularityOverCMFields.Cmp l F B U P) : ModularityOverCMFields.Cmp l F B U P' := by
  obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
  have hk : PolarisedDeformation.kp F ≤ F := inf_le_left
  have hn : ∀ p : ℕ, (p : Zb) ∈ g • P ↔ (p : Zb) ∈ P := fun p =>
    (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o' p).trans (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).symm
  refine ⟨fun p hp pp h => c.1 p hp pp ((hn p).1 h), fun h => c.2.1 ?_, fun h => c.2.2.1 ((hn l).1 h), ?_⟩
  · simpa using lv.inv _ h _ (CharactersWithLocalConditions.Gal_anti hk (inv_mem hg))
  · exact RankTwoModularityLifting.PrimeTypeCoefficientField.spl_same bs.1.1 c.2.2.2 ⟨g, CharactersWithLocalConditions.Gal_anti hk hg, rfl⟩

theorem mem_heckePolynomialComparisonPlaces [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) {w : TameTaylorWilesSystems.Pl F}
    {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) (c : ModularityOverCMFields.Cmp l F B U P) : w ∈ HeckePolynomialComparisonPlaces l F B U :=
  fun _ o' => compatibility_of_over_same_place bs lv o o' c

theorem not_D [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} (h : IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F}
    (hw : w ∈ HeckePolynomialComparisonPlaces l F B U) : w ∉ D := fun hD => by
  obtain ⟨P, hU, o⟩ := (h w).1 hD
  exact (hw P o).2.1 hU

theorem ex_place [NumberField F] {U : Set (Ideal Zb)} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (B B' : Finset ℕ) :
    ∃ w : TameTaylorWilesSystems.Pl F, w ∈ HeckePolynomialComparisonPlaces l F B U ∧ ∀ P, TameTaylorWilesSystems.Ov w P → Off B' P := by
  obtain ⟨B₀, hB₀⟩ := lv.fin
  by_contra hn
  have := TameTaylorWilesSystems.CommonEigenvectors.splitDense (PolarisedDeformation.kp F) F ∅ (insert l (B ∪ B' ∪ B₀)) ∅ bs.1.1 isClosed_empty (fun w P φ hG o hB _ => by
    have hm := fun p (h : p ∈ insert l (B ∪ B' ∪ B₀)) => h
    have c : ModularityOverCMFields.Cmp l F B U P := ⟨fun p hp => hB p (by simp [hp]), fun h => hB₀ P h fun p hp => hB p (by simp [hp]),
      hB l (by simp) Fact.out, (hG P o).2⟩
    refine (hn ⟨w, mem_heckePolynomialComparisonPlaces bs lv o c, fun P' o' p hp pp h => ?_⟩).elim
    exact hB p (by simp [hp]) pp ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).2 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o' p).1 h))) (one_mem (Gal F))
  exact this

theorem tr_frob [NumberField F] {A : Type} [CommRing A] {r : Rep 2 A} (hom : IsHom (Gal F) r) {w : TameTaylorWilesSystems.Pl F}
    {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hu : Unram F P' r) (f : IsFrob F P φ)
    (f' : IsFrob F P' φ') : (r φ⁻¹).val.trace = (r φ'⁻¹).val.trace := by
  obtain ⟨s, hs, rfl⟩ := (TameTaylorWilesSystems.TaylorWilesLevels.galConj F).1 w P P' o o'
  have f₂ : IsFrob F (s • P) (s * φ * s⁻¹) := by simpa using ClassFieldsTheory.A.frob_conj f (inv_mem hs)
  have hx := ((TameTaylorWilesSystems.TaylorWilesLevels.galConj F).2 _ _ _ o'.1 f₂ f').2
  set x := (s * φ * s⁻¹)⁻¹ * φ' with hxd
  have hF : x ∈ Gal F := mul_mem (inv_mem f₂.1) f'.1
  have e : φ'⁻¹ = x⁻¹ * (s * (φ⁻¹ * s⁻¹)) := by rw [hxd]; group
  have hi : r x⁻¹ = 1 := hu _ (Subgroup.mem_inf.2 ⟨inv_mem hx, inv_mem hF⟩)
  have h1 := inv_mem f.1
  rw [e, hom _ (inv_mem hF) _ (mul_mem hs (mul_mem h1 (inv_mem hs))), hi, one_mul,
    hom _ hs _ (mul_mem h1 (inv_mem hs)), hom _ h1 _ (inv_mem hs), Units.val_mul, Units.val_mul,
    Matrix.trace_mul_comm, Matrix.mul_assoc, ← Units.val_mul, ← hom _ (inv_mem hs) _ hs, inv_mul_cancel, hom.one,
    Units.val_one, Matrix.mul_one]

end PrimesOverSamePlace
end DerivedPatching
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open scoped Matrix Pointwise Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace LocalGlobalTorsion.T

theorem _root_.DerivedPatching.FrobeniusCharpolyInvariance.charpoly_frobenius_eq_of_over_same_place {F : Fld} [NumberField F] {A : Type} [CommRing A] {r : Rep 2 A} (hom : IsHom (Gal F) r) {w : TameTaylorWilesSystems.Pl F}
    {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hu : Unram F P' r) (f : IsFrob F P φ)
    (f' : IsFrob F P' φ') : (r φ⁻¹).val.charpoly = (r φ'⁻¹).val.charpoly := by
  obtain ⟨s, hs, rfl⟩ := (TameTaylorWilesSystems.TaylorWilesLevels.galConj F).1 w P P' o o'
  have f₂ : IsFrob F (s • P) (s * φ * s⁻¹) := by simpa using ClassFieldsTheory.A.frob_conj f (inv_mem hs)
  have hx := ((TameTaylorWilesSystems.TaylorWilesLevels.galConj F).2 _ _ _ o'.1 f₂ f').2
  set x := (s * φ * s⁻¹)⁻¹ * φ' with hxd
  have hF : x ∈ Gal F := mul_mem (inv_mem f₂.1) f'.1
  have e : φ'⁻¹ = x⁻¹ * (s * (φ⁻¹ * s⁻¹)) := by rw [hxd]; group
  have hi : r x⁻¹ = 1 := hu _ (Subgroup.mem_inf.2 ⟨inv_mem hx, inv_mem hF⟩)
  have h1 := inv_mem f.1
  have hv : r s⁻¹ = (r s)⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← hom _ (inv_mem hs) _ hs, inv_mul_cancel, hom.one])
  rw [e, hom _ (inv_mem hF) _ (mul_mem hs (mul_mem h1 (inv_mem hs))), hi, one_mul,
    hom _ hs _ (mul_mem h1 (inv_mem hs)), hom _ h1 _ (inv_mem hs), hv, ← mul_assoc, Units.val_mul, Units.val_mul]
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem frobeniusCharpolyIndependent_holds : FrobeniusCharpolyIndependent := fun _ _ _ _ _ _ _ _ _ _ hom o o' hu f f' => DerivedPatching.FrobeniusCharpolyInvariance.charpoly_frobenius_eq_of_over_same_place hom o o' hu f f'

theorem taylorWilesConditionModMaximal_holds : TaylorWilesConditionModMaximal := by
  intro l _ E F P φ α β β' A ρ d₁ d₂ hb ⟨e, h1, h2, h3, h4, h5⟩
  refine ⟨e, h1, h2, h3, h4, fun i j => ?_⟩
  have hm : algebraMap _ A.R (β - β') ∈ maximalIdeal A.R :=
    A.lam _ (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub, hb, sub_self]))
  have : ((ρ φ).val - (algebraMap _ A.R α • e + algebraMap _ A.R β' • (1 - e))) i j =
      ((ρ φ).val - (algebraMap _ A.R α • e + algebraMap _ A.R β • (1 - e))) i j +
        algebraMap _ A.R (β - β') * (1 - e) i j := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
    ring
  rw [this]
  exact add_mem (h5 i j) (Ideal.mul_mem_right _ _ hm)

end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ}

def PlacesOverPrimes₃ (F : Fld) [NumberField F] (B : Finset ℕ) : Finset (Pl F) :=
  B.biUnion fun p => if h : p.Prime then @DerivedPatching.PlaceRepresentatives₂.Lw p ⟨h⟩ F _ else ∅

theorem mem_places_over_primes_iff {F : Fld} [NumberField F] {B : Finset ℕ} {w : Pl F} :
    w ∈ PlacesOverPrimes₃ F B ↔ ∃ p ∈ B, p.Prime ∧ (p : 𝓞 F) ∈ w.asIdeal := by
  simp only [PlacesOverPrimes₃, Finset.mem_biUnion]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  by_cases h : p.Prime
  · rw [dif_pos h, DerivedPatching.PlaceRepresentatives₂.Lw, Set.Finite.mem_toFinset]
    exact ⟨fun hw => ⟨h, hw⟩, fun hw => hw.2⟩
  · rw [dif_neg h]; simp [h]

def TaylorWilesPlaces₆ {F : Fld} (Q : DerivedPatching.TaylorWilesData F E q) : Finset (Pl F) := Finset.univ.image Q.w ∪ Finset.univ.image Q.w'

def TaylorWilesBadPlaces (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (B : Finset ℕ) (D : Finset (Pl F)) (Q : DerivedPatching.TaylorWilesData F E q) :
    Finset (Pl F) := Q.lev D ∪ DerivedPatching.PlaceRepresentatives₂.Lw l F ∪ PlacesOverPrimes₃ F B

theorem mem_taylorWilesPlaces_iff {F : Fld} {Q : DerivedPatching.TaylorWilesData F E q} {w : Pl F} : w ∈ TaylorWilesPlaces₆ Q ↔ ∃ i, Q.w i = w ∨ Q.w' i = w := by
  simp only [TaylorWilesPlaces₆, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h => h.elim (fun ⟨i, e⟩ => ⟨i, Or.inl e⟩) fun ⟨i, e⟩ => ⟨i, Or.inr e⟩,
    fun ⟨i, e⟩ => e.elim (fun e => Or.inl ⟨i, e⟩) fun e => Or.inr ⟨i, e⟩⟩

theorem taylorWilesPlaces_subset_level {F : Fld} [NumberField F] {D : Finset (Pl F)} {Q : DerivedPatching.TaylorWilesData F E q} :
    TaylorWilesPlaces₆ Q ⊆ Q.lev D := fun w h => by
  obtain ⟨i, e | e⟩ := mem_taylorWilesPlaces_iff.1 h <;> subst e <;> simp [DerivedPatching.TaylorWilesData.lev]

theorem lev_sub {F : Fld} [NumberField F] {B : Finset ℕ} {D : Finset (Pl F)} {Q : DerivedPatching.TaylorWilesData F E q} :
    Q.lev D ⊆ TaylorWilesBadPlaces l F B D Q := fun w h => by simp [TaylorWilesBadPlaces, h]

section
variable {F : Fld} [NumberField F] [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (Pl F)}

theorem heckePolynomialComparisonPlaces_eq {ρb : Rep 2 (kl l)} {N : ℕ} {Q : DerivedPatching.TaylorWilesData F E q} (hu : DerivedPatching.IsPlacesUnder U D)
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ρb N) : DerivedPatching.HeckePolynomialComparisonPlaces l F B U = opI (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) := by
  ext w
  simp only [opI, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · intro hw
    by_cases hy : w ∈ TaylorWilesPlaces₆ Q
    · exact Or.inr hy
    left
    obtain ⟨P, o⟩ := QuaternionJacquetLanglands.UnitaryDatumLevels.exists_prime_over_place₃ w
    have c := hw P o
    refine ⟨fun hb => ?_, (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 c.2.2.2⟩
    simp only [TaylorWilesBadPlaces, Finset.mem_union] at hb
    rcases hb with (hb | hL) | hB
    · by_cases hD : w ∈ D
      · exact DerivedPatching.PrimesOverSamePlace.not_D hu hw hD
      · apply hy
        simp only [DerivedPatching.TaylorWilesData.lev, Finset.mem_union, hD, false_or] at hb
        exact hb.elim (fun h => Finset.mem_union_left _ h) fun h => Finset.mem_union_right _ h
    · exact c.2.2.1 ((DerivedPatching.PlaceRepresentatives₂.mem_places_over_l_iff o).1 hL)
    · obtain ⟨p, hp, pp, hw'⟩ := mem_places_over_primes_iff.1 hB
      exact c.1 p hp pp ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).2 hw')
  · rintro (⟨hB, hs⟩ | hy)
    · intro P o
      refine ⟨fun p hp pp hpP => hB ?_, fun hU => hB ?_, fun hl => hB ?_, (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).2 hs⟩
      · exact Finset.mem_union_right _ (mem_places_over_primes_iff.2 ⟨p, hp, pp, (TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).1 hpP⟩)
      · exact lev_sub (Finset.mem_union_left _ (Finset.mem_union_left _ ((hu w).2 ⟨P, hU, o⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((DerivedPatching.PlaceRepresentatives₂.mem_places_over_l_iff o).2 hl))
    · obtain ⟨i, e | e⟩ := mem_taylorWilesPlaces_iff.1 hy <;> subst e
      · exact (hok.mem i).1
      · exact (hok.mem i).2

theorem off_eq {Q : DerivedPatching.TaylorWilesData F E q} :
    Q.off (opI (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q)) = {w : Pl F | w ∉ TaylorWilesBadPlaces l F B D Q ∧ cP (E := F) w ≠ w} := by
  ext w
  simp only [DerivedPatching.TaylorWilesData.off, opI, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨h | hy, hn⟩
    · exact h
    · obtain ⟨i, e | e⟩ := mem_taylorWilesPlaces_iff.1 hy
      · exact ((hn i).1 e.symm).elim
      · exact ((hn i).2 e.symm).elim
  · intro h
    refine ⟨Or.inl h, fun i => ⟨fun e => h.1 ?_, fun e => h.1 ?_⟩⟩ <;> subst e
    · exact lev_sub (taylorWilesPlaces_subset_level (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inl rfl⟩))
    · exact lev_sub (taylorWilesPlaces_subset_level (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inr rfl⟩))
end
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F] [IsCMField F]

theorem annihilator_ne_top_of_primaryPart_ne_bot {S : Type} [CommRing S] {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → S}
    {ϖ : ∀ w : Pl F, (Fv w)ˣ} (Z : DerivedPatching.PGL2IwahoriSystem S Y c (opI Yu B) ϖ) (𝔪 : Ideal (MvPolynomial (opI Yu B) S))
    (N : Type) [AddCommGroup N] [Module S N] (j : ℕ) (h : DerivedPatching.PrimaryPart 𝔪 (Z.H N j) ≠ ⊥) : primaryCohomologyAnnihilator Z 𝔪 N ≠ ⊤ := by
  intro ht
  apply h
  have h1 : (1 : MvPolynomial _ S) ∈ primaryCohomologyAnnihilator Z 𝔪 N := ht ▸ Submodule.mem_top
  have h2 := Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 h1 j)
  rw [Module.mem_annihilator] at h2
  rw [eq_bot_iff]
  intro x hx
  have := h2 ⟨x, hx⟩
  erw [map_one, one_smul] at this
  simpa using congrArg Subtype.val this

theorem core {q N m δ : ℕ} (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (Y Yu B' : Finset (Pl F))
    (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (u : Pl F → OE E) (I J : Set (Pl F))
    (a : I → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c I ϖ) (hI : I = opI Yu B')
    (hJ : J = {w : Pl F | w ∉ B' ∧ cP (E := F) w ≠ w}) (hJI : J ⊆ I)
    (hds : ∀ (a' : opI Yu B' → OE E) (Z' : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (opI Yu B') ϖ),
      (∀ w : opI Yu B', if w.1 ∈ Yu then a' w = u w else DerivedPatching.Trc ρb w.1 (a' w)) →
      DegreeShiftingStatement ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb
        (primaryCohomologyAnnihilator Z' (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a') (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m)) δ)
    (hm : ∀ 𝔞, DegreeShiftingStatement ι (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb 𝔞 δ →
      TorsionLocalGlobalCompatibilityPGL2 (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb 𝔞 (2 * δ))
    (ha : ∀ w : I, if w.1 ∈ Yu then a w = u w else DerivedPatching.Trc ρb w.1 (a w))
    (hne : ∃ j, DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a)
      (Z.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j) ≠ ⊥) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u).T₀ →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
      MatchesHeckeType (heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B' c ϖ u) ρb A ev ρ ∧
      ∃ ev' : MvPolynomial J (PolarisedDeformation.DiamondGroupRing E q N) →ₐ[OE E] A.R, (∀ x, ev' (C x) = ev (C x)) ∧
        (∀ w : J, ∀ h : w.1 ∉ B' ∧ cP (E := F) w.1 ≠ w.1, ev' (X w) = ev (X ⟨w.1, h⟩)) ∧
        ∀ j, ∀ f ∈ RingHom.ker ev' ^ (2 * δ),
          ∀ x ∈ DerivedPatching.PrimaryPart (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N).toRingHom a) (Z.H (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) j),
            rename (Set.inclusion hJI) f • x = 0 := by
  subst hJ
  subst hI
  obtain ⟨j, hj⟩ := hne
  rcases hm _ (hds a Z ha) with htop | ⟨A, ev, ρ, hfin, -, htyp, hker⟩
  · exact absurd htop (annihilator_ne_top_of_primaryPart_ne_bot Z _ _ j hj)
  · refine ⟨A, ev, ρ, hfin, htyp, ev, fun _ => rfl, fun w h => rfl, fun j f hf x hx => ?_⟩
    have h1 : f ∈ primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : _ →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ m) :=
      hker hf
    have h2 := Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 h1 j)
    rw [Module.mem_annihilator] at h2
    exact congrArg Subtype.val (h2 ⟨x, hx⟩)
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem heckeData_generated {F : Fld} [NumberField F] [IsCMField F] (S : Type) [CommRing S] [Algebra (OE E) S]
    (e : S →ₐ[OE E] OE E) (Y Yu B : Finset (Pl F))
    (c : ∀ w : Pl F, Fv w → S) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (u : Pl F → OE E) :
    Algebra.adjoin (OE E) (Set.range (heckeDataOfPGL2System S e Y Yu B c ϖ u).s ∪
      (heckeDataOfPGL2System S e Y Yu B c ϖ u).t '' {w | w ∉ (heckeDataOfPGL2System S e Y Yu B c ϖ u).B ∧ cP (E := F) w ≠ w}) = ⊤ := by
  rw [eq_top_iff]
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C a => exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X p w hp =>
    have hx : (X w : MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} S) ∈
        (heckeDataOfPGL2System S e Y Yu B c ϖ u).t '' {w | w ∉ (heckeDataOfPGL2System S e Y Yu B c ϖ u).B ∧ cP (E := F) w ≠ w} := by
      refine ⟨w.1, w.2, ?_⟩
      show (if h : w.1 ∉ B ∧ cP (E := F) w.1 ≠ w.1 then
        (X ⟨w.1, h⟩ : MvPolynomial {w : Pl F | w ∉ B ∧ cP (E := F) w ≠ w} S) else 0) = X w
      exact dif_pos (show w.1 ∉ B ∧ cP (E := F) w.1 ≠ w.1 from w.2)
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inr hx))

theorem tame_inv {F : Fld} [NumberField F] {w : Pl F} {A : Type} [CommRing A] {χ : Fv w → A}
    (h : TameTaylorWilesSystems.IsTameChar w χ) : TameTaylorWilesSystems.IsTameChar w (fun y => χ y⁻¹) := by
  refine ⟨by simp only [inv_one]; exact h.1, fun x y hx hy => ?_, fun x hx => ?_⟩
  · simp only [mul_inv]
    exact h.2.1 _ _ (by rw [map_inv₀, hx, inv_one]) (by rw [map_inv₀, hy, inv_one])
  · have hx1 : Valued.v x = 1 := by
      have h2 : Valued.v ((x - 1) + 1) = Valued.v (1 : Fv w) :=
        Valuation.map_add_eq_of_lt_right _ (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at h2
    have hx0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx1; exact zero_ne_one hx1
    apply h.2.2
    have e : x⁻¹ - 1 = -((x - 1) * x⁻¹) := by rw [sub_mul, mul_inv_cancel₀ hx0, one_mul, neg_sub]
    rw [e, Valuation.map_neg, map_mul, map_inv₀, hx1, inv_one, mul_one]
    exact hx

theorem heckeData_admissible {F : Fld} [NumberField F] [IsCMField F] (S : Type) [CommRing S] [Algebra (OE E) S]
    (e : S →ₐ[OE E] OE E) (Y Yu B : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → S) (ϖ : ∀ w : Pl F, (Fv w)ˣ)
    (u : Pl F → OE E) (fd : FiniteDimensional ℚ_[l] E) (s1 : Yu ⊆ Y) (s2 : Y ⊆ B)
    (s3 : UnitaryTraceFormula.ovP F l ⊆ (B : Set (Pl F))) (cB : ∀ w ∈ B, cP (E := F) w ∈ B)
    (cY : ∀ w ∈ Y, cP (E := F) w ∈ Y ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l)
    (hq : ∀ w ∈ Y, qw w ≡ 1 [MOD l]) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (ht : ∀ w ∈ Y, TameTaylorWilesSystems.IsTameChar w (c w))
    (hun : ∀ w, IsUnit (u w)) (h1 : ∀ w ∈ Y, ∀ y, Valued.v y = 1 → rs E (e (c w y)) = 1) :
    (heckeDataOfPGL2System S e Y Yu B c ϖ u).Ok where
  fd := fd
  sub := ⟨s1, s2, s3⟩
  cj := ⟨cB, cY⟩
  q := hq
  unif := hu
  tame w i := by
    show TameTaylorWilesSystems.IsTameChar w ((if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1) i)
    by_cases hw : w ∈ Y
    · rw [if_pos hw]
      fin_cases i
      · exact ht w hw
      · exact tame_inv (ht w hw)
    · rw [if_neg hw]
      exact ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩
  det w y hy := by
    show (if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1) 0 y *
      (if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1) 1 y = 1
    by_cases hw : w ∈ Y
    · rw [if_pos hw]
      show c w y * c w y⁻¹ = 1
      have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
      rw [← (ht w hw).2.1 _ _ hy (by rw [map_inv₀, hy, inv_one]), mul_inv_cancel₀ y0, (ht w hw).1]
    · rw [if_neg hw]
      exact mul_one 1
  gen := heckeData_generated S e Y Yu B c ϖ u
  un := hun
  one w i y hy := by
    show rs E (e ((if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1) i y)) = 1
    by_cases hw : w ∈ Y
    · rw [if_pos hw]
      fin_cases i
      · exact h1 w hw y hy
      · exact h1 w hw y⁻¹ (by rw [map_inv₀, hy, inv_one])
    · rw [if_neg hw]
      show rs E (e 1) = 1
      rw [map_one, map_one]

theorem cyc_le {n k : ℕ} (hk : 0 < k) : Gal (cyc (n ^ k)) ≤ Gal (cyc n) := fun g hg =>
  AutomorphyLiftingStatement.mem_Gal_cyc.2 fun z hz => AutomorphyLiftingStatement.mem_Gal_cyc.1 hg z (by
    rw [← Nat.sub_add_cancel hk, pow_succ', pow_mul, hz, one_pow])

theorem q_mod {F : Fld} [NumberField F] {n : ℕ} [Fact n.Prime] {w : Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P)
    (hnP : (n : Zb) ∉ P) (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal (cyc n)) : Ideal.absNorm w.asIdeal ≡ 1 [MOD n] := by
  have : P.IsMaximal := o.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have h1 := AutomorphyLiftingStatement.modCyclotomicCharacter_frob o.1 hnP hφ
  rw [AutomorphyLiftingStatement.modCyclotomicCharacter_one (hloc (WeilDeligneTheory.frob_loc hφ)), Units.val_one, o.2, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply] at h1
  exact (ZMod.natCast_eq_natCast_iff _ 1 n).1 (by rw [Nat.cast_one]; exact h1.symm)
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
