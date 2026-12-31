import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.FrobeniusStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.GaloisFromLocalComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.EnormousImageCommutator
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

set_option linter.unusedSectionVars false
noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}
variable {F : Fld} [NumberField F] [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (Pl F)}
  {ρb : Rep 2 (kl l)} {Q : DerivedPatching.TaylorWilesData F E q}

theorem liesOver_conjugatePlace {w : Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) :
    TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
  have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs.1 hs.2
  rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this

theorem w'_eq {I : Set (Pl F)} (hok : Q.Ok I ρb N) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (i : Fin q) :
    Q.w' i = cP (E := F) (Q.w i) := DerivedPatching.PlaceRepresentatives₂.place_eq_of_over₂ (hok.ov' i s hs) (liesOver_conjugatePlace (hok.ov i) hs)

theorem conjugatePlace_conjugatePlace₂ (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem D_c (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) {w : Pl F} (hw : w ∈ D) :
    cP (E := F) w ∈ D := by
  obtain ⟨P, hP, o⟩ := (hu w).1 hw
  exact (hu _).2 ⟨_, lv.inv P hP s hs.1, liesOver_conjugatePlace o hs⟩

theorem mem_Lw' {w : Pl F} : w ∈ DerivedPatching.PlaceRepresentatives₂.Lw l F ↔ (l : 𝓞 F) ∈ w.asIdeal := by
  rw [DerivedPatching.PlaceRepresentatives₂.Lw, Set.Finite.mem_toFinset]; rfl

theorem conj_place_of_mem_Bb (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) {I : Set (Pl F)} (hok : Q.Ok I ρb N) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s)
    {w : Pl F} (hw : w ∈ TaylorWilesBadPlaces l F B D Q) : cP (E := F) w ∈ TaylorWilesBadPlaces l F B D Q := by
  simp only [TaylorWilesBadPlaces, DerivedPatching.TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with (((hD | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hL) | hB
  · exact Or.inl (Or.inl (Or.inl (Or.inl (D_c lv hu hs hD))))
  · exact Or.inl (Or.inl (Or.inr ⟨i, w'_eq hok hs i⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, by rw [w'_eq hok hs i, conjugatePlace_conjugatePlace₂]⟩)))
  · exact Or.inl (Or.inr (mem_Lw'.2 ((UnitarySimilitudeShimura.E.nat_mem_cPl w l).2 (mem_Lw'.1 hL))))
  · obtain ⟨p, hp, pp, hw'⟩ := mem_places_over_primes_iff.1 hB
    exact Or.inr (mem_places_over_primes_iff.2 ⟨p, hp, pp, (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 hw'⟩)

theorem conj_place_of_mem_comparisonPlaces {w : Pl F} (hw : w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U) : cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l := by
  obtain ⟨P, o⟩ := QuaternionJacquetLanglands.UnitaryDatumLevels.exists_prime_over_place₃ w
  have c := hw P o
  exact ⟨(QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 c.2.2.2, fun h => c.2.2.1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o l).2 h)⟩

theorem conj_place_level_property (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ρb N) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s)
    {w : Pl F} (hw : w ∈ Q.lev D) : cP (E := F) w ∈ Q.lev D ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l := by
  simp only [DerivedPatching.TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw ⊢
  rcases hw with (hD | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · obtain ⟨P, hP, o⟩ := (hu w).1 hD
    exact ⟨Or.inl (Or.inl (D_c lv hu hs hD)), (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 (lv.spl P hP),
      fun h => lv.ne P hP ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o l).2 h)⟩
  · exact ⟨Or.inr ⟨i, w'_eq hok hs i⟩, conj_place_of_mem_comparisonPlaces (hok.mem i).1⟩
  · exact ⟨Or.inl (Or.inr ⟨i, by rw [w'_eq hok hs i, conjugatePlace_conjugatePlace₂]⟩), conj_place_of_mem_comparisonPlaces (hok.mem i).2⟩

theorem loc_smul {P : Ideal Zb} {n : ℕ} (h : AutomorphyLiftingStatement.loc F P ≤ Gal (cyc n)) (g : G)
    (hg : ∀ x ∈ Gal F, g⁻¹ * x * g ∈ Gal F) : AutomorphyLiftingStatement.loc F (g • P) ≤ Gal (cyc n) := by
  rintro x ⟨hxD, hxF⟩
  have h1 : g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc F P := ⟨MulAction.mem_stabilizer_iff.2 (by
    rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hxD, inv_smul_smul]), hg x hxF⟩
  have h2 := h h1
  refine AutomorphyLiftingStatement.mem_Gal_cyc.2 fun z hz => ?_
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    AutomorphyLiftingStatement.mem_Gal_cyc.1 h2 _ (by rw [← map_pow, hz, map_one])]
  exact g.apply_symm_apply z

theorem conj_F (bs : ModularityOverCMFields.IsAdmissibleCMField F) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) : ∀ x ∈ Gal F, s⁻¹ * x * s ∈ Gal F := fun x hx => by
  simpa using RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_mem bs.1.1 (inv_mem hs.1) (fun e => hs.2 (by simpa using inv_mem e)) hx

theorem loc_w' (bs : ModularityOverCMFields.IsAdmissibleCMField F) {I : Set (Pl F)} (hok : Q.Ok I ρb N) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (i : Fin q) :
    AutomorphyLiftingStatement.loc F (s • Q.P i) ≤ Gal (cyc l) :=
  loc_smul ((hok.cyc i).trans (cyc_le (by omega))) s (conj_F bs hs)

theorem q_lev (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ρb N)
    {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) {w : Pl F} (hw : w ∈ Q.lev D) : qw w ≡ 1 [MOD l] := by
  simp only [DerivedPatching.TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
  rcases hw with (hD | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · obtain ⟨P, hP, o⟩ := (hu w).1 hD
    exact q_mod o (lv.ne P hP) ((lv.q P hP).trans (cyc_le two_pos))
  · exact q_mod (hok.ov i) ((hok.mem i).1 _ (hok.ov i)).2.2.1 ((hok.cyc i).trans (cyc_le (by omega)))
  · have o := hok.ov' i s hs
    exact q_mod o ((hok.mem i).2 _ o).2.2.1 (loc_w' bs hok hs i)
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

set_option linter.unusedSectionVars false
noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}
variable {F : Fld} [NumberField F] [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (Pl F)}
  {ρb : Rep 2 (kl l)} {Q : DerivedPatching.TaylorWilesData F E q}

theorem charP_kl' (E : Cf l) : CharP (kl l) l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (rs E)]
  exact LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one)

theorem rs_eq_one_of_pow_eq_one {z : OE E} (hz : z ^ l = 1) : rs E z = 1 := by
  have := charP_kl' E
  have h : (rs E z - 1) ^ l = 0 := by
    rw [sub_pow_char, ← map_pow, hz, map_one, one_pow, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h)

theorem det_eq {K : Type} [Field K] {M : Matrix (Fin 2) (Fin 2) K} {a b : K}
    (h : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) : M.det = a * b := by
  rw [Matrix.det_eq_sign_charpoly_coeff, h, Polynomial.coeff_zero_eq_eval_zero]
  simp

theorem unit_of_reg {P : Ideal Zb} (hP : P.IsMaximal) {α β : OE E} (h : DerivedPatching.Rgl F ρb P α β) : IsUnit α := by
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have hd := det_eq (h.2 φ hφ)
  have hr : rs E α ≠ 0 := fun h0 => (Matrix.isUnits_det_units (ρb φ⁻¹)).ne_zero (by rw [hd, h0, zero_mul])
  exact LocalLiftingRing.unit_iff.2 fun h' => hr (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.2 h')

def uQ (Q : DerivedPatching.TaylorWilesData F E q) {I : Set (Pl F)} (a : I → OE E) (w : Pl F) : OE E :=
  if h : w ∈ I ∧ w ∈ TaylorWilesPlaces₆ Q then a ⟨w, h.1⟩ else 1

theorem uQ_apply_w_eq_alpha {I : Set (Pl F)} {a : I → OE E} {cU c} (hok : Q.Ok I ρb N) (hch : Q.Ch N D I ρb cU c a) (i : Fin q) :
    uQ Q a (Q.w i) = Q.α i := by
  rw [uQ, dif_pos ⟨(hok.mem i).1, mem_taylorWilesPlaces_iff.2 ⟨i, Or.inl rfl⟩⟩]
  exact (hch.eig ⟨Q.w i, (hok.mem i).1⟩ i).1 rfl

theorem uQ_apply_conj_w_eq_conj_alpha {I : Set (Pl F)} {a : I → OE E} {cU c} (hok : Q.Ok I ρb N) (hch : Q.Ch N D I ρb cU c a) (i : Fin q) :
    uQ Q a (Q.w' i) = Q.α' i := by
  rw [uQ, dif_pos ⟨(hok.mem i).2, mem_taylorWilesPlaces_iff.2 ⟨i, Or.inr rfl⟩⟩]
  exact (hch.eig ⟨Q.w' i, (hok.mem i).2⟩ i).2 rfl

theorem isUnit_uQ {I : Set (Pl F)} {a : I → OE E} {cU c} (hok : Q.Ok I ρb N) (hch : Q.Ch N D I ρb cU c a)
    {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (w : Pl F) : IsUnit (uQ Q a w) := by
  by_cases h : w ∈ TaylorWilesPlaces₆ Q
  · obtain ⟨i, e | e⟩ := mem_taylorWilesPlaces_iff.1 h <;> subst e
    · rw [uQ_apply_w_eq_alpha hok hch]; exact unit_of_reg (hok.ov i).1 (hok.reg i)
    · rw [uQ_apply_conj_w_eq_conj_alpha hok hch]; exact unit_of_reg (hok.ov' i s hs).1 (hok.reg' i s hs)
  · rw [uQ, dif_neg fun h' => h h'.2]; exact isUnit_one

theorem a_cond {I : Set (Pl F)} {a : I → OE E} {cU c} (hch : Q.Ch N D I ρb cU c a) (w : I) :
    if w.1 ∈ TaylorWilesPlaces₆ Q then a w = uQ Q a w.1 else DerivedPatching.Trc ρb w.1 (a w) := by
  by_cases hy : w.1 ∈ TaylorWilesPlaces₆ Q
  · rw [if_pos hy, uQ, dif_pos ⟨w.2, hy⟩]
  · rw [if_neg hy]
    exact hch.tr w ⟨w.2, fun i => ⟨fun e => hy (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inl e.symm⟩),
      fun e => hy (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inr e.symm⟩)⟩⟩

theorem aug_single (g : Fin q → ZMod (l ^ N)) : PolarisedDeformation.aug E q N (AddMonoidAlgebra.single g 1) = 1 := by
  simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_single]

theorem aug_alg' (o : OE E) : PolarisedDeformation.aug E q N (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o) = o := by
  rw [AlgHom.commutes]; rfl

theorem one_lev {I : Set (Pl F)} {a : I → OE E} {cU c} (hch : Q.Ch N D I ρb cU c a) {w : Pl F} (hw : w ∈ Q.lev D)
    (y : Fv w) (hy : Valued.v y = 1) : rs E (PolarisedDeformation.aug E q N (c w y)) = 1 := by
  simp only [DerivedPatching.TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
  rcases hw with (hD | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · rw [hch.atU w hD y, aug_alg']; exact rs_eq_one_of_pow_eq_one (hch.ord w hD y hy)
  · obtain ⟨n, hn⟩ := hch.atQ i y
    rw [hn, aug_single, map_one]
  · rw [hch.atC i y, map_one, map_one]

theorem hkOf_heckeData_spec (fd : FiniteDimensional ℚ_[l] E) (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D)
    {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ : ∀ w : Pl F, (Fv w)ˣ} {cU} {a : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → OE E}
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) ρb N) (htm : DerivedPatching.Tm (Q.lev D) c ϖ) (hch : Q.Ch N D _ ρb cU c a) :
    (heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E q N) (PolarisedDeformation.aug E q N) (Q.lev D) (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) c ϖ (uQ Q a)).Ok := by
  obtain ⟨s, hs⟩ := DerivedPatching.TaylorWilesLevel.exists_conjugation_of_base_field bs
  refine heckeData_admissible _ _ _ _ _ c ϖ _ fd taylorWilesPlaces_subset_level lev_sub (fun w hw => ?_) (fun w hw => conj_place_of_mem_Bb lv hu hok hs hw)
    (fun w hw => conj_place_level_property lv hu hok hs hw) (fun w hw => q_lev bs lv hu hok hs hw) htm.2 htm.1
    (isUnit_uQ hok hch hs) (fun w hw y hy => one_lev hch hw y hy)
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_Lw'.2 hw))
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

set_option linter.unusedSectionVars false
noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}
variable {F : Fld} [NumberField F] [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (Pl F)}
  {Q : DerivedPatching.TaylorWilesData F E q}

theorem red_unram {R : Rep 2 (Ol l)} {P : Ideal Zb} (h : Unram F P R) : Unram F P (red R) := fun g hg => by
  show Matrix.GeneralLinearGroup.map _ (R g) = 1
  rw [h g hg, map_one]

theorem det_one {ρb : Rep 2 (kl l)} (hres : Res F E ρb) {P : Ideal Zb} (hP : P.IsMaximal)
    (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal (cyc l)) {φ : G} (hφ : IsFrob F P φ) : (ρb φ⁻¹).val.det = 1 := by
  have := hP
  have h2 := hres.det φ⁻¹ (inv_mem hφ.1)
  rwa [DerivedPatching.AdjointCohomologySL2.residue_cyclotomic_character_eq_one (inv_mem (hloc (WeilDeligneTheory.frob_loc hφ))), one_mul] at h2

theorem residue_mul_eq_one_and_sq_ne_one_of_regular {ρb : Rep 2 (kl l)} (hres : Res F E ρb) {P : Ideal Zb} (hP : P.IsMaximal)
    (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal (cyc l)) {α β : OE E} (h : DerivedPatching.Rgl F ρb P α β) :
    rs E α * rs E β = 1 ∧ rs E α ^ 2 ≠ 1 := by
  have := hP
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have h1 : rs E α * rs E β = 1 := by rw [← det_eq (h.2 φ hφ), det_one hres hP hloc hφ]
  refine ⟨h1, fun h2 => h.1 ?_⟩
  have h0 : rs E α ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h0 (by rw [h1, ← sq, h2])

abbrev TaylorWilesHeckeData (B : Finset ℕ) (D : Finset (Pl F)) (Q : DerivedPatching.TaylorWilesData F E q) (N : ℕ) (c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N)
    (ϖ : ∀ w : Pl F, (Fv w)ˣ) {I : Set (Pl F)} (a : I → OE E) : PGL2HeckeData F E :=
  heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E q N) (PolarisedDeformation.aug E q N) (Q.lev D) (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) c ϖ (uQ Q a)

section
variable {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ : ∀ w : Pl F, (Fv w)ˣ} {I : Set (Pl F)} {a : I → OE E}

theorem d0 {w : Pl F} (hw : w ∈ Q.lev D) (y : Fv w) : (TaylorWilesHeckeData B D Q N c ϖ a).d w 0 y = c w y := by
  show (if w ∈ Q.lev D then ![c w, fun y => c w y⁻¹] else 1) 0 y = c w y
  rw [if_pos hw]; rfl

theorem d1 {w : Pl F} (hw : w ∈ Q.lev D) (y : Fv w) : (TaylorWilesHeckeData B D Q N c ϖ a).d w 1 y = c w y⁻¹ := by
  show (if w ∈ Q.lev D then ![c w, fun y => c w y⁻¹] else 1) 1 y = c w y⁻¹
  rw [if_pos hw]; rfl

theorem tw_place {R : Rep 2 (Ol l)} (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R)) {w : Pl F} (hw : w ∈ DerivedPatching.HeckePolynomialComparisonPlaces l F B U)
    (hy : w ∈ TaylorWilesPlaces₆ Q) {P₀ : Ideal Zb} (o₀ : TameTaylorWilesSystems.Ov w P₀) (hloc : AutomorphyLiftingStatement.loc F P₀ ≤ Gal (cyc l)) {α β : OE E}
    (hr : DerivedPatching.Rgl F (red R) P₀ α β) (hu : uQ Q a w = α) : TWp (TaylorWilesHeckeData B D Q N c ϖ a) (red R) w := by
  have e : (TaylorWilesHeckeData B D Q N c ϖ a).u w = α := hu
  refine ⟨hy, by rw [e]; exact (residue_mul_eq_one_and_sq_ne_one_of_regular hres o₀.1 hloc hr).2, fun P φ o hφ => ?_⟩
  have unr : Unram F P (red R) :=
    red_unram (htg.unr P o.1 (hw P o).2.1 (hw P o).2.2.1)
  refine ⟨unr, ?_⟩
  have := o₀.1
  obtain ⟨φ₀, hφ₀⟩ := WeilDeligneTheory.ex_frob F P₀
  rw [← frobeniusCharpolyIndependent_holds l F (red R) w P₀ P φ₀ φ hres.ovr.1 o₀ o unr hφ₀ hφ, hr.2 φ₀ hφ₀, e]
  simp [Polynomial.IsRoot]

theorem tw_w {R : Rep 2 (Ol l)} {cU} {a : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → OE E} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a) (i : Fin q) :
    TWp (TaylorWilesHeckeData B D Q N c ϖ a) (red R) (Q.w i) :=
  tw_place htg hres (hok.mem i).1 (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inl rfl⟩) (hok.ov i)
    ((hok.cyc i).trans (cyc_le (by omega))) (hok.reg i) (uQ_apply_w_eq_alpha hok hch i)

theorem tw_w' {R : Rep 2 (Ol l)} {cU} {a : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → OE E} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a) {s : G}
    (hs : ModularityOverCMFields.InducesComplexConjugation F s) (i : Fin q) : TWp (TaylorWilesHeckeData B D Q N c ϖ a) (red R) (Q.w' i) :=
  tw_place htg hres (hok.mem i).2 (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inr rfl⟩) (hok.ov' i s hs) (loc_w' bs hok hs i)
    (hok.reg' i s hs) (uQ_apply_conj_w_eq_conj_alpha hok hch i)

theorem ev_alg {A : CompleteNoetherianLocalAlgebra E} (ev : (TaylorWilesHeckeData B D Q N c ϖ a).T₀ →ₐ[OE E] A.R) (o : OE E) :
    ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) o)) = algebraMap (OE E) A.R o :=
  (ev.comp (TaylorWilesHeckeData B D Q N c ϖ a).s).commutes o

theorem unr_w' {R : Rep 2 (Ol l)} {cU} {a : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → OE E} (bs : ModularityOverCMFields.IsAdmissibleCMField F) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a)
    {A : CompleteNoetherianLocalAlgebra E} {ev : (TaylorWilesHeckeData B D Q N c ϖ a).T₀ →ₐ[OE E] A.R} {ρ : Rep 2 A.R} (ht : MatchesHeckeType (TaylorWilesHeckeData B D Q N c ϖ a) (red R) A ev ρ)
    {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) (i : Fin q) {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov (Q.w' i) P) : Unram F P ρ := by
  have hY : Q.w' i ∈ Q.lev D := taylorWilesPlaces_subset_level (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inr rfl⟩)
  have t1 := tw_w' (D := D) (c := c) (ϖ := ϖ) bs htg hres hok hch hs i
  have t2 : TWp (TaylorWilesHeckeData B D Q N c ϖ a) (red R) (cP (E := F) (Q.w' i)) := by
    rw [w'_eq hok hs i, conjugatePlace_conjugatePlace₂]; exact tw_w bs htg hres hok hch i
  have := o.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  obtain ⟨β, hβ⟩ := (isUnit_uQ hok hch hs (Q.w' i)).exists_right_inv
  obtain ⟨e, -, -, -, hi, -⟩ := ht.tw (Q.w' i) t1 t2 P φ β o hφ hβ
  intro g hg
  apply Units.ext
  have h1 := hi g hg
  have one : ∀ y, ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w' i) y)) = 1 := fun y => by
    rw [hch.atC i y]; exact map_one (ev.comp (TaylorWilesHeckeData B D Q N c ϖ a).s)
  simp only [d0 hY, d1 hY, one, one_smul] at h1
  rw [h1, add_sub_cancel]
  rfl
end
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

set_option linter.unusedSectionVars false
noncomputable section
namespace LocalGlobalTorsion.T.HeckeDataPlaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}
variable {F : Fld} [NumberField F] [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (Pl F)}
  {Q : DerivedPatching.TaylorWilesData F E q} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ : ∀ w : Pl F, (Fv w)ˣ}
  {R : Rep 2 (Ol l)} {cU : ∀ w : Pl F, Fv w → OE E} {a : DerivedPatching.HeckePolynomialComparisonPlaces l F B U → OE E}
  {A : CompleteNoetherianLocalAlgebra E} {ev : (TaylorWilesHeckeData B D Q N c ϖ a).T₀ →ₐ[OE E] A.R} {ρ : Rep 2 A.R}

theorem unram_of_typ (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a)
    (ht : MatchesHeckeType (TaylorWilesHeckeData B D Q N c ϖ a) (red R) A ev ρ) (P : Ideal Zb) (hP : P.IsMaximal) (hU : P ∉ U)
    (hl : (l : Zb) ∉ P) (hS : ∀ i, ¬ Same F (Q.P i) P) : Unram F P ρ := by
  obtain ⟨s, hs⟩ := DerivedPatching.TaylorWilesLevel.exists_conjugation_of_base_field bs
  obtain ⟨w, o⟩ := DerivedPatching.PlaceRepresentatives₂.exists_place_under₅ (F := F) hP
  by_cases hY : w ∈ Q.lev D
  · simp only [DerivedPatching.TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hY
    rcases hY with (hD | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · obtain ⟨P₁, h₁, o₁⟩ := (hu w).1 hD
      obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o₁ o
      exact (hU (lv.inv _ h₁ g (CharactersWithLocalConditions.Gal_anti inf_le_left hg))).elim
    · exact (hS i (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver (hok.ov i) o)).elim
    · exact unr_w' bs htg hres hok hch ht hs i o
  · exact ht.unr w hY (fun h => hl ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o l).2 h)) P o

theorem ihc_of_typ (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) (htg : ModularityOverCMFields.IsLiftingTarget F U R)
    (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a)
    (ht : MatchesHeckeType (TaylorWilesHeckeData B D Q N c ϖ a) (red R) A ev ρ) (P : Ideal Zb) (hP : P ∈ U) (w : Pl F) (o : TameTaylorWilesSystems.Ov w P) :
    Ihc F P ρ (fun g => algebraMap _ _ (cU w (TameTaylorWilesSystems.rc w P g))) fun g => algebraMap _ _ (cU w (TameTaylorWilesSystems.rc w P g)⁻¹) := by
  obtain ⟨s, hs⟩ := DerivedPatching.TaylorWilesLevel.exists_conjugation_of_base_field bs
  have hD : w ∈ D := (hu w).2 ⟨P, hP, o⟩
  have hY : w ∈ Q.lev D := by simp [DerivedPatching.TaylorWilesData.lev, hD]
  have hall : ∀ v ∈ D, ∀ P', TameTaylorWilesSystems.Ov v P' → P' ∈ U := fun v hv P' o' => by
    obtain ⟨P₁, h₁, o₁⟩ := (hu v).1 hv
    obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o₁ o'
    exact lv.inv _ h₁ g (CharactersWithLocalConditions.Gal_anti inf_le_left hg)
  have triv : ∀ P', TameTaylorWilesSystems.Ov w P' ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P' → ∀ g ∈ AutomorphyLiftingStatement.loc F P', red R g = 1 := fun P' h g hg =>
    htg.triv P' (h.elim (hall w hD P') (hall _ (D_c lv hu hs hD) P')) g hg
  obtain ⟨n, np, n50, nl, hn⟩ := lv.aux
  have hq : ∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n] := by
    have : Fact n.Prime := ⟨np⟩
    exact ⟨n, np, nl, by omega, q_mod o (hn P hP).1 (hn P hP).2⟩
  have h := ht.ih w hY triv hq P o
  intro g hg
  have h1 := h g hg
  have e0 : ∀ y, ev ((TaylorWilesHeckeData B D Q N c ϖ a).s ((TaylorWilesHeckeData B D Q N c ϖ a).d w 0 y)) = algebraMap _ _ (cU w y) := fun y => by
    rw [d0 hY, hch.atU w hD y]; exact ev_alg ev _
  have e1 : ∀ y, ev ((TaylorWilesHeckeData B D Q N c ϖ a).s ((TaylorWilesHeckeData B D Q N c ϖ a).d w 1 y)) = algebraMap _ _ (cU w y⁻¹) := fun y => by
    rw [d1 hY, hch.atU w hD y⁻¹]; exact ev_alg ev _
  simp only [e0, e1] at h1
  exact h1

theorem taylorWilesCondition_of_typ (bs : ModularityOverCMFields.IsAdmissibleCMField F) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a)
    (ht : MatchesHeckeType (TaylorWilesHeckeData B D Q N c ϖ a) (red R) A ev ρ) (i : Fin q) (φ : G) (hφ : IsFrob F (Q.P i) φ) :
    TaylorWilesSplitCondition F (Q.P i) φ⁻¹ (Q.α i) (Q.β i) A ρ
      (fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g))))
      (fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)⁻¹))) := by
  obtain ⟨s, hs⟩ := DerivedPatching.TaylorWilesLevel.exists_conjugation_of_base_field bs
  have hY : Q.w i ∈ Q.lev D := taylorWilesPlaces_subset_level (mem_taylorWilesPlaces_iff.2 ⟨i, Or.inl rfl⟩)
  have t1 := tw_w (D := D) (c := c) (ϖ := ϖ) bs htg hres hok hch i
  have t2 : TWp (TaylorWilesHeckeData B D Q N c ϖ a) (red R) (cP (E := F) (Q.w i)) := by
    rw [← w'_eq hok hs i]; exact tw_w' bs htg hres hok hch hs i
  obtain ⟨β, hβ⟩ := (isUnit_uQ hok hch hs (Q.w i)).exists_right_inv
  have tc := ht.tw (Q.w i) t1 t2 (Q.P i) φ β (hok.ov i) hφ hβ
  have hu' : (TaylorWilesHeckeData B D Q N c ϖ a).u (Q.w i) = Q.α i := uQ_apply_w_eq_alpha hok hch i
  have hr := (residue_mul_eq_one_and_sq_ne_one_of_regular hres (hok.ov i).1 ((hok.cyc i).trans (cyc_le (by omega))) (hok.reg i)).1
  have hrs : rs E β = rs E (Q.β i) := by
    have h1 : rs E (Q.α i) * rs E β = 1 := by
      rw [← map_mul, ← uQ_apply_w_eq_alpha hok hch i, hβ, map_one]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hr) (h1.trans hr.symm)
  rw [hu'] at tc
  have tc' := taylorWilesConditionModMaximal_holds l E F (Q.P i) φ⁻¹ (Q.α i) β (Q.β i) A ρ _ _ hrs tc
  have f0 : (fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s ((TaylorWilesHeckeData B D Q N c ϖ a).d (Q.w i) 0 (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)))) =
      fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g))) :=
    funext fun g => by rw [d0 hY]
  have f1 : (fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s ((TaylorWilesHeckeData B D Q N c ϖ a).d (Q.w i) 1 (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)))) =
      fun g => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) g)⁻¹)) :=
    funext fun g => by rw [d1 hY]
  rw [f0, f1] at tc'
  exact tc'

theorem typ_of_typ_Dq (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hu : DerivedPatching.IsPlacesUnder U D) (htg : ModularityOverCMFields.IsLiftingTarget F U R) (hres : Res F E (red R))
    (hok : Q.Ok (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) N) (hch : Q.Ch N D (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (red R) cU c a)
    (ht : MatchesHeckeType (TaylorWilesHeckeData B D Q N c ϖ a) (red R) A ev ρ) :
    DerivedPatching.IsLiftOfLevelType F U (red R) Q cU A ρ (fun i y => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) y))) where
  lift := ht.lift
  det := ht.det
  unr := unram_of_typ bs lv hu htg hres hok hch ht
  fl := ht.fl
  ih := ihc_of_typ bs lv hu htg hch ht
  tw := taylorWilesCondition_of_typ bs htg hres hok hch ht
end LocalGlobalTorsion.T.HeckeDataPlaces
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T
open HeckeDataPlaces

theorem th2_of_main2_of_degreeShiftingUniform (hm : Main2) (hds : DegreeShiftingUniform) (hres : ModularityOverCMFields.ResOf) : DerivedPatching.LocalGlobalTorsionTheorem := by
  obtain ⟨C₁, hm⟩ := hm
  obtain ⟨C₀, hds⟩ := hds
  obtain ⟨C₂, hres⟩ := hres
  refine ⟨max C₁ (max C₀ C₂), ?_⟩
  intro l _ F _ B U D R bs lrg lv hu htg
  obtain ⟨hcm, -⟩ := PolarisedDeformation.fd_cm F bs.1
  have l1 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (le_max_left C₁ (max C₀ C₂)) lrg
  have l2 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ ((le_max_left C₀ C₂).trans (le_max_right C₁ _)) lrg
  have l3 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ ((le_max_right C₀ C₂).trans (le_max_right C₁ _)) lrg
  obtain ⟨δ, hδ⟩ := hds F
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  refine ⟨2 * δ, ⊥, inferInstance, ?_⟩
  intro E q N m Q cU c ϖ a Y _ fd hov hok htm hch hne
  have res := hres l F E U R bs l3 htg.toTg₀ hov
  have hI := heckePolynomialComparisonPlaces_eq (B := B) hu hok
  have hJ : Q.off (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) = {w : Pl F | w ∉ TaylorWilesBadPlaces l F B D Q ∧ cP (E := F) w ≠ w} := by
    rw [hI]; exact off_eq
  have hk := hkOf_heckeData_spec fd bs lv hu hok htm hch
  obtain ⟨A, ev, ρ, hfin, ht, ev', hC, hX, hann⟩ := core (m := m) (δ := δ) ι (red R) (Q.lev D) (TaylorWilesPlaces₆ Q)
    (TaylorWilesBadPlaces l F B D Q) c ϖ (uQ Q a) (DerivedPatching.HeckePolynomialComparisonPlaces l F B U) (Q.off (DerivedPatching.HeckePolynomialComparisonPlaces l F B U)) a Y hI hJ (fun _ h => h.1)
    (fun a' Z' ha' => hδ l ι E q N m (Q.lev D) (TaylorWilesPlaces₆ Q) (TaylorWilesBadPlaces l F B D Q) c ϖ a' (uQ Q a) Z' (red R) bs res.bs.1 l2 hk ha')
    (fun 𝔞 h => hm l F ι E _ (red R) 𝔞 δ l1 hk res h) (fun w => a_cond hch w) hne
  refine ⟨A, ev', ρ, hfin, ?_, fun w P φ o hφ => ?_, hann⟩
  · have e : (fun i y => ev' (MvPolynomial.C (c (Q.w i) y))) =
        fun i y => ev ((TaylorWilesHeckeData B D Q N c ϖ a).s (c (Q.w i) y)) := funext fun i => funext fun y => hC _
    rw [e]
    exact typ_of_typ_Dq bs lv hu htg res hok hch ht
  · have hw : w.1 ∉ TaylorWilesBadPlaces l F B D Q ∧ cP (E := F) w.1 ≠ w.1 := (Set.ext_iff.1 hJ w.1).1 w.2
    have h := ht.tr w.1 hw.1 hw.2 P φ o hφ
    have e : (TaylorWilesHeckeData B D Q N c ϖ a).t w.1 = MvPolynomial.X ⟨w.1, hw⟩ := dif_pos hw
    rw [e] at h
    rw [hX w hw, h]
end LocalGlobalTorsion.T

namespace LocalGlobalTorsion
theorem th2_of (hm : Main2) (hds : DegreeShiftingUniform) (hres : ModularityOverCMFields.ResOf) (_hsy : DerivedPatching.PGLTwoSystemExists) (_hbc : DerivedPatching.B.BCh) : DerivedPatching.LocalGlobalTorsionTheorem :=
  T.th2_of_main2_of_degreeShiftingUniform hm hds hres
end LocalGlobalTorsion
end
end
