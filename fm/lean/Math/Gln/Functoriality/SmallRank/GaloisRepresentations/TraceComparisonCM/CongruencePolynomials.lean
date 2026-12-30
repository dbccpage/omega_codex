import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.AugmentationLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.SphericalHeckePolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.HeckePoint
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.IntegralHeckePolynomial
import Gln.Functoriality.SmallRank.NumberFields.CMFields.ThirdPlaceRootOfUnity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.UnipotentFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.GluingTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SystemExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.W.CongruencePolynomials
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

theorem exists_heckeCoeff_residue_eq_trace_frobenius_inv {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)} {N : Fld} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {ρb : Rep 2 (kl l)}
    (cg : ModularityOverCMFields.U.CgD ι B U N π ρb) {P : Ideal Zb} (hP : P.IsMaximal) (c : ModularityOverCMFields.Cmp l F B U P) (hN : Dec P ≤ Gal N) {φ : G}
    (f : IsFrob F P φ) :
    ∃ o : Ol l, ι (o : Ql l) = -(TotallyRealModularity.hp2 π P hP).coeff 1 ∧ residue (Ol l) o = (ρb φ⁻¹).val.trace := by
  obtain ⟨H, h1, h2⟩ := cg P hP c hN φ f
  refine ⟨-H.coeff 1, ?_, ?_⟩
  · rw [← h1]; simp [coeff_map]
  · have := congrArg (fun p => p.coeff 1) h2
    simp only [coeff_map, Matrix.charpoly_fin_two] at this
    simp [coeff_C] at this
    rw [map_neg, this, neg_neg]

theorem eb_mul_eb_inv_eq_one (φ : G) : ModularityOverCMFields.eb l φ * ModularityOverCMFields.eb l φ⁻¹ = 1 := by
  have h : EllipticTateModule.zO l (EllipticTateModule.ez l φ) * EllipticTateModule.zO l (EllipticTateModule.ez l φ⁻¹) = 1 :=
    Subtype.ext (by
      show eps l φ * eps l φ⁻¹ = 1
      rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel, LocalLiftingRing.B.eps_one])
  rw [ModularityOverCMFields.eb, ModularityOverCMFields.eb, ← map_mul, h, map_one]

theorem det_frob {ρb : Rep 2 (kl l)} (hd : ∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (f : IsFrob F P φ) :
    (ρb φ⁻¹).val.det = ((GaloisComparison.qq F P : ℕ) : kl l) := by
  have h1 := hd _ (inv_mem f.1)
  rw [← ModularityOverCMFields.ResidualFunctionLifts.residualCyclotomic_frobenius hP hl f]
  calc _ = ModularityOverCMFields.eb l φ * (ModularityOverCMFields.eb l φ⁻¹ * (ρb φ⁻¹).val.det) := by rw [← mul_assoc, eb_mul_eb_inv_eq_one, one_mul]
    _ = _ := by rw [h1, mul_one]

theorem cg_of {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {ρb : Rep 2 (kl l)}
    (lev : ModularityOverCMFields.Lev U π) (hd : ∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) {P : Ideal Zb} (hP : P.IsMaximal)
    (c : ModularityOverCMFields.Cmp l F B U P) {φ : G} (f : IsFrob F P φ) (o : Ol l) (h1 : ι (o : Ql l) = -(TotallyRealModularity.hp2 π P hP).coeff 1)
    (h2 : residue (Ol l) o = (ρb φ⁻¹).val.trace) :
    ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = TotallyRealModularity.hp2 π P hP ∧
      H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly := by
  obtain ⟨t, e⟩ := PrimesOverSamePlace.hp2_form π lev.1.2.2 hP (lev.2.1 P hP c.2.1)
  have ht : (X ^ 2 + C t * X + C (GaloisComparison.qq F P : ℂ) : ℂ[X]).coeff 1 = t := by simp [coeff_C]
  rw [e, ht] at h1
  refine ⟨X ^ 2 - C o * X + C ((GaloisComparison.qq F P : ℕ) : Ol l), ?_, ?_⟩
  · rw [e]
    have e1 : ι ((o : Ol l) : Ql l) = -t := h1
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    have e2 : ι.toRingHom (algebraMap (Ol l) (Ql l) o) = -t := e1
    rw [e2]
    simp [sub_eq_add_neg]
  · rw [Matrix.charpoly_fin_two, det_frob hd hP c.2.2.1 f, ← h2]
    simp

theorem tr_of [IsCMField F] {ι : Ql l ≃+* ℂ} (fE : FiniteDimensional ℚ_[l] E) {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)}
    {ab : Pl F → kl l} {𝔞 : Ideal D.T₀} {δ : ℕ} {N₁ N₂ : Fld} (ds : DegreeShiftingUnramified₂ ι D ab 𝔞 δ) (h𝔞 : 𝔞 ≠ ⊤) (ht : TrW)
    (ok : D.Ok) (res : Res F E ρb) (two : Two F N₁ N₂ E ρb) (big : 60 < l)
    (hab : ∀ w ∉ D.B, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → Dec P ≤ Gal N₁ ∨ Dec P ≤ Gal N₂ →
      ab w = (ρb φ⁻¹).val.trace)
    {w : Pl F} (hB : w ∉ D.B) (hc : cP (E := F) w ≠ w) {P : Ideal Zb} {φ : G} (o : TameTaylorWilesSystems.Ov w P) (f : IsFrob F P φ) :
    ab w = (ρb φ⁻¹).val.trace := by
  obtain ⟨w₀, h₀⟩ := LocalGlobalTorsion.T.RepresentationGluing.exists_place_over_prime₃ F l
  obtain ⟨E₁, le₁, f₁, ζ, hζ⟩ := LocalGlobalTorsion.T.RepresentationGluing.zeta53_holds l E fE
  obtain ⟨E', X, I, _, c, le', fE', dj, xc, hin, hp⟩ := ds w₀ h₀ {w} E₁ le₁ f₁
  have : Nonempty I := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h𝔞 (top_le_iff.1 (by simpa [iInf_of_empty, Ideal.top_pow] using hin))
  obtain ⟨i⟩ := this
  obtain ⟨pc, lft⟩ := hp i
  have hz : ∃ ζ' : OE E', IsPrimitiveRoot ζ' 53 := by
    refine ⟨⟨ζ.1, mem_coefficientRing_iff.2 ⟨le' (mem_coefficientRing_iff.1 ζ.2).1, (mem_coefficientRing_iff.1 ζ.2).2⟩⟩, ?_⟩
    exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap (OE E') (Ql l))
      (hζ.map_of_injective (f := algebraMap (OE E₁) (Ql l)) Subtype.val_injective) Subtype.val_injective
  have pw : WeightZeroPiece ι ρb (c i) w₀ X N₁ N₂ :=
    { ok := ok, w0 := h₀, xc := xc, res := res, two := two, fin := pc.fin, alg := pc.alg,
      residueDatum := fun w hw hc P φ o f h => by
        rw [← hab w hw hc P φ o f h]
        exact pc.res w hw hc
      dia := pc.dia, val := pc.val, unr := pc.unr, fd := fE', le := le₁.trans le', ζ := hz, big := big, lft := lft }
  have hX : w ∉ X := fun h => Finset.disjoint_left.1 dj h (Finset.mem_singleton_self w)
  have r1 := ht l ι E E' F D ρb (c i) w₀ X N₁ N₂ pw w (by simp [Finset.mem_union, hX, hB]) hc P φ o f
  have r2 := pc.res w hB hc
  rw [← LocalGlobalTorsion.T.TwistedTraceFamily.isResidue_iff_residueMap_eq.1 r2, LocalGlobalTorsion.T.TwistedTraceFamily.isResidue_iff_residueMap_eq.1 r1]
end DerivedPatching.W.CongruencePolynomials
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1
open UnitaryLift (cP)
open LocalGlobalTorsion LocalGlobalTorsion.T.TameTorsionLemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching.W.CongruencePolynomials
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

theorem ex_a (hf : U.A1f) (hb : U.A1b) (hi : A2i) {ι : Ql l ≃+* ℂ} {B : Finset ℕ} {U : Set (Ideal Zb)}
    {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {ρb : Rep 2 (kl l)} {D : Finset (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} (bs : ModularityOverCMFields.IsAdmissibleCMField F)
    (lrg : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (hom : IsHom (Gal F) ρb) (sm : LocalLiftingRing.Sm (Gal F) ρb) (lev : ModularityOverCMFields.Lev U π)
    (und : IsPlacesUnder U D) (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) :
    ∃ (E : Cf l) (a : HeckePolynomialComparisonPlaces l F B U → OE E), FiniteDimensional ℚ_[l] E ∧ Over E (Gal F) ρb ∧
      (∀ w P (h : TameTaylorWilesSystems.Ov w.1 P), ι (a w : Ql l) = -(TotallyRealModularity.hp2 π P h.1).coeff 1) ∧
      ∃ j, ∀ Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ, PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E)) j) ≠ ⊥ := by
  have hx : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ x : ℂ, ∀ P (h : TameTaylorWilesSystems.Ov w.1 P), x = -(TotallyRealModularity.hp2 π P h.1).coeff 1 := fun w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    exact ⟨_, fun P' o' => by rw [PrimesOverSamePlace.hecke_polynomial_eq_of_over_same_place π o'.1 o.1 o' o]⟩
  choose u hu using hx
  have hke : Hke D π u := fun w P h => by
    rw [if_neg (PrimesOverSamePlace.not_D und w.2), hu w P h, neg_neg]
  obtain ⟨Y'⟩ := pglTwo_system_exists F ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j₀, e₀⟩ := hi F U D _ ϖ Y' π _ bs lv.max (fun P h g hg => lv.inv P h g (CharactersWithLocalConditions.Gal_anti inf_le_left hg)) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := DerivedPatching.U.B.eigensystem_of_pglTwoSystemExists hb pglTwo_system_exists l ι F D _ ϖ Y' _ j₀ bs lrg hϖ e₀
  obtain ⟨E, hle, fE, ovr, -, -⟩ := CoefficientFieldAndPlaceSet.field3 (inferInstance : FiniteDimensional ℚ F) hom sm ∅ E₂ f₂
  have ma : ∀ w, ι.symm (u w) ∈ OE E := fun w => mem_coefficientRing_iff.2 ⟨hle (mem_coefficientRing_iff.1 (i₂ w)).1, (mem_coefficientRing_iff.1 (i₂ w)).2⟩
  let a : HeckePolynomialComparisonPlaces l F B U → OE E := fun w => ⟨_, ma w⟩
  have ea : (fun w => ι (a w : Ql l)) = u := funext fun w => by simp [a]
  refine ⟨E, a, fE, ovr, fun w P h => ?_, j₀, fun Y => ?_⟩
  · rw [congrFun ea w, hu w P h]
  · have occ := (DerivedPatching.U.B.occurrenceTorsionToComplex_of_hypotheses hf hb DerivedPatching.B.complexProFree_holds DerivedPatching.B.cohomology_base_change l E ι F D _ ϖ Y Y' a (fun w => (a w : Ql l)) j₀ fE bs lrg
      (fun w => by simp)).2 (by rw [ea]; exact e₀)
    exact PrimesOverSamePlace.prime_ne₂ occ

theorem operatorPlaces_subset_comparisonPlaces [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} (hd : PolarisedDeformation.Fd F) (und : IsPlacesUnder U D) :
    opI ∅ (badPlacesFinset₂ l F D B) ⊆ HeckePolynomialComparisonPlaces l F B U := by
  rintro w (⟨hB, hc⟩ | hv)
  · intro P o
    refine ⟨fun p hp pp hP => hB ?_, fun hU => hB ?_, fun hl => hB ?_, (spl_iff hd o).2 hc⟩
    · exact mem_badPlacesFinset.2 (Or.inr ⟨p, Finset.mem_insert_of_mem hp, pp, (nat_mem hd p o).1 hP⟩)
    · exact D_sub ((und w).2 ⟨P, hU, o⟩)
    · exact mem_badPlacesFinset.2 (Or.inr ⟨l, Finset.mem_insert_self _ _, Fact.out, (nat_mem hd l o).1 hl⟩)
  · simp at hv

theorem notMem_badPlaces_of_mem_comparisonPlaces [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} (und : IsPlacesUnder U D) {w : TameTaylorWilesSystems.Pl F}
    (hw : w ∈ HeckePolynomialComparisonPlaces l F B U) : w ∉ badPlacesFinset₂ l F D B := fun h => by
  obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
  rcases mem_badPlacesFinset.1 h with h | ⟨p, hp, pp, h⟩
  · exact PrimesOverSamePlace.not_D und hw h
  · rcases Finset.mem_insert.1 hp with e | hp
    · exact (hw P o).2.2.1 ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o l).2 (e ▸ h))
    · exact (hw P o).1 p hp pp ((TameTaylorWilesSystems.UnitaryFormTowers.natCast_mem_iff_of_liesOver o p).2 h)

theorem ann_ne [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    {a : HeckePolynomialComparisonPlaces l F B U → OE E} (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (hI : opI ∅ (badPlacesFinset₂ l F D B) ⊆ HeckePolynomialComparisonPlaces l F B U)
    (Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (Z : PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E 0 0) D 1 (opI ∅ (badPlacesFinset₂ l F D B)) ϖ) (j : ℕ)
    (hprm : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E)) j) ≠ ⊥) :
    primaryCohomologyAnnihilator Z (residualSystemMaximalIdeal (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E) fun w => a (Set.inclusion hI w))
      (PolarisedDeformation.DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1) ≠ ⊤ := by
  obtain ⟨e1, he1⟩ := DerivedPatching.B.cohomology_base_change F (PolarisedDeformation.DiamondGroupRing E 0 0) (OE E) (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E) D 1 1
    (opI ∅ (badPlacesFinset₂ l F D B)) (HeckePolynomialComparisonPlaces l F B U) hI ϖ Z Y (PolarisedDeformation.DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E 0 0) ^ 1)
    (OE E ⧸ maximalIdealExtension₂ E (OE E)) (LocalGlobalTorsion.T.TameTorsionLemmas.trivialGroupRingResidueEquiv 0).toAddEquiv j (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ) (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
    (fun _ _ _ _ => map_one _) (fun s x => LocalGlobalTorsion.T.TameTorsionLemmas.trivialGroupRingResidueEquiv_smul 0 s x)
  refine primaryCohomologyAnnihilator_ne_top Z _ _ j (primaryPart_ne_bot_of_equiv ((rename (Set.inclusion hI)).toRingHom.comp
    (map (PolarisedDeformation.aug E 0 0 : PolarisedDeformation.DiamondGroupRing E 0 0 →+* OE E))) e1 (fun f x => he1 f x) (fun f hf => ?_) hprm)
  simp only [residualSystemMaximalIdeal, RingHom.mem_ker, RingHom.comp_apply, coe_eval₂Hom] at hf ⊢
  simp only [eval₂_rename, Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  convert hf using 2
  exact eval_map _ _ _

theorem heckeData_baseLevel_valid [IsCMField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
    (fE : FiniteDimensional ℚ_[l] E) (hd : PolarisedDeformation.Fd F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (und : IsPlacesUnder U D) (hϖ : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) :
    (heckeDataOfPGL2System (PolarisedDeformation.DiamondGroupRing E 0 0) (PolarisedDeformation.aug E 0 0) D ∅ (badPlacesFinset₂ l F D B) 1 ϖ fun _ => 1).Ok := by
  have h := LocalGlobalTorsion.T.TameTorsionLemmas.heckeData_admissible fE 0 (fun _ _ => 1) ϖ (fun _ => 1) (D := D) (Yu := ∅) (B := badPlacesFinset₂ l F D B)
    ⟨Finset.empty_subset _, D_sub, l_sub⟩
    ⟨fun w hw => cPl_mem_bigB hd lv und hw, fun w hw => ⟨conjugatePlace_mem_of_mem hd lv und hw, ne_D hd lv und hw, notMem_placesOver_of_mem hd lv und hw⟩⟩
    (fun w hw => q_D lv und hw) hϖ (fun w _ => LocalGlobalTorsion.T.TameTorsionLemmas.tame_one _ w) (fun _ _ _ => one_pow _) (fun _ => isUnit_one)
  have e : (fun (w : TameTaylorWilesSystems.Pl F) (y : TameTaylorWilesSystems.Fv w) => algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 0 0) 1) = 1 := by
    funext w y; exact map_one _
  rwa [e] at h
end DerivedPatching.W.CongruencePolynomials

open DerivedPatching.W.CongruencePolynomials in
theorem DerivedPatching.W.congruence_all_places (hf : U.A1f) (hb : U.A1b) (hi : DerivedPatching.A2i) (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) (ht : TrW) (h2 : TwoOf) : ModularityOverCMFields.U.CgAllD := by
  obtain ⟨C₀, hd⟩ := hd
  refine ⟨C₀ + 60, ?_⟩
  intro l _ F N₁ N₂ _ _ ι B U π ρb bs lrg lv hom sm det res n1 n2 dis imA gen lev c1 c2
  obtain ⟨δ, hδ⟩ := hd F
  have l5 := DerivedPatching.U.largeUnramifiedSplitPrime_mono (by omega : 5 ≤ C₀ + 60) lrg
  have l0 := DerivedPatching.U.largeUnramifiedSplitPrime_mono (by omega : C₀ ≤ C₀ + 60) lrg
  have big : 60 < l := by have := lrg.lt; omega
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨E, a, fE, ovr, ha, j, hprm⟩ := ex_a (B := B) (ι := ι) hf hb hi bs l5 lv hom sm lev und hϖ
  have rs₀ := res E fE ovr
  have hI : opI ∅ (badPlacesFinset₂ l F D B) ⊆ HeckePolynomialComparisonPlaces l F B U := operatorPlaces_subset_comparisonPlaces bs.1 und
  obtain ⟨Y⟩ := pglTwo_system_exists F (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨Z⟩ := pglTwo_system_exists F (PolarisedDeformation.DiamondGroupRing E 0 0) D 1 (opI ∅ (badPlacesFinset₂ l F D B)) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have hann := ann_ne hϖ hI Y Z j (hprm Y)
  let ab : TameTaylorWilesSystems.Pl F → kl l := fun w => if h : w ∈ HeckePolynomialComparisonPlaces l F B U then rs E (a ⟨w, h⟩) else 0
  have hab : ∀ w (h : w ∈ HeckePolynomialComparisonPlaces l F B U), ab w = rs E (a ⟨w, h⟩) := fun w h => dif_pos h
  have hOk := heckeData_baseLevel_valid (B := B) fE bs.1 lv und hϖ
  have hDS := hδ l ι E 0 0 1 D ∅ (badPlacesFinset₂ l F D B) 1 ϖ (fun w => a (Set.inclusion hI w)) (fun _ => 1) Z ab bs rs₀.bs.1 l0 hOk
    (fun w => by
      rw [if_neg (by simp), hab w.1 (hI w.2)])
  have two := h2 l E F N₁ N₂ ρb (by omega) rs₀.bs.2.2 hom det n1 n2 dis imA gen
  have val : ∀ (w : HeckePolynomialComparisonPlaces l F B U) P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → Dec P ≤ Gal N₁ ∨ Dec P ≤ Gal N₂ →
      ab w.1 = (ρb φ⁻¹).val.trace := fun w P φ o f h => by
    have := o.1
    have key : ∀ x : Ol l, ι (x : Ql l) = -(TotallyRealModularity.hp2 π P o.1).coeff 1 → residue (Ol l) x = (ρb φ⁻¹).val.trace →
        ab w.1 = (ρb φ⁻¹).val.trace := fun x h1 h3 => by
      have e : (x : Ql l) = a w := ι.injective (h1.trans (ha w P o).symm)
      rw [hab w.1 w.2, ← h3]
      exact congrArg (residue (Ol l)) (Subtype.ext e.symm)
    rcases h with h | h
    · obtain ⟨x, h1, h3⟩ := exists_heckeCoeff_residue_eq_trace_frobenius_inv c1 o.1 (w.2 P o) h f
      exact key x h1 h3
    · obtain ⟨x, h1, h3⟩ := exists_heckeCoeff_residue_eq_trace_frobenius_inv c2 o.1 (w.2 P o) h f
      exact key x h1 h3
  intro P hP c φ f
  have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
  have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o c
  have r := tr_of fE hDS hann ht hOk rs₀ two big
    (fun w hB hc P φ o f h => val ⟨w, hI (Or.inl ⟨hB, hc⟩)⟩ P φ o f h) (notMem_badPlaces_of_mem_comparisonPlaces und hw)
    ((LocalGlobalTorsion.T.TameTorsionLemmas.spl_iff bs.1 o).1 c.2.2.2) o f
  rw [hab _ hw] at r
  exact cg_of lev det hP c f ⟨a ⟨_, hw⟩, (mem_coefficientRing_iff.1 (a ⟨_, hw⟩).2).2⟩ (ha ⟨_, hw⟩ P o) r

end
end
