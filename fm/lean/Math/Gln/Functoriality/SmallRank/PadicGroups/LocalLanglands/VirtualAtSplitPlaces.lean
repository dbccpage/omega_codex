import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.QuadraticTwist
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace virtualInductionSum_of_inputs
open pg
variable {k : Fld} [NumberField k]
theorem fam_eul {S S' : Isob k} (u : Unit S) (u' : Unit S') (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).eul v = eulerPolynomial₂ (tens (satI S v) (satI S' v)) := by
  simp only [BaseChangeAndInduction.SupportCharacterSeparation.eul_mu]
  rw [prod_eulerPoly_eq_eulerPoly_sum, ← BaseChangeAndInduction.SupportCharacterSeparation.fam_mu u u' (v := v)]
  simp [BaseChangeAndInduction.SupportCharacterSeparation.MuS]
def pq {S S' : Isob k} (u : Unit S) (u' : Unit S') (F₁ : Multiset (UnitaryHeckeCharacterOver k)) : BaseChangeAndInduction.SupportCharacterSeparation.PairIndex S S' ⊕ F₁.ToType → UnitaryCuspFormPair k :=
  Sum.elim (BaseChangeAndInduction.SupportCharacterSeparation.fam u u') fun j => qe (j : UnitaryHeckeCharacterOver k)
theorem prod_eulerFactor_eq_of_satake_tensor {S S' : Isob k} (u : Unit S) (u' : Unit S') (F₁ F₂ : Multiset (UnitaryHeckeCharacterOver k)) (v : AutomorphicTensorProduct.Pl k) {t₁ t₂ : Multiset ℂ}
    (te₁ : eulerPolynomial₂ t₁ = (F₁.map fun c => (qe c).eul v).prod) (te₂ : eulerPolynomial₂ t₂ = (F₂.map fun c => (qe c).eul v).prod)
    (T : t₂ = tens (satI S v) (satI S' v) + t₁) : ∏ i, (pq u u' F₁ i).eul v = ∏ j : F₂.ToType, (qe (j : UnitaryHeckeCharacterOver k)).eul v := by
  rw [Fintype.prod_sum_type]
  simp only [pq, Sum.elim_inl, Sum.elim_inr]
  rw [fam_eul, prod_toType F₁ fun c => (qe c).eul v, prod_toType F₂ fun c => (qe c).eul v, ← te₁, ← te₂, T, eulerPoly_add₃]
theorem fam_gam (I : In) {S S' : Isob k} (u : Unit S) (u' : Unit S') {v : AutomorphicTensorProduct.Pl k} {χ : Chr (ptV k v)} (hχ : Continuous χ) :
    MeromorphicEq (isobaricTwistedLocalGamma S S' v χ) fun s => ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).gam v χ s :=
  (BaseChangeAndInduction.SupportCharacterSeparation.isobaricGamma_eq_familyGamma I.glob u u' hχ).trans (MeromorphicEq.of_eq fun s => by simp [BaseChangeAndInduction.SupportCharacterSeparation.ShiftedGammaProduct])
theorem prod_gam_pq {S S' : Isob k} (u : Unit S) (u' : Unit S') (F₁ : Multiset (UnitaryHeckeCharacterOver k)) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (s : ℂ) :
    ∏ i, (pq u u' F₁ i).gam v χ s = (∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).gam v χ s) * ∏ j : F₁.ToType, (qe (j : UnitaryHeckeCharacterOver k)).gam v χ s := by
  rw [Fintype.prod_sum_type]
  rfl
theorem eventually_prod_eulerFactor_eq (I : In) (h3 : InducedEulerFactors) {S S' : Isob k} {F F' Fg F₁ F₂ : Multiset (UnitaryHeckeCharacterOver k)} (u : Unit S) (u' : Unit S')
    (R : Real S fun P => RR F P - RR F' P) (R' : Real S' (RR Fg)) (e₁ : ∀ P, P.IsMaximal → RR F₁ P = RR F' P * RR Fg P)
    (e₂ : ∀ P, P.IsMaximal → RR F₂ P = RR F P * RR Fg P) :
    ∀ᶠ v in cofinite, ∏ i, (pq u u' F₁ i).eul v = ∏ j : F₂.ToType, (qe (j : UnitaryHeckeCharacterOver k)).eul v := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  obtain ⟨B₀, hB₀⟩ := ex_t I h3 F₁
  obtain ⟨B₁, hB₁⟩ := ex_t I h3 F₂
  refine ev_of_off (B := B ∪ B' ∪ B₀ ∪ B₁) fun P hP o => ?_
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B' P := fun p m => o p (by simp [m])
  have o3 : Off B₀ P := fun p m => o p (by simp [m])
  have o4 : Off B₁ P := fun p m => o p (by simp [m])
  obtain ⟨t₁, te₁, tg₁⟩ := hB₀ P hP o3
  obtain ⟨t₂, te₂, tg₂⟩ := hB₁ P hP o4
  have tr : ∀ m : ℕ, (t₂.map (· ^ m)).sum =
      ((tens (satI S (PolarisedDeformation.pt k P hP).v) (satI S' (PolarisedDeformation.pt k P hP).v) + t₁).map (· ^ m)).sum := fun m => by
    have := hP
    obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg k P (-(m : ℤ))
    have gW : (g : G) ∈ (PolarisedDeformation.pt k P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt k P hP) g).2 ⟨_, hg⟩
    have dg : deg k P g = -(m : ℤ) := LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt k P hP) g _ hg
    have a₁ := tg₁ g gW
    have a₂ := tg₂ g gW
    have b : RR F P g - RR F' P g = ((satI S (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum := hB P hP o1 g gW
    have b' := hB' P hP o2 g gW
    rw [e₁ P hP, Pi.mul_apply, dg] at a₁
    rw [e₂ P hP, Pi.mul_apply, dg] at a₂
    rw [dg] at b
    rw [dg] at b'
    simp only [neg_neg, zpow_natCast] at a₁ a₂ b b'
    rw [Multiset.map_add, Multiset.sum_add, tens_psum, ← b, ← b', ← a₁, ← a₂]
    ring
  have T := AutomorphicRepresentationsGL.psum_inj tr
  exact prod_eulerFactor_eq_of_satake_tensor u u' F₁ F₂ _ te₁ te₂ T
section
variable {P : Ideal Zb} {hP : P.IsMaximal}
theorem gam_F (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (F : Multiset (UnitaryHeckeCharacterOver k)) : ∃ L : ℂ, L ≠ 0 ∧ ∀ μ : Chr (PolarisedDeformation.pt k P hP), Continuous μ →
    MeromorphicEq (fun s => ∏ j : F.ToType, (qe (j : UnitaryHeckeCharacterOver k)).gam (PolarisedDeformation.pt k P hP).v μ s)
      fun s => L * gD (PolarisedDeformation.pt k P hP) (psi _) (RR F P * chQ _ μ) s := by
  choose l l0 hl using fun d : UnitaryHeckeCharacterOver k => h2 k d P hP
  refine ⟨(F.map l).prod, Multiset.prod_ne_zero fun z => ?_, fun μ hμ => ?_⟩
  · obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 z
    exact l0 d hd
  have e2 : MeromorphicEq (fun s => (F.map fun d => (qe d).gam (PolarisedDeformation.pt k P hP).v μ s).prod)
      fun s => (F.map fun d => l d * gD (PolarisedDeformation.pt k P hP) (psi _) (d.R P * chQ _ μ) s).prod :=
    MeromorphicEq.mprod _ fun d _ => (MeromorphicEq.of_eq fun s => gam_qe_eq_prod d _ μ s).trans (hl d μ hμ)
  refine (MeromorphicEq.of_eq fun s => prod_toType F fun d => (qe d).gam (PolarisedDeformation.pt k P hP).v μ s).trans (e2.trans (MeromorphicEq.of_eq fun s => ?_))
  rw [gD_RR_mul_eq_prod A B h1 F hμ, Multiset.prod_map_mul]
theorem deligneGamma_inducedCharSum_mul_proportional (I : In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (h3 : InducedEulerFactors) {S S' : Isob k} {F F' Fg F₁ F₂ : Multiset (UnitaryHeckeCharacterOver k)}
    (u : Unit S) (u' : Unit S') (R : Real S fun P => RR F P - RR F' P) (R' : Real S' (RR Fg))
    (e₁ : ∀ P, P.IsMaximal → RR F₁ P = RR F' P * RR Fg P) (e₂ : ∀ P, P.IsMaximal → RR F₂ P = RR F P * RR Fg P) :
    ∃ (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ ∀ μ : Chr (PolarisedDeformation.pt k P hP), Continuous μ →
      MeromorphicEq (fun s => a * (multisetGammaFactor ((sP S P hP).map (tw μ)) (sP S' P hP) (psi _) s * gD (PolarisedDeformation.pt k P hP) (psi _) (RR F' P * RR Fg P * chQ _ μ) s))
        fun s => b * gD (PolarisedDeformation.pt k P hP) (psi _) (RR F P * RR Fg P * chQ _ μ) s := by
  obtain ⟨c, c0, -, c2, -⟩ := I.gammaComparisonOverExtensions₂ k (BaseChangeAndInduction.SupportCharacterSeparation.PairIndex S S' ⊕ F₁.ToType) F₂.ToType (pq u u' F₁) (fun j => qe (j : UnitaryHeckeCharacterOver k))
    (eventually_prod_eulerFactor_eq I h3 u u' R R' e₁ e₂)
  obtain ⟨L₁, l₁, g₁⟩ := gam_F (P := P) (hP := hP) A B h1 h2 F₁
  obtain ⟨L₂, l₂, g₂⟩ := gam_F (P := P) (hP := hP) A B h1 h2 F₂
  refine ⟨L₁, c (PolarisedDeformation.pt k P hP).v * L₂, l₁, mul_ne_zero (c0 _) l₂, fun μ hμ => ?_⟩
  have e := c2 (PolarisedDeformation.pt k P hP).v μ hμ
  have a1 : MeromorphicEq (isobaricTwistedLocalGamma S S' (PolarisedDeformation.pt k P hP).v μ) fun s => ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).gam (PolarisedDeformation.pt k P hP).v μ s :=
    fam_gam I u u' hμ
  have a2 : MeromorphicEq (fun s => ∏ i, (pq u u' F₁ i).gam (PolarisedDeformation.pt k P hP).v μ s) fun s => isobaricTwistedLocalGamma S S' (PolarisedDeformation.pt k P hP).v μ s *
      (L₁ * gD (PolarisedDeformation.pt k P hP) (psi _) (RR F₁ P * chQ _ μ) s) :=
    (MeromorphicEq.of_eq fun s => prod_gam_pq u u' F₁ _ μ s).trans (a1.symm.mul (g₁ μ hμ))
  have a3 := a2.symm.trans (e.trans ((MeromorphicEq.rfl (f := fun _ => c (PolarisedDeformation.pt k P hP).v)).mul (g₂ μ hμ)))
  rw [e₁ P hP, e₂ P hP] at a3
  refine (MeromorphicEq.of_eq fun s => ?_).trans (a3.trans (MeromorphicEq.of_eq fun s => ?_))
  · rw [gamma_localSupport_twist_eq_gamma_isobaric]
    ring
  · ring
end
end virtualInductionSum_of_inputs
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace virtualInductionSum_of_inputs
open pg
theorem spl (I : AutomorphicTensorProduct.In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (h3 : InducedEulerFactors) (h4 : InducedCharClosure) (Z : SupercuspidalCorrespondenceExists) (RS : RecS) (RI : SpanMemReciprocityFamily)
    (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K)
    {k : Fld} [NumberField k] [IsCMField k] (bk : AutomorphicTensorProduct.Base k) {S : Isob k} {F F' : Multiset (UnitaryHeckeCharacterOver k)}
    (R : Real S fun P => RR F P - RR F' P) (P : Ideal Zb) (hP : P.IsMaximal) (sp : PolarisedDeformation.Spl k P) :
    wI (PolarisedDeformation.pt k P hP) S + RR F' P = RR F P := by
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have gp : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have pre := hPr k P hP
  have spn := hS k P hP (hF k bk) sp
  have tot := hT k P hP bk sp
  have wS : wI (PolarisedDeformation.pt k P hP) S = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP S P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob RS (PolarisedDeformation.pt k P hP) S
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  refine eq_of_pair A pre spn (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) (ic_dg_RR A h1 F P hP) ?_
  rintro _ ⟨Sg, Fg, Rg, rfl⟩ μ kμ
  obtain ⟨F₁, e₁⟩ := ex_mul h4 F' Fg
  obtain ⟨F₂, e₂⟩ := ex_mul h4 F Fg
  obtain ⟨a, b, a0, b0, e⟩ := deligneGamma_inducedCharSum_mul_proportional (P := P) (hP := hP) I A B h1 h2 h3 R.1 Rg.1 R Rg e₁ e₂
  have rg : RR Fg P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP Sg P hP) := (RI Z _ _ _ pre spn tot _ (Sp.base _ ⟨Sg, Fg, Rg, rfl⟩)).2
  have cS := cus_sP_holds S P hP
  have cg := cus_sP_holds Sg P hP
  have gm : ∀ z, multisetGammaFactor ((sP S P hP).map (tw μ)) (sP Sg P hP) (psi _) z =
      gD (PolarisedDeformation.pt k P hP) (psi _) (wI (PolarisedDeformation.pt k P hP) S * RR Fg P * chQ _ μ) z := fun z => by
    rw [continuous_galois_character_reciprocity.gmM A B Z hs gp (cS.tw kμ) cg, continuous_galois_character_reciprocity.W_tw Z hs cS kμ, ← wS, ← rg]
    congr 1
    ring
  have ig := ic_dg_RR A h1 Fg P hP
  have i0 := isCharacter_chQ A kμ
  have i1 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A iw ig) i0
  have i2 := isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F' P hP) ig) i0
  refine virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional A B gp (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (isWeilChar_add_dim_add A iw (ic_dg_RR A h1 F' P hP)) ig) i0)
    (isWeilChar_mul_dim_mul A (isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F P hP) ig) i0) a0 b0 ((MeromorphicEq.of_eq fun z => ?_).trans (e μ kμ))
  rw [gm, add_mul, add_mul, iso.deligneGamma_add B gp i1 i2]
  rfl
theorem res_id {x y : Pt} {θ : G → ℂ} (hW : x.W = y.W) (h : ∀ g ∉ x.W, θ g = 0) : restrictConjCharacter y.W 1 θ = θ := funext fun g => by
  by_cases m : g ∈ y.W
  · simp [restrictConjCharacter, subgroupExtendByZero₃, m]
  · rw [h g (hW ▸ m)]
    simp [restrictConjCharacter, subgroupExtendByZero₃, m]
theorem restrictChar_sub (H : Subgroup G) (θ θ' : G → ℂ) : restrictConjCharacter H 1 (θ - θ') = restrictConjCharacter H 1 θ - restrictConjCharacter H 1 θ' := funext fun g => by
  by_cases m : g ∈ H <;> simp [restrictConjCharacter, subgroupExtendByZero₃, m]
end virtualInductionSum_of_inputs
open virtualInductionSum_of_inputs pg in
theorem virtualInductionSum_of_inputs (I : AutomorphicTensorProduct.In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (h3 : InducedEulerFactors) (h4 : InducedCharClosure) (hR : MackeyRestriction) (Z : SupercuspidalCorrespondenceExists) (RS : RecS) (RI : SpanMemReciprocityFamily)
    (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hFl : PolarisedDeformation.K.Fl) (E : ExT) : VirtualInductionSum := by
  have hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K := fun K _ _ b => hFl.2.2.2.2.2.2.1 K b
  intro k _ _ bk S F F' R P hP
  by_cases sp : PolarisedDeformation.Spl k P
  · exact spl I A B h1 h2 h3 h4 Z RS RI hPr hS hT hF bk R P hP sp
  have gal : GalOver k k := ⟨le_rfl, fun g hg x hx => (Gal k).mul_mem ((Gal k).mul_mem hg hx) ((Gal k).inv_mem hg)⟩
  obtain ⟨k', _, _, s, σ, ξ, C, ok, -, hB, -⟩ := AutomorphicTensorProduct.fl.quad k k {(PolarisedDeformation.pt k P hP).v} ∅ bk.1 inferInstance gal
  obtain ⟨s1, s2⟩ := hB _ (Finset.mem_singleton_self _)
  have e' : und C.le (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v := PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le
  have sp' : PolarisedDeformation.Spl k' P := (PolarisedDeformation.ke.spl_iff k' P hP).2 (s2 _ e')
  have bk' : AutomorphicTensorProduct.Base k' := by
    obtain ⟨-, E₀, a, l, ⟨m, z, c1, c2, c3⟩, r⟩ := bk
    exact ⟨ok.1, E₀, a, l.trans C.le, ⟨m, z, c1, C.le c2, c3⟩, r⟩
  have dl : AutomorphyLiftingStatement.loc k P ≤ Gal k' := by simpa using (PolarisedDeformation.ke.splitIn_iff k k' P hP C.le).1 s1 1 (one_mem _)
  have eD : (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt k' P hP).D :=
    le_antisymm (fun g hg => ⟨hg.1, dl hg⟩) fun g hg => ⟨hg.1, Gal_anti C.le hg.2⟩
  obtain ⟨eW, -⟩ := ga.congr (y := PolarisedDeformation.pt k P hP) (y' := PolarisedDeformation.pt k' P hP) rfl eD
  obtain ⟨S', a, b, -⟩ := I.bc k k' 2 s σ ξ C Nat.prime_two bk.1 ok.1 S R.1
  have ex : IsExactAtSplitPlaces C.le S S' := ((I.locS k k' 2 s σ ξ C Nat.prime_two bk.1 ok.1 S S' R.1 a).2 b).1
  obtain ⟨G₁, g₁⟩ := tg.res_F hR C.le F
  obtain ⟨G₂, g₂⟩ := tg.res_F hR C.le F'
  have R' : Real S' fun P => RR G₁ P - RR G₂ P := realises_restrict_of_weakBaseChange C.le b a R fun P hP => by
    rw [g₁ P hP, g₂ P hP, restrictChar_sub]
  have m := spl I A B h1 h2 h3 h4 Z RS RI hPr hS hT hF bk' R' P hP sp'
  have f : ∀ F : Multiset (UnitaryHeckeCharacterOver k), RR F P = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (RR F P) := fun F =>
    (res_id eW ((A (PolarisedDeformation.pt k P hP) _ 0 _ 0).1 (ic_dg_RR A h1 F P hP)).2.1).symm
  rw [E (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨C.le, rfl⟩ S S' eD ex, g₁ P hP, g₂ P hP, ← f, ← f] at m
  exact m
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace virtualInductionSum_of_inputs
open pg
section
variable {k : Fld} [NumberField k] {n : ℕ}
open scoped Matrix.Norms.Operator in
theorem open_L {ρ : Gal k →* Mat n ℂ} (h : Continuous ρ) : ∃ L : Fld, FiniteDimensional ℚ L ∧ k ≤ L ∧ IsGaloisOverRat₂ L ∧
    ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1 := by
  have c : ContinuousOn (subgroupExtendByZero₃ ρ) (Gal k) := continuousOn_iff_continuous_domRestrict.2 (by
    convert h using 1; funext g; exact subgroupExtendByZero_coe _ g)
  obtain ⟨M, a, b, nm, d⟩ := exists_small c (s := Metric.closedBall 1 (1 / 2)) (by
    rw [show subgroupExtendByZero₃ ρ 1 = 1 from (subgroupExtendByZero_coe _ (1 : Gal k)).trans (map_one ρ)]
    exact Metric.closedBall_mem_nhds _ (by norm_num)) k
  refine ⟨M, a, b, nm, fun g hg => AutomorphicRepresentationsGL.ArtinLocalParameters₂.nss fun j => ?_⟩
  have := d _ (g ^ j).2 (pow_mem hg j)
  rwa [subgroupExtendByZero_coe, map_pow, mem_closedBall_iff_norm] at this
theorem brF (ρ : Gal k →* Mat n ℂ) {L : Fld} [FiniteDimensional ℚ L] (hL : k ≤ L) (nm : IsGaloisOverRat₂ L)
    (t : ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (E : I → Fld) (_ : ∀ i, FiniteDimensional ℚ (E i)) (le : ∀ i, k ≤ E i)
      (χ : ∀ i, Gal (E i) →* ℂˣ) (ψ : ∀ i, (Gal (E i)).subgroupOf (Gal k) →* ℂˣ),
      (∀ i (g : Gal (E i)), (g : G) ∈ Gal L → χ i g = 1) ∧
      (∀ i (g : Gal k) (h : (g : G) ∈ Gal (E i)), ψ i ⟨g, h⟩ = χ i ⟨g, h⟩) ∧
      ∀ g : Gal k, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar _ (ψ i) g = (ρ g).trace := by
  let N := (Gal L).subgroupOf (Gal k)
  have : N.Normal := ⟨fun a ha g => nm g a ha⟩
  have := finiteIndex_gal_of_finiteDimensional L
  have : N.FiniteIndex := inferInstance
  have : Finite (Gal k ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let ρ' : Gal k ⧸ N →* Mat n ℂ := QuotientGroup.lift N ρ fun g hg => t g hg
  obtain ⟨I, hI, m, H, χ, hsum⟩ := WeilDeligneTheory.brauer (Gal k ⧸ N) n ρ'
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : Gal k, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff (N := N) g
  choose E fd l1 l2 hE using fun i => _root_.ClassFieldsTheory.A.ex_E hL π k1 (H i)
  let p : ∀ i, Gal (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (Gal_anti (l1 i)))).codRestrict _ fun g => (hE i _).1 g.2
  let ψ : ∀ i, (Gal (E i)).subgroupOf (Gal k) →* ℂˣ := fun i =>
    (χ i).comp ((π.comp (Subgroup.subtype _)).codRestrict _ fun g => (hE i _).1 g.2)
  refine ⟨I, hI, m, E, fd, l1, fun i => (χ i).comp (p i), ψ, fun i g hg => ?_, fun i g h => rfl, fun g => ?_⟩
  · have : p i g = 1 := Subtype.ext ((k1 ⟨g, Gal_anti (l1 i) g.2⟩).2 hg)
    simp [this]
  · refine Eq.trans ?_ (hsum (π g))
    exact Finset.sum_congr rfl fun i _ => congrArg _
      (SymmetricPowerDeduction.GlobalParameters₂.indChar_comap π hπ (H i) _ (fun g => hE i g) (χ i) (ψ i) (fun _ _ => rfl) g)
theorem ex_h {E L : Fld} [NumberField E] [FiniteDimensional ℚ L] (χ : Gal E →* ℂˣ) (h : ∀ g : Gal E, (g : G) ∈ Gal L → χ g = 1) :
    ∃ (η : Hecke E) (_ : UH η), Continuous χ ∧ IsArt χ η := by
  have hc := cont_fin (k := E) (χ := χ) inferInstance h
  obtain ⟨η, a⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  obtain ⟨r, r0, hr⟩ := finOrd (k := E) (χ := χ) inferInstance h
  refine ⟨η, (Hecke.unitary_iff _).1 (η.unitary_of ((pow_eq_one_iff_of_nonneg (norm_nonneg _) r0.ne').1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, a.pow hc r hr]; simp))), hc, a⟩
theorem reciprocityChar_loc_eq_artinChar {E : Fld} [NumberField E] {χ : Gal E →* ℂˣ} {η : Hecke E} (hc : Continuous χ) (a : IsArt χ η) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (w : G) (hw : w ∈ (PolarisedDeformation.pt E Q hQ).W) (hg : w ∈ Gal E) : chQ (PolarisedDeformation.pt E Q hQ) (η.loc _) w = χ ⟨w, hg⟩ := by
  rw [chQ, subgroupExtendByZero_of_mem₂ _ hw]
  show (((η.loc (PolarisedDeformation.pt E Q hQ).v) (weilReciprocityMap (PolarisedDeformation.pt E Q hQ) ⟨w, hw⟩) : ℂˣ) : ℂ) = _
  rw [η.loc_apply, a]
  exact congrArg Units.val (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc (PolarisedDeformation.pt E Q hQ).v Q hQ (PolarisedDeformation.pt E Q hQ).ov ⟨w, hw⟩ ⟨w, hg⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _))
theorem R_eq_indChar (c : UnitaryHeckeCharacterOver k) {χ : Gal c.K →* ℂˣ} (hc : Continuous χ) (a : IsArt χ c.χ) (ψ : (Gal c.K).subgroupOf (Gal k) →* ℂˣ)
    (hψ : ∀ (g : Gal k) (h : (g : G) ∈ Gal c.K), ψ ⟨g, h⟩ = χ ⟨g, h⟩) {P : Ideal Zb} (hP : P.IsMaximal) {g : G}
    (hg : g ∈ WW k P) (gk : g ∈ Gal k) : c.R P g = SymmetricPowerDeduction.indChar _ ψ ⟨g, gk⟩ := by
  rw [UnitaryHeckeCharacterOver.R, SymmetricPowerDeduction.indChar]
  refine finsum_congr fun t => ?_
  have hQ : ((t.out : G)⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
  have e1 : (t.out : G) • ((t.out : G)⁻¹ • P) = P := smul_inv_smul _ _
  have wk : (t.out : G)⁻¹ * g * (t.out : G) ∈ (PolarisedDeformation.pt k _ hQ).W :=
    (weil.conj (PolarisedDeformation.pt k _ hQ) (t.out : G) g t.out.2).1.1 (by
      show g ∈ WW k ((t.out : G) • ((t.out : G)⁻¹ • P))
      rw [e1]; exact hg)
  have sub := (weil.sub (PolarisedDeformation.pt k _ hQ) (PolarisedDeformation.pt c.K _ hQ) ⟨c.le, rfl⟩).1
  rw [ml.hq_eq c.χ hQ]
  by_cases h : t.out⁻¹ * (⟨g, gk⟩ : Gal k) * t.out ∈ (Gal c.K).subgroupOf (Gal k)
  · rw [dif_pos h]
    have h' : (t.out : G)⁻¹ * g * (t.out : G) ∈ Gal c.K := h
    rw [reciprocityChar_loc_eq_artinChar hc a hQ _ (sub ▸ ⟨wk, h'⟩) h', hψ _ h']
    rfl
  · rw [dif_neg h]
    refine subgroupExtendByZero_of_not_mem _ fun m => h ?_
    exact (sub ▸ m : _ ∈ (PolarisedDeformation.pt k _ hQ).W ⊓ Gal c.K).2
end
end virtualInductionSum_of_inputs
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace virtualInductionSum_of_inputs
open pg
section
variable {k : Fld} [NumberField k] {n : ℕ}
theorem inducedCharSum_add (F F' : Multiset (UnitaryHeckeCharacterOver k)) (P : Ideal Zb) : RR (F + F') P = RR F P + RR F' P := by simp [RR]
theorem RR_nsmul_singleton (a : ℕ) (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (g : G) : RR (a • ({c} : Multiset (UnitaryHeckeCharacterOver k))) P g = (a : ℂ) * c.R P g := by
  induction a with
  | zero => simp [RR]
  | succ a ih => rw [succ_nsmul, inducedCharSum_add, Pi.add_apply, ih]; simp [RR]; ring
theorem RR_sum_nsmul_singleton {I : Type} (s : Finset I) (a : I → ℕ) (c : I → UnitaryHeckeCharacterOver k) (P : Ideal Zb) (g : G) :
    RR (∑ i ∈ s, a i • ({c i} : Multiset (UnitaryHeckeCharacterOver k))) P g = ∑ i ∈ s, (a i : ℂ) * (c i).R P g := by
  induction s using Finset.induction_on with
  | empty => simp [RR]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, inducedCharSum_add, Pi.add_apply, RR_nsmul_singleton, ih]
theorem exists_inducedCharSum_sub_eq_artin (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) {ρ : Gal k →* Mat n ℂ} (h : Continuous ρ) :
    ∃ F F' : Multiset (UnitaryHeckeCharacterOver k), ∀ P hP, RR F P - RR F' P = restrictConjCharacter (PolarisedDeformation.pt k P hP).W 1 (WeilDeligneTheory.ch ρ) := by
  obtain ⟨L, fd, hL, nm, t⟩ := open_L h
  obtain ⟨I, _, m, E, fdE, le, χ, ψ, q1, q2, q3⟩ := brF ρ hL nm t
  haveI nfE : ∀ i, NumberField (E i) := fun i => { to_finiteDimensional := fdE i }
  choose η u cc aa using fun i => ex_h (χ i) (q1 i)
  let c : I → UnitaryHeckeCharacterOver k := fun i => @UnitaryHeckeCharacterOver.mk k (E i) (nfE i) (le i) (η i) (u i)
  refine ⟨∑ i, (m i).toNat • {c i}, ∑ i, (-m i).toNat • {c i}, fun P hP => funext fun g => ?_⟩
  by_cases hg : g ∈ (PolarisedDeformation.pt k P hP).W
  · have gk : g ∈ Gal k := ((weil.le (PolarisedDeformation.pt k P hP)).2 hg).2
    rw [Pi.sub_apply, RR_sum_nsmul_singleton, RR_sum_nsmul_singleton, WeilDeligneTheory.restrictConjCharacter_of_mem hg, ← Finset.sum_sub_distrib]
    simp only [inv_one, one_mul, mul_one]
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, gk⟩).trace from subgroupExtendByZero_of_mem₂ _ gk, ← q3 ⟨g, gk⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, ← R_eq_indChar (c i) (cc i) (aa i) (ψ i) (q2 i) hP hg gk]
    congr 1
    exact_mod_cast Int.toNat_sub_toNat_neg (m i)
  · have z : ∀ F : Multiset (UnitaryHeckeCharacterOver k), RR F P g = 0 := fun F => ((A (PolarisedDeformation.pt k P hP) _ 0 _ 0).1 (ic_dg_RR A h1 F P hP)).2.1 g hg
    rw [Pi.sub_apply, z, z, WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, sub_zero]
theorem bdd_of {ρ : Gal k →* Mat n ℂ} {L : Fld} [FiniteDimensional ℚ L] (t : ∀ g : Gal k, (g : G) ∈ Gal L → ρ g = 1)
    {H : Subgroup G} (l : H ≤ Gal k) : Bdd (ρ.comp (Subgroup.inclusion l)) := by
  have := finiteIndex_gal_of_finiteDimensional L
  have : Finite (Gal k ⧸ (Gal L).subgroupOf (Gal k)) := Subgroup.finite_quotient_of_finiteIndex
  have fin : (Set.range ρ).Finite := (Set.finite_range fun q : Gal k ⧸ (Gal L).subgroupOf (Gal k) => ρ q.out).subset (by
    rintro _ ⟨g, rfl⟩
    refine ⟨(g : Gal k ⧸ (Gal L).subgroupOf (Gal k)), ?_⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul ((Gal L).subgroupOf (Gal k)) g
    show ρ _ = _
    rw [ha, map_mul, t _ a.2, mul_one])
  obtain ⟨C, hC⟩ := ((fin.prod (Set.finite_univ (α := Fin n × Fin n))).image
    fun p : Mat n ℂ × Fin n × Fin n => ‖p.1 p.2.1 p.2.2‖).bddAbove
  exact ⟨C, fun g i j => hC ⟨(ρ ⟨g, l g.2⟩, i, j), ⟨⟨_, rfl⟩, trivial⟩, rfl⟩⟩
end
theorem charParam_snd_eq_zero_of_bounded {x : Pt} {n : ℕ} {θ : G → ℂ} (h : IsSmoothCharacterBounded True x.k x.P n θ) : ∀ a ∈ parameterOfCharacter x θ, a.2 = 0 := fun a m => by
  have e : parameterOfCharacter x θ = ((boundedConstituents x.k x.P θ).map fun c => (c, 0)).map fun c => (c, (0 : ℝ)) := Z_inj weil x (funext fun t => funext fun g => by
    rw [invariant_parameterOfCharacter weil x h t g, invariant_boundedConstituents x h 0 0 t g]
    simp [sg])
  rw [e] at m
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 m
  rfl
theorem isobaricChar_congr_place {k : Fld} [NumberField k] (S : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) (u v : AutomorphicTensorProduct.Pl k) (ho : P.under (𝓞 k) = u.asIdeal)
    (ho' : P.under (𝓞 k) = v.asIdeal) (e : u = v) : wI ⟨k, inferInstance, u, P, hP, ho⟩ S = wI ⟨k, inferInstance, v, P, hP, ho'⟩ S := by
  subst e
  rfl
end virtualInductionSum_of_inputs
open virtualInductionSum_of_inputs pg in
theorem artF_of_exP_uniP (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) (V : VirtualInductionSum) (Z : SupercuspidalCorrespondenceExists) (E : ExP) (U : UnitaryCuspidalParameters) : ArtinFinitePlaces := by
  intro k _ _ bk N ρ S cρ R v
  obtain ⟨F, F', e⟩ := exists_inducedCharSum_sub_eq_artin A h1 cρ
  obtain ⟨uS, B, hB⟩ := R
  have R' : Real S fun P => RR F P - RR F' P := ⟨uS, B, fun P hP o g hg => by
    show (RR F P - RR F' P) g = _
    rw [e P hP]
    exact hB P hP o g hg⟩
  have key := V k bk S F F' R' (ptV k v).P (ptV k v).max
  have w : wI (ptV k v) S = restrictConjCharacter (ptV k v).W 1 (WeilDeligneTheory.ch ρ) := by
    have a : wI (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) S = wI (ptV k v) S :=
      isobaricChar_congr_place S (ptV k v).P (ptV k v).max _ v (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).ov (ptV k v).ov (place_point_of_placePoint v)
    rw [← a, eq_sub_of_add_eq key]
    exact e (ptV k v).P (ptV k v).max
  have Wl : WW k (ptV k v).P ≤ Gal k := fun g hg => ((weil.le (ptV k v)).2 hg).2
  obtain ⟨L, fd, -, -, t⟩ := open_L cρ
  let σ : WW k (ptV k v).P →* Mat N ℂ := ρ.comp (Subgroup.inclusion Wl)
  have sm : Smooth σ := ⟨L, fd, fun g _ hg => t _ hg⟩
  have bd : Bdd σ := bdd_of t Wl
  let Vv : WeilDeligneRep₂ k (ptV k v).P ℂ N := ⟨σ, 0, sm, IsNilpotent.zero, fun w => by simp⟩
  refine ⟨Vv, rfl, fun w g e => ?_, ?_⟩
  · show ρ _ = ρ g
    exact congrArg ρ (Subtype.ext e.symm)
  have s1 : SmP (isobaricParamAtPlace S v) := fun a m => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 m
    exact (U Z k π v (uS π hπ)).1 a ha
  have s2 : SmP (x := ptV k v) Vv.par := fun a m => by
    rw [charParam_snd_eq_zero_of_bounded (x := ptV k v) ⟨σ, sm, fun _ => bd, rfl⟩ a (WeilDeligneTheory.P.par_N0 (x := ptV k v) Vv rfl ▸ m)]
    norm_num
  refine E (ptV k v) _ _ s1 s2 ((recs.paramChar_eq_iff_support_eq _ _).1 ?_)
  rw [WeilDeligneTheory.P.character_par (x := ptV k v) Vv]
  refine w.trans (funext fun g => ?_)
  by_cases hg : g ∈ (ptV k v).W
  · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, Wl hg⟩).trace from subgroupExtendByZero_of_mem₂ _ (Wl hg)]
    exact (subgroupExtendByZero_of_mem₂ (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg]
    exact (subgroupExtendByZero_of_not_mem (fun w : WW k (ptV k v).P => (σ w).trace) hg).symm
end LocalLanglandsCorrespondence
end
end
