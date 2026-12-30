import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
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
namespace pg
variable {k k' : Fld} [NumberField k] [NumberField k']
section ic
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}
theorem isWeilChar_add_dim_add (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : IC x (n + n') (θ + θ') :=
  (((A x n n' θ θ').1 h).2.2.2.2.1 h').1
theorem isWeilChar_mul_dim_mul (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : IC x (n * n') (θ * θ') :=
  (((A x n n' θ θ').1 h).2.2.2.2.1 h').2.1
theorem isWeilChar_zero_dim_zero (A : GaloisWeilCharacterProperties) : IC x 0 0 := (A x 0 0 0 0).2.2.1
theorem apply_one_eq_dim_of_isWeilChar (A : GaloisWeilCharacterProperties) (h : IC x n θ) : θ 1 = n := ((A x n 0 θ 0).1 h).1
theorem isCharacter_chQ (A : GaloisWeilCharacterProperties) {μ : Chr x} (c : Continuous μ) : IC x 1 (chQ x μ) :=
  ((A x 1 0 (chQ x μ) 0).2.1 ((A x 0 0 0 0).2.2.2.2.1 μ 1 c).1).2.1
end ic
def dg (F : Multiset (UnitaryHeckeCharacterOver k)) : ℕ := (F.map fun c => k.relfinrank c.K).sum
theorem inducedCharSum_zero (P : Ideal Zb) : RR (0 : Multiset (UnitaryHeckeCharacterOver k)) P = 0 := by simp [RR]
theorem RR_cons_eq_add (c : UnitaryHeckeCharacterOver k) (F : Multiset (UnitaryHeckeCharacterOver k)) (P : Ideal Zb) : RR (c ::ₘ F) P = c.R P + RR F P := by simp [RR]
theorem ic_dg_RR (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) (F : Multiset (UnitaryHeckeCharacterOver k)) (P hP) : IC (PolarisedDeformation.pt k P hP) (dg F) (RR F P) := by
  induction F using Multiset.induction_on with
  | empty => rw [inducedCharSum_zero]; exact isWeilChar_zero_dim_zero A
  | cons c F ih =>
    rw [RR_cons_eq_add, dg, Multiset.map_cons, Multiset.sum_cons]
    exact isWeilChar_add_dim_add A (h1 k c P hP).1 ih
theorem deg1 (P : Ideal Zb) (hP : P.IsMaximal) : deg k P 1 = 0 :=
  deg_one LocalCoefficients.Loc.WeilGroupRankOne.weil (PolarisedDeformation.pt k P hP)
theorem deg_inv {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ (PolarisedDeformation.pt k P hP).W) : deg k P g⁻¹ = -deg k P g :=
  weil_deg_inv₂ LocalCoefficients.Loc.WeilGroupRankOne.weil (PolarisedDeformation.pt k P hP) hg
theorem rank_eq (I : In) (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) {S : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real S (RR F)) : rank S = dg F := by
  obtain ⟨-, B, hB⟩ := R
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, s, o⟩ := ((sph_ev I S).and (LB.PrimesOverFinset₂ k B).eventually_cofinite_notMem).exists
  have o' := LB.not_mem_badPlaces_iff.1 o
  have e := hB _ (ptV k v).max o' 1 (one_mem _)
  rw [place_point_of_placePoint, apply_one_eq_dim_of_isWeilChar A (ic_dg_RR A h1 F _ (ptV k v).max), deg1 _ (ptV k v).max] at e
  simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, card_isobaricSatake_of_spherical I s, nsmul_eq_mul, mul_one] at e
  exact_mod_cast e.symm
theorem localSupport_eq_coe_isobaricSupport (S : Isob k) (P hP) : sP S P hP = (isobaricSupport S (PolarisedDeformation.pt k P hP).v : Multiset (Cl (ptV k (PolarisedDeformation.pt k P hP).v))) := rfl
theorem rk_eq {P hP} (S : Multiset (Cl (PolarisedDeformation.pt k P hP))) : rk (x := PolarisedDeformation.pt k P hP) S = rk (x := ptV k (PolarisedDeformation.pt k P hP).v) S := rfl
theorem cuspidal_eq₂ {P hP} (S : Multiset (Cl (PolarisedDeformation.pt k P hP))) : AllCuspidal (x := PolarisedDeformation.pt k P hP) S = AllCuspidal (x := ptV k (PolarisedDeformation.pt k P hP).v) S := rfl
theorem cus_sP_holds (S : Isob k) (P hP) : AllCuspidal (sP S P hP) := by
  rw [cuspidal_eq₂, localSupport_eq_coe_isobaricSupport]; exact cus_supI_isobaric S _
theorem rank_localSupport (S : Isob k) (P hP) : rk (sP S P hP) = rank S := by
  rw [rk_eq, localSupport_eq_coe_isobaricSupport]; exact rk_isobaricSupport S _
theorem isobaricSupport_singleton_trivial (v : AutomorphicTensorProduct.Pl k) : isobaricSupport {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} v = {ch 1} := by
  rw [isobaricSupport, Multiset.singleton_bind, BaseChangeAndInduction.SupportCharacterSeparation.localComponent_o1_eq_trivial_character]
  exact (cuspidal_charClass continuous_const).supp
theorem isobaricSupport_dual (I : In) (S : Isob k) (v : AutomorphicTensorProduct.Pl k) : isobaricSupport (dualI S) v = (isobaricSupport S v).map mirrorClass := by
  rw [isobaricSupport, isobaricSupport, dualI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, d1, -, d2, -⟩ := I.glob k _ π.f v π.2
  show supp (localComponentClass π.f.dual v) = _
  rw [d2, support_classDual (by rw [d1]; exact π.2)]
theorem ok_of_mem_fam (I : In) (A : GaloisWeilCharacterProperties) (h1 : InducedLocalCharSum) {P hP} {p : SupportCharacterPair (PolarisedDeformation.pt k P hP)} (m : p ∈ Fam k P hP) : Ok p := by
  obtain ⟨S, F, R, rfl⟩ := m
  refine ⟨cus_sP_holds S P hP, ?_⟩
  show IC _ (rk (sP S P hP)) _
  rw [rank_localSupport, rank_eq I A h1 R]
  exact ic_dg_RR A h1 F P hP
theorem fam_one (I : In) (h4 : InducedCharClosure) (P hP) : (({BaseChangeAndInduction.ch 1}, chQ (PolarisedDeformation.pt k P hP) 1) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := by
  obtain ⟨-, ⟨c₁, e⟩, -⟩ := h4 k ⟨k, le_refl k, Hecke.one k, fun _ => norm_one⟩
  refine ⟨{BaseChangeAndInduction.SupportCharacterSeparation.o1 k}, {c₁}, ⟨fun π m => ?_, ∅, fun Q hQ _ g hg => ?_⟩, ?_⟩
  · rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.SupportCharacterSeparation.o1_u
  · have : RR {c₁} Q = c₁.R Q := by simp [RR]
    rw [this, e Q hQ, satake_isobaric_singleton₂]
    show _ = ((sat ((Hecke.one k).cusp.loc _)).map _).sum
    rw [AutomorphicTensorProduct.Ar.sat_one I]
    simp [chQ, subgroupExtendByZero₃, hg]
  · have : RR {c₁} P = c₁.R P := by simp [RR]
    rw [this, e P hP]
    have e1 : sP {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} P hP = ({BaseChangeAndInduction.ch 1} : Multiset (Cl (PolarisedDeformation.pt k P hP))) := (localSupport_eq_coe_isobaricSupport _ P hP).trans (isobaricSupport_singleton_trivial _)
    exact Prod.ext e1.symm rfl
theorem dualChar_multiset_sum {ι : Type*} (t : Multiset ι) (f : ι → G → ℂ) : dv (t.map f).sum = (t.map fun i => dv (f i)).sum := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; rfl
theorem dual_mem (I : In) (h4 : InducedCharClosure) {P hP} {p : SupportCharacterPair (PolarisedDeformation.pt k P hP)} (m : p ∈ Fam k P hP) : duP p ∈ Fam k P hP := by
  obtain ⟨S, F, ⟨u, B, hB⟩, rfl⟩ := m
  choose d hd using fun c : UnitaryHeckeCharacterOver k => (h4 k c).1
  have eR : ∀ Q, RR (F.map d) Q = dv (RR F Q) := fun Q => by
    rw [RR, RR, dualChar_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun c _ => hd c Q)
  obtain ⟨B', hB'⟩ := off_of_ev (sph_ev I S)
  refine ⟨dualI S, F.map d, ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u, B ∪ B', fun Q hQ o g hg => ?_⟩, ?_⟩
  · have s := hB' Q hQ fun p m => o p (Finset.mem_union_right _ m)
    have r := hB Q hQ (fun p m => o p (Finset.mem_union_left _ m)) g⁻¹ (inv_mem hg)
    have e : satI (dualI S) (PolarisedDeformation.pt k Q hQ).v = (satI S (PolarisedDeformation.pt k Q hQ).v).map (·⁻¹) := by
      simp only [satI, dualI, Multiset.bind_map, Multiset.map_bind]
      exact Multiset.bind_congr fun π m => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 (u π m) _ (s π m)).2
    rw [eR, e, Multiset.map_map]
    show RR F Q g⁻¹ = _
    rw [r, deg_inv hQ hg]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp)
  · have e1 : sP (dualI S) P hP = (sP S P hP).map mirrorClass := (localSupport_eq_coe_isobaricSupport _ P hP).trans (isobaricSupport_dual I S _)
    exact Prod.ext e1.symm (eR P).symm
end pg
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
namespace pg
variable {k : Fld} [NumberField k]
def qe (c : UnitaryHeckeCharacterOver k) : UnitaryCuspFormPair k := @UnitaryCuspFormPair.mk k c.K _ c.le (cf c.χ.cusp one_pos) (BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K) ((Hecke.unitary_iff _).2 c.u) BaseChangeAndInduction.SupportCharacterSeparation.o1_u
theorem eul_qe_eq_prod (I : In) (c : UnitaryHeckeCharacterOver k) (v : AutomorphicTensorProduct.Pl k) : (qe c).eul v =
    ∏ w ∈ ov c.le v, Polynomial.expand ℂ (fd c.le w) (eulerPolynomial₂ (sat (c.χ.cusp.loc w))) := by
  refine Finset.prod_congr rfl fun w _ => ?_
  show Polynomial.expand ℂ _ (eulerPolynomial₂ (tens _ (sat ((Hecke.one c.K).cusp.loc w)))) = _
  rw [AutomorphicTensorProduct.Ar.sat_one I, BaseChangeAndInduction.SupportCharacterSeparation.tens_one]
  rfl
theorem gam_qe_eq_prod (c : UnitaryHeckeCharacterOver k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (s : ℂ) : (qe c).gam v χ s =
    ∏ w ∈ ov c.le v, gam (BaseChangeAndInduction.ch (lch c.χ w)) (BaseChangeAndInduction.ch (cN c.le w χ)) (ψv w) s := by
  refine Finset.prod_congr rfl fun w _ => ?_
  show gam (localComponentClass c.χ.cusp w) (tw (cN c.le w χ) (localComponentClass (BaseChangeAndInduction.SupportCharacterSeparation.o1 c.K).f w)) (ψv w) s = _
  rw [BaseChangeAndInduction.SupportCharacterSeparation.tw_o1, AutomorphicTensorProduct.InducedTypeExistence.localComponentClass_hecke]
  rfl
theorem eulerPoly_add₃ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂]
theorem prod_eulerPoly_eq_eulerPoly_sum {ι : Type} (u : Finset ι) (M : ι → Multiset ℂ) : ∏ i ∈ u, eulerPolynomial₂ (M i) = eulerPolynomial₂ (∑ i ∈ u, M i) := by
  induction u using Finset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | insert a u h ih => rw [Finset.prod_insert h, Finset.sum_insert h, eulerPoly_add₃, ih]
theorem tens_psum (s t : Multiset ℂ) (m : ℕ) : ((tens s t).map (· ^ m)).sum = (s.map (· ^ m)).sum * (t.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    have : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
    rw [this, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, add_mul, Multiset.map_map,
      ← Multiset.sum_map_mul_left]
    simp [mul_pow, Multiset.sum_map_mul_left]
theorem ex_t (I : In) (h3 : InducedEulerFactors) (F : Multiset (UnitaryHeckeCharacterOver k)) : ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ,
    eulerPolynomial₂ t = (F.map fun c => (qe c).eul (PolarisedDeformation.pt k P hP).v).prod ∧
    ∀ g ∈ (PolarisedDeformation.pt k P hP).W, RR F P g = (t.map (· ^ (-deg k P g))).sum := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨∅, fun P hP _ => ⟨0, by simp [eulerPolynomial₂], fun g _ => by simp [inducedCharSum_zero]⟩⟩
  | cons c F ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨B', hB'⟩ := h3 k c
    refine ⟨B ∪ B', fun P hP o => ?_⟩
    obtain ⟨t, e, r⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
    obtain ⟨t', -, -, e', r'⟩ := hB' P hP fun p m => o p (Finset.mem_union_right _ m)
    refine ⟨t' + t, ?_, fun g hg => ?_⟩
    · rw [eulerPoly_add₃, e, e', Multiset.map_cons, Multiset.prod_cons, eul_qe_eq_prod I]
    · rw [RR_cons_eq_add, Pi.add_apply, r g hg, r' g hg, Multiset.map_add, Multiset.sum_add]
theorem prod_toType {M : Type*} [CommMonoid M] (F : Multiset (UnitaryHeckeCharacterOver k)) (f : UnitaryHeckeCharacterOver k → M) :
    ∏ j : F.ToType, f j = (F.map f).prod := by
  conv_rhs => rw [← Multiset.map_univ_coe F, Multiset.map_map]
  rfl
theorem eul_side {S S' : Isob k} (u : Unit S) (u' : Unit S') (F : Multiset (UnitaryHeckeCharacterOver k)) (v : AutomorphicTensorProduct.Pl k) {t : Multiset ℂ}
    (te : eulerPolynomial₂ t = (F.map fun c => (qe c).eul v).prod) (T : t = tens (satI S v) (satI S' v)) :
    ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).eul v = ∏ j : F.ToType, (qe (j : UnitaryHeckeCharacterOver k)).eul v := by
  rw [prod_toType F fun c => (qe c).eul v, ← te, T]
  simp only [BaseChangeAndInduction.SupportCharacterSeparation.eul_mu]
  rw [prod_eulerPoly_eq_eulerPoly_sum, ← BaseChangeAndInduction.SupportCharacterSeparation.fam_mu u u' (v := v)]
  simp [BaseChangeAndInduction.SupportCharacterSeparation.MuS]
theorem eul_eq (I : In) (h3 : InducedEulerFactors) {S S' : Isob k} {Θ Θ' : Ideal Zb → G → ℂ} (u : Unit S) (u' : Unit S')
    (R : Real S Θ) (R' : Real S' Θ') (F : Multiset (UnitaryHeckeCharacterOver k)) (e : ∀ P, P.IsMaximal → RR F P = Θ P * Θ' P) :
    ∀ᶠ v in cofinite, ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).eul v = ∏ j : F.ToType, (qe (j : UnitaryHeckeCharacterOver k)).eul v := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  obtain ⟨B₀, hB₀⟩ := ex_t I h3 F
  refine ev_of_off (B := B ∪ B' ∪ B₀) fun P hP o => ?_
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B' P := fun p m => o p (by simp [m])
  have o3 : Off B₀ P := fun p m => o p (by simp [m])
  obtain ⟨t, te, tg⟩ := hB₀ P hP o3
  have tr : ∀ m : ℕ, (t.map (· ^ m)).sum = ((tens (satI S (PolarisedDeformation.pt k P hP).v) (satI S' (PolarisedDeformation.pt k P hP).v)).map (· ^ m)).sum := fun m => by
    have := hP
    obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg k P (-(m : ℤ))
    have gW : (g : G) ∈ (PolarisedDeformation.pt k P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt k P hP) g).2 ⟨_, hg⟩
    have dg : deg k P g = -(m : ℤ) := LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt k P hP) g _ hg
    have a := tg g gW
    rw [e P hP, Pi.mul_apply, hB P hP o1 g gW, hB' P hP o2 g gW, dg] at a
    simp only [neg_neg, zpow_natCast] at a
    rw [tens_psum, a]
  exact eul_side u u' F _ te (AutomorphicRepresentationsGL.psum_inj tr)
section gD
variable {P : Ideal Zb} {hP : P.IsMaximal}
theorem gD_RR_mul_eq_prod (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (F : Multiset (UnitaryHeckeCharacterOver k)) {μ : Chr (PolarisedDeformation.pt k P hP)} (hμ : Continuous μ) :
    gD (PolarisedDeformation.pt k P hP) (psi _) (RR F P * chQ _ μ) = fun s => (F.map fun c => gD (PolarisedDeformation.pt k P hP) (psi _) (c.R P * chQ _ μ) s).prod := by
  have good : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  induction F using Multiset.induction_on with
  | empty =>
    rw [inducedCharSum_zero, zero_mul, (B _ _ 0 0 good (isWeilChar_zero_dim_zero A)).2.1]
    simp
    rfl
  | cons c F ih =>
    have i1 := isWeilChar_mul_dim_mul A (h1 k c P hP).1 (isCharacter_chQ A hμ)
    have i2 := isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F P hP) (isCharacter_chQ A hμ)
    rw [RR_cons_eq_add, add_mul, (B _ _ _ _ good i1).1 _ _ i2, ih]
    funext s
    simp
end gD
theorem gamma_localSupport_twist_eq_gamma_isobaric (S S' : Isob k) (P hP) (μ : Chr (PolarisedDeformation.pt k P hP)) :
    multisetGammaFactor ((sP S P hP).map (tw μ)) (sP S' P hP) (psi _) = isobaricTwistedLocalGamma S S' (PolarisedDeformation.pt k P hP).v μ := by
  have e : isobaricTwistedLocalGamma S S' (PolarisedDeformation.pt k P hP).v μ = multisetGammaFactor (x := ptV k (PolarisedDeformation.pt k P hP).v)
    (Multiset.map (tw (x := ptV k (PolarisedDeformation.pt k P hP).v) μ) (isobaricSupport S (PolarisedDeformation.pt k P hP).v)) (isobaricSupport S' (PolarisedDeformation.pt k P hP).v) (ψv (PolarisedDeformation.pt k P hP).v) := rfl
  refine Eq.trans ?_ e.symm
  have a : multisetGammaFactor (x := PolarisedDeformation.pt k P hP) ((sP S P hP).map (tw μ)) (sP S' P hP) (psi _) = multisetGammaFactor (x := ptV k (PolarisedDeformation.pt k P hP).v)
    ((sP S P hP).map (tw μ)) (sP S' P hP) (psi _) := rfl
  refine a.trans ?_
  have b : Multiset.map (tw (x := ptV k (PolarisedDeformation.pt k P hP).v) μ) (sP S P hP) =
      Multiset.map (tw (x := ptV k (PolarisedDeformation.pt k P hP).v) μ) (isobaricSupport S (PolarisedDeformation.pt k P hP).v) :=
    congrArg (Multiset.map (tw (x := ptV k (PolarisedDeformation.pt k P hP).v) μ)) (localSupport_eq_coe_isobaricSupport S P hP)
  exact congrArg₂ (fun X Y => multisetGammaFactor (x := ptV k (PolarisedDeformation.pt k P hP).v) X Y (ψv (PolarisedDeformation.pt k P hP).v)) b (localSupport_eq_coe_isobaricSupport S' P hP)
theorem gam_side (I : In) {S S' : Isob k} (u : Unit S) (u' : Unit S') (F : Multiset (UnitaryHeckeCharacterOver k)) (v : AutomorphicTensorProduct.Pl k) {χ : Chr (ptV k v)}
    (hχ : Continuous χ) {cv : ℂ} (h : MeromorphicEq (fun s => ∏ i, (BaseChangeAndInduction.SupportCharacterSeparation.fam u u' i).gam v χ s)
      fun s => cv * ∏ j : F.ToType, (qe (j : UnitaryHeckeCharacterOver k)).gam v χ s) :
    MeromorphicEq (isobaricTwistedLocalGamma S S' v χ) fun s => cv * (F.map fun d => (qe d).gam v χ s).prod :=
  (BaseChangeAndInduction.SupportCharacterSeparation.isobaricGamma_eq_familyGamma I.glob u u' hχ).trans ((MeromorphicEq.of_eq fun s => by simp [BaseChangeAndInduction.SupportCharacterSeparation.ShiftedGammaProduct]).trans (h.trans (MeromorphicEq.of_eq fun s => by
    rw [prod_toType F fun d => (qe d).gam v χ s])))
theorem gr (I : In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (h3 : InducedEulerFactors) {S S' : Isob k} {Θ Θ' : Ideal Zb → G → ℂ}
    (u : Unit S) (u' : Unit S') (R : Real S Θ) (R' : Real S' Θ') (F : Multiset (UnitaryHeckeCharacterOver k)) (e : ∀ P, P.IsMaximal → RR F P = Θ P * Θ' P)
    (P hP) : GammaAgreeUpToConstant (x := PolarisedDeformation.pt k P hP) (psi _) (sP S P hP, Θ P) (sP S' P hP, Θ' P) := by
  obtain ⟨c, c0, -, c2, -⟩ := I.gammaComparisonOverExtensions₂ k (BaseChangeAndInduction.SupportCharacterSeparation.PairIndex S S') F.ToType (BaseChangeAndInduction.SupportCharacterSeparation.fam u u') (fun j => qe (j : UnitaryHeckeCharacterOver k)) (eul_eq I h3 u u' R R' F e)
  choose l l0 hl using fun d : UnitaryHeckeCharacterOver k => h2 k d P hP
  refine ⟨c (PolarisedDeformation.pt k P hP).v * (F.map l).prod, mul_ne_zero (c0 _) (Multiset.prod_ne_zero fun z => ?_), fun μ hμ => ?_⟩
  · obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 z
    exact l0 d hd
  have e1 := gam_side I u u' F (PolarisedDeformation.pt k P hP).v (χ := μ) hμ (c2 (PolarisedDeformation.pt k P hP).v μ hμ)
  have e2 : MeromorphicEq (fun s => (F.map fun d => (qe d).gam (PolarisedDeformation.pt k P hP).v μ s).prod)
      fun s => (F.map fun d => l d * gD (PolarisedDeformation.pt k P hP) (psi _) (d.R P * chQ _ μ) s).prod :=
    MeromorphicEq.mprod _ fun d _ => (MeromorphicEq.of_eq fun s => gam_qe_eq_prod d _ μ s).trans (hl d μ hμ)
  show MeromorphicEq (multisetGammaFactor ((sP S P hP).map (tw μ)) (sP S' P hP) (psi _)) fun s => _ * gD _ _ (Θ P * Θ' P * chQ _ μ) s
  rw [gamma_localSupport_twist_eq_gamma_isobaric]
  refine e1.trans ((MeromorphicEq.rfl.mul e2).trans (MeromorphicEq.of_eq fun s => ?_))
  rw [← e P hP, gD_RR_mul_eq_prod A B h1 F hμ, Multiset.prod_map_mul, mul_assoc]
theorem exists_inducedCharSum_eq_induced_mul (h4 : InducedCharClosure) (c : UnitaryHeckeCharacterOver k) (F : Multiset (UnitaryHeckeCharacterOver k)) : ∃ F₄ : Multiset (UnitaryHeckeCharacterOver k), ∀ Q, Q.IsMaximal → RR F₄ Q = c.R Q * RR F Q := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, fun Q _ => by simp [inducedCharSum_zero]⟩
  | cons d F ih =>
    obtain ⟨F₅, h⟩ := ih
    obtain ⟨F₆, h'⟩ := (h4 k c).2.2 d
    refine ⟨F₆ + F₅, fun Q hQ => ?_⟩
    rw [RR_cons_eq_add, mul_add, ← h Q hQ, ← h' Q hQ]
    simp [RR]
theorem ex_mul (h4 : InducedCharClosure) (F₁ F₂ : Multiset (UnitaryHeckeCharacterOver k)) : ∃ F₃ : Multiset (UnitaryHeckeCharacterOver k), ∀ Q, Q.IsMaximal → RR F₃ Q = RR F₁ Q * RR F₂ Q := by
  induction F₁ using Multiset.induction_on with
  | empty => exact ⟨0, fun Q _ => by simp [inducedCharSum_zero]⟩
  | cons c F₁ ih =>
    obtain ⟨F₃, h⟩ := ih
    obtain ⟨F₄, h'⟩ := exists_inducedCharSum_eq_induced_mul h4 c F₂
    refine ⟨F₄ + F₃, fun Q hQ => ?_⟩
    rw [RR_cons_eq_add, add_mul, ← h Q hQ, ← h' Q hQ]
    simp [RR]
end pg
open pg in
theorem preG (I : AutomorphicTensorProduct.In) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h1 : InducedLocalCharSum) (h2 : TateDeligneGammaComparison) (h3 : InducedEulerFactors) (h4 : InducedCharClosure) : GlobalFamilyGammaProperty := fun k _ P hP => by
  refine ⟨WeilDeligneTheory.F.psi_good _, fun p m => ok_of_mem_fam I A h1 m, fun p m => dual_mem I h4 m, fam_one I h4 P hP, ?_⟩
  rintro _ ⟨S, F, R, rfl⟩ _ ⟨S', F', R', rfl⟩
  obtain ⟨F₃, h⟩ := ex_mul h4 F F'
  exact gr I A B h1 h2 h3 R.1 R'.1 R R' F₃ h P hP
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
namespace t3s
theorem pt_self (x : Pt) : PolarisedDeformation.pt x.k x.P x.max = x := by
  obtain ⟨k, fd, ⟨a, ha, hne⟩, P, hP, ov⟩ := x
  change P.under _ = a at ov
  subst ov
  rfl
theorem isobaricChar_eq_sum_bind_support (S : SupercuspidalCorrespondenceExists) (x : Pt) (A : Isob x.k) :
    wI x A = ((A.bind fun π => supp (cl (π.f.loc x.v))).map (wc x)).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  unfold wI parI
  simp only [chP, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => ?_)
  have := recs.paramChar_rec_eq_sum_support S (x := x) (LocalCoefficients.locF_holds x.k π.rk π.f x.v).1.1
  simpa [chP, Cusp.par] using this
theorem localSupport_isobaricChar_mem_reciprocityFamily (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) :
    ((sP A P hP, wI (PolarisedDeformation.pt k P hP) A) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ ReciprocityFamily (PolarisedDeformation.pt k P hP) :=
  ⟨pg.cus_sP_holds A P hP, isobaricChar_eq_sum_bind_support S (PolarisedDeformation.pt k P hP) A⟩
theorem m1_zero' (A : GaloisWeilCharacterProperties) {x : Pt} : m1 x 0 = 0 := (A x 0 0 0 0).2.2.2.1
theorem isIrredWeilChar_dual (A : GaloisWeilCharacterProperties) {x : Pt} {n : ℕ} {θ : G → ℂ} (h : IrC x n θ) : IrC x n (dv θ) := ((A x n 0 θ 0).2.1 h).2.2.1
theorem trivialMult_eq_of_deligneGamma_eq_const_mul (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) {n n' : ℕ} {θ θ' : G → ℂ}
    (h : IC x n θ) (h' : IC x n' θ') {c : ℂ} (c0 : c ≠ 0) (e : MeromorphicEq (gD x ψ θ) fun s => c * gD x ψ θ' s) :
    m1 x θ = m1 x θ' := by
  have b := B x ψ _ _ g h
  have b' := B x ψ _ _ g h'
  have key := eq_of_sub_shift_eq_of_bounded_support b.2.2.2.2.2.1 b'.2.2.2.2.2.1 fun s => by
    have o := e.order s
    rw [iso.order_c B g h' c0 s, b.2.2.2.2.1 s, b'.2.2.2.2.1 s] at o
    exact WithTop.coe_injective o
  have k0 := congrFun key 0
  simpa [BaseChangeAndInduction.nu_zero, iso.mul_trivialChar_of_properties A h, iso.mul_trivialChar_of_properties A h'] using k0
theorem trivialMult_twist_eq_of_span (A : GaloisWeilCharacterProperties) {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} (P : Pre ψ 𝓑) {α β : G → ℂ} {n m : ℕ}
    (hα : IC x n α) (hβ : IC x m β)
    (h : ∀ p ∈ 𝓑, ∀ μ : Chr x, Continuous μ → m1 x (α * (p.2 * chQ x μ)) = m1 x (β * (p.2 * chQ x μ))) :
    ∀ p, Sp 𝓑 p → ∀ μ : Chr x, Continuous μ → m1 x (α * (p.2 * chQ x μ)) = m1 x (β * (p.2 * chQ x μ)) := by
  have ic : ∀ {p : SupportCharacterPair x}, Ok p → ∀ {μ : Chr x}, Continuous μ → ∀ {γ : G → ℂ} {l : ℕ}, IC x l γ → IC x _ (γ * (p.2 * chQ x μ)) :=
    fun hp _ kμ _ _ hγ => iso.isWeilChar_mul_of_properties A hγ (iso.isWeilChar_mul_of_properties A hp.2 (iso.isWeilChar_reciprocityChar A kμ))
  intro p hp
  induction hp with
  | base p m => exact h p m
  | zero => intro μ _; simp [m1_zero' A]
  | add p q hp hq ihp ihq =>
    intro μ kμ
    have e : ∀ γ : G → ℂ, γ * ((p + q).2 * chQ x μ) = γ * (p.2 * chQ x μ) + γ * (q.2 * chQ x μ) := fun γ => by
      simp only [Prod.snd_add]; ring
    rw [e, e, iso.m1_add A (ic (iso.ok_of_sp A P hp) kμ hα) (ic (iso.ok_of_sp A P hq) kμ hα),
      iso.m1_add A (ic (iso.ok_of_sp A P hp) kμ hβ) (ic (iso.ok_of_sp A P hq) kμ hβ), ihp μ kμ, ihq μ kμ]
  | tw p ν kν hp ih =>
    intro μ kμ
    have e : (twP ν p).2 * chQ x μ = p.2 * chQ x (ν * μ) := by
      simp only [twP]; rw [iso.reciprocityChar_mul_of_continuous A μ kν, mul_assoc]
    rw [e]
    exact ih (ν * μ) (kν.mul kμ)
  | canc p q hpq hq hp ihpq ihq =>
    intro μ kμ
    have e : ∀ γ : G → ℂ, γ * ((p + q).2 * chQ x μ) = γ * (p.2 * chQ x μ) + γ * (q.2 * chQ x μ) := fun γ => by
      simp only [Prod.snd_add]; ring
    have a1 := ihpq μ kμ
    rw [e, e, iso.m1_add A (ic hp kμ hα) (ic (iso.ok_of_sp A P hq) kμ hα),
      iso.m1_add A (ic hp kμ hβ) (ic (iso.ok_of_sp A P hq) kμ hβ), ihq μ kμ] at a1
    omega
theorem isCharacter_sum₂ (A : GaloisWeilCharacterProperties) {x : Pt} (M : Multiset (ℕ × (G → ℂ))) (hM : ∀ a ∈ M, IrC x a.1 a.2) :
    IC x (M.map Prod.fst).sum (M.map Prod.snd).sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using iso.isWeilChar_zero_of_properties A
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact iso.isWeilChar_add_of_properties A (iso.ic_of_irC_of_galA A (hM a (Multiset.mem_cons_self _ _)))
      (ih fun b m => hM b (Multiset.mem_cons_of_mem m))
theorem m1_sum (A : GaloisWeilCharacterProperties) {x : Pt} (M : Multiset (ℕ × (G → ℂ))) (hM : ∀ a ∈ M, IrC x a.1 a.2) {φ : G → ℂ} {l : ℕ}
    (hφ : IC x l φ) : m1 x ((M.map Prod.snd).sum * φ) = (M.map fun a => m1 x (a.2 * φ)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [m1_zero' A]
  | cons a M ih =>
    have hM' : ∀ b ∈ M, IrC x b.1 b.2 := fun b m => hM b (Multiset.mem_cons_of_mem m)
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    rw [iso.m1_add A (iso.isWeilChar_mul_of_properties A (iso.ic_of_irC_of_galA A (hM a (Multiset.mem_cons_self _ _))) hφ)
      (iso.isWeilChar_mul_of_properties A (isCharacter_sum₂ A M hM') hφ), ih hM']
theorem cnt (A : GaloisWeilCharacterProperties) {x : Pt} (M : Multiset (ℕ × (G → ℂ))) (hM : ∀ a ∈ M, IrC x a.1 a.2) {l : ℕ} {θ : G → ℂ}
    (hθ : IrC x l θ) : m1 x ((M.map Prod.snd).sum * dv θ) = (M.map Prod.snd).count θ := by
  rw [m1_sum A M hM (iso.isWeilChar_dual_of_properties A (iso.ic_of_irC_of_galA A hθ))]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hM' : ∀ b ∈ M, IrC x b.1 b.2 := fun b m => hM b (Multiset.mem_cons_of_mem m)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih hM',
      iso.trivialMult_irred_mul_dual_of_properties A (hM a (Multiset.mem_cons_self _ _)) hθ]
    by_cases e : a.2 = θ
    · simp [e]; ring
    · simp [e, Ne.symm e]
theorem eq_of_forall_irred_trivialMult_eq (A : GaloisWeilCharacterProperties) {x : Pt} {α β : G → ℂ} {n m : ℕ} (hα : IC x n α) (hβ : IC x m β)
    (h : ∀ l θ, IrC x l θ → m1 x (α * dv θ) = m1 x (β * dv θ)) : α = β := by
  obtain ⟨M, hM, sM, -⟩ := ((A x n 0 α 0).1 hα).2.2.2.1
  obtain ⟨M', hM', sM', -⟩ := ((A x m 0 β 0).1 hβ).2.2.2.1
  have e : M.map Prod.snd = M'.map Prod.snd := Multiset.ext.2 fun θ => by
    by_cases hθ : ∃ l, IrC x l θ
    · obtain ⟨l, hl⟩ := hθ
      rw [← cnt A M hM hl, ← cnt A M' hM' hl, sM, sM', h l θ hl]
    · have z : ∀ N : Multiset (ℕ × (G → ℂ)), (∀ a ∈ N, IrC x a.1 a.2) → (N.map Prod.snd).count θ = 0 := fun N hN =>
        Multiset.count_eq_zero.2 fun m => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
          exact hθ ⟨a.1, hN a ha⟩
      rw [z M hM, z M' hM']
  rw [← sM, ← sM', e]
theorem eq_of_span (A : GaloisWeilCharacterProperties) {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} (P : Pre ψ 𝓑) (S : Span 𝓑)
    {α β : G → ℂ} {n m : ℕ} (hα : IC x n α) (hβ : IC x m β)
    (h : ∀ p ∈ 𝓑, ∀ μ : Chr x, Continuous μ → m1 x (α * (p.2 * chQ x μ)) = m1 x (β * (p.2 * chQ x μ))) : α = β := by
  have H := trivialMult_twist_eq_of_span A P hα hβ h
  refine eq_of_forall_irred_trivialMult_eq A hα hβ fun l θ hθ => ?_
  obtain ⟨p, q, hp, hq, e⟩ := S l (dv θ) (isIrredWeilChar_dual A hθ)
  have one : ∀ {r : SupportCharacterPair x}, Sp 𝓑 r → r.2 * chQ x 1 = r.2 := fun hr => iso.mul_trivialChar_of_properties A (iso.ok_of_sp A P hr).2
  have a := H p hp 1 continuous_const
  have b := H q hq 1 continuous_const
  rw [one hp, e] at a
  rw [one hq] at b
  have iq := (iso.ok_of_sp A P hq).2
  have id := iso.isWeilChar_dual_of_properties A (iso.ic_of_irC_of_galA A hθ)
  rw [mul_add, mul_add, iso.m1_add A (iso.isWeilChar_mul_of_properties A hα id) (iso.isWeilChar_mul_of_properties A hα iq),
    iso.m1_add A (iso.isWeilChar_mul_of_properties A hβ id) (iso.isWeilChar_mul_of_properties A hβ iq), b] at a
  omega
end t3s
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
namespace t3s
variable {k : Fld} [NumberField k]
theorem eqMeromorphic_div_const {f g : ℂ → ℂ} {a b c : ℂ} (a0 : a ≠ 0) (h : MeromorphicEq (fun s => a * f s) ((b * ·) ∘ fun s => c * g s)) :
    MeromorphicEq f fun s => (a⁻¹ * b * c) * g s := by
  unfold MeromorphicEq at h ⊢
  have h2 := h.fun_comp (a⁻¹ * ·)
  refine Filter.EventuallyEq.trans ?_ (h2.trans ?_)
  · exact Filter.Eventually.of_forall fun s => by simp [Function.comp_apply, a0]
  · exact Filter.Eventually.of_forall fun s => by simp only [Function.comp_apply]; ring
theorem gam_m1 (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h : SupercuspidalCorrespondenceExists) (RF' : ReciprocityFamilyProperties) (G : FinitePlaceGammaComparison) {X Y X' Y' : Isob k}
    (e : ∀ᶠ v in cofinite, tens (satI X v) (satI Y v) = tens (satI X' v) (satI Y' v)) (P : Ideal Zb) (hP : P.IsMaximal)
    (μ : Chr (PolarisedDeformation.pt k P hP)) (kμ : Continuous μ) :
    m1 (PolarisedDeformation.pt k P hP) (wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Y * chQ _ μ) =
      m1 (PolarisedDeformation.pt k P hP) (wI (PolarisedDeformation.pt k P hP) X' * wI (PolarisedDeformation.pt k P hP) Y' * chQ _ μ) := by
  have good : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have Pr := (RF' h (PolarisedDeformation.pt k P hP) (psi _) good).1
  obtain ⟨c1, c10, e1⟩ := Pr.gam _ (localSupport_isobaricChar_mem_reciprocityFamily h X P hP) _ (localSupport_isobaricChar_mem_reciprocityFamily h Y P hP)
  obtain ⟨c2, c20, e2⟩ := Pr.gam _ (localSupport_isobaricChar_mem_reciprocityFamily h X' P hP) _ (localSupport_isobaricChar_mem_reciprocityFamily h Y' P hP)
  obtain ⟨c, c0, e3⟩ := G k X Y X' Y' e (PolarisedDeformation.pt k P hP).v
  have f1 := e1 μ kμ
  have f2 := e2 μ kμ
  have f3 := e3 μ kμ
  rw [pg.gamma_localSupport_twist_eq_gamma_isobaric] at f1 f2
  have f4 := f1.symm.trans (f3.trans (f2.fun_comp (c * ·)))
  exact trivialMult_eq_of_deligneGamma_eq_const_mul A B good (iso.character_mul_twist_of_isCuspidalCharacterPair A (Pr.ok _ (localSupport_isobaricChar_mem_reciprocityFamily h X P hP)) (Pr.ok _ (localSupport_isobaricChar_mem_reciprocityFamily h Y P hP)) kμ)
    (iso.character_mul_twist_of_isCuspidalCharacterPair A (Pr.ok _ (localSupport_isobaricChar_mem_reciprocityFamily h X' P hP)) (Pr.ok _ (localSupport_isobaricChar_mem_reciprocityFamily h Y' P hP)) kμ)
    (mul_ne_zero (mul_ne_zero (inv_ne_zero c10) c0) c20) (eqMeromorphic_div_const c10 f4)
end t3s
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
namespace t3s
theorem psum_bdd (t : Multiset ℂ) (C : ℝ) (h : ∀ m : ℕ, ‖(t.map (· ^ m)).sum‖ ≤ C) : ∀ a ∈ t, ‖a‖ ≤ 1 := by
  classical
  let s := t.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  let b : Fin s.card → ℂ := fun i => (e i : ℂ)
  have binj : Function.Injective b := fun i j hij => e.injective (Subtype.ext hij)
  let n : Fin s.card → ℂ := fun i => (t.count (b i) : ℂ)
  have psum : ∀ m : ℕ, (t.map (· ^ m)).sum = ∑ i, n i * b i ^ m := fun m => by
    rw [Finset.sum_multiset_map_count]
    rw [← Finset.sum_coe_sort s, ← e.sum_comp]
    simp [n, b, nsmul_eq_mul]
  let V : Matrix (Fin s.card) (Fin s.card) ℂ := (Matrix.vandermonde b).transpose
  have hdet : IsUnit V.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]; exact binj
  let K : Fin s.card → ℝ := fun j => ∑ i, ‖V⁻¹ j i‖ * C
  have bd : ∀ (M : ℕ) j, ‖n j * b j ^ M‖ ≤ K j := fun M j => by
    let y : Fin s.card → ℂ := fun j => n j * b j ^ M
    have hy : V.mulVec y = fun i : Fin s.card => (t.map (· ^ (M + (i : ℕ)))).sum := funext fun i => by
      rw [psum]
      simp only [Matrix.mulVec, dotProduct, V, y, Matrix.transpose_apply, Matrix.vandermonde_apply]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hy' : y = V⁻¹.mulVec (V.mulVec y) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
    show ‖y j‖ ≤ K j
    rw [hy', hy]
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  intro a ha
  have hs : a ∈ s := Multiset.mem_toFinset.2 ha
  set j := e.symm ⟨a, hs⟩
  have bj : b j = a := by simp [b, j]
  have nj : 1 ≤ ‖n j‖ := by
    simp only [n, bj, Complex.norm_natCast]
    exact_mod_cast Multiset.one_le_count_iff_mem.2 ha
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (K j) hlt
  have := bd M j
  rw [norm_mul, norm_pow, bj] at this
  nlinarith [pow_nonneg (norm_nonneg a) M]
variable {k : Fld} [NumberField k]
theorem norm_heckeLocalChar_le_one {K : Fld} [NumberField K] (χ : Hecke K) (u : BaseChangeAndInduction.UH χ) (Q : Ideal Zb) (g : G) : ‖hq χ Q g‖ ≤ 1 := by
  unfold hq
  split_ifs with hQ
  · unfold chQ subgroupExtendByZero₃
    split_ifs with hg
    · have hn : ∀ v x, ‖((χ.loc v x : ℂˣ) : ℂ)‖ = 1 := fun v x => by rw [Hecke.loc_apply]; exact u _
      exact (hn _ _).le
    · simp
  · simp
theorem norm_R (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (g : G) : ‖c.R P g‖ ≤ (k.relfinrank c.K : ℝ) := by
  obtain ⟨e1, e2⟩ := CharactersWithLocalConditions.relfinrank_eq c.le
  have : ((Gal c.K).subgroupOf (Gal k)).FiniteIndex := ⟨by rw [← Subgroup.relIndex, ← e1]; exact e2⟩
  have := Fintype.ofFinite (Gal k ⧸ (Gal c.K).subgroupOf (Gal k))
  rw [UnitaryHeckeCharacterOver.R, finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => norm_heckeLocalChar_le_one c.χ c.u _ _).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, e1, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  simp
theorem norm_inducedCharSum_le_degree (F : Multiset (UnitaryHeckeCharacterOver k)) (P : Ideal Zb) (g : G) : ‖RR F P g‖ ≤ (pg.dg F : ℝ) := by
  induction F using Multiset.induction_on with
  | empty => simp [pg.inducedCharSum_zero, pg.dg]
  | cons c F ih =>
    rw [pg.RR_cons_eq_add, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    have : (pg.dg (c ::ₘ F) : ℝ) = k.relfinrank c.K + pg.dg F := by simp [pg.dg]
    rw [this]
    exact add_le_add (norm_R c P g) ih
theorem sat_norm (I : In) {A : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real A (RR F)) :
    ∀ᶠ v in cofinite, SphI A v ∧ ∀ a ∈ satI A v, ‖a‖ = 1 := by
  obtain ⟨-, B, hB⟩ := R
  have e2 : ∀ᶠ v in cofinite, SphI A v → ∀ a ∈ satI A v, ‖a‖ = 1 := pg.ev_of_off (B := B) fun P hP o => ?_
  · exact ((sph_ev I A).and e2).mono fun v h => ⟨h.1, h.2 h.1⟩
  intro s
  have ps : ∀ (m : ℤ), ∃ g ∈ (PolarisedDeformation.pt k P hP).W, deg k P g = m := fun m => by
    have := hP
    obtain ⟨g, hg⟩ := ClassFieldsTheory.K.ex_deg k P m
    exact ⟨g, (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem (PolarisedDeformation.pt k P hP) g).2 ⟨_, hg⟩, LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq (PolarisedDeformation.pt k P hP) g _ hg⟩
  have b1 : ∀ m : ℕ, ‖((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ m)).sum‖ ≤ pg.dg F := fun m => by
    obtain ⟨g, gW, dg⟩ := ps (-(m : ℤ))
    have := hB P hP o g gW
    rw [dg, neg_neg] at this
    simp only [zpow_natCast] at this
    rw [← this]; exact norm_inducedCharSum_le_degree F P g
  have b2 : ∀ m : ℕ, ‖(((satI A (PolarisedDeformation.pt k P hP).v).map (·⁻¹)).map (· ^ m)).sum‖ ≤ pg.dg F := fun m => by
    obtain ⟨g, gW, dg⟩ := ps (m : ℤ)
    have := hB P hP o g gW
    rw [dg] at this
    simp only [zpow_neg, zpow_natCast] at this
    rw [Multiset.map_map]
    simp only [Function.comp_def, inv_pow]
    rw [← this]; exact norm_inducedCharSum_le_degree F P g
  intro a ha
  have a0 := pg.ne_zero_of_mem_satake_isobaric I s a ha
  have h1 := psum_bdd _ _ b1 a ha
  have h2 := psum_bdd _ _ b2 a⁻¹ (Multiset.mem_map_of_mem _ ha)
  rw [norm_inv] at h2
  have := norm_pos_iff.2 a0
  have : 1 ≤ ‖a‖ := by
    by_contra hc; push Not at hc
    have := one_lt_inv₀ this |>.2 hc
    linarith
  linarith
theorem unitary_of_weakTensor_realises (I : In) {A A' D : Isob k} {F F' : Multiset (UnitaryHeckeCharacterOver k)} (R : Real A (RR F)) (R' : Real A' (RR F'))
    (W : IsWeakTensorProduct₂ A A' D) : Unit D := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, ⟨s, h⟩, ⟨s', h'⟩⟩ := ((sat_norm I R).and (sat_norm I R')).exists
  exact (b70 I k v A A' D R.1 R'.1 (unitarySupport_isobaric_of_satake_norm_one I.glob s h) (unitarySupport_isobaric_of_satake_norm_one I.glob s' h') W).1
end t3s
end LocalLanglandsCorrespondence
end
end
