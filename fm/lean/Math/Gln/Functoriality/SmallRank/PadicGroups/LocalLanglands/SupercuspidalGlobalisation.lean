import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace tg
variable {a a' k k' : Fld} [NumberField a] [NumberField a'] [NumberField k] [NumberField k']
theorem sp (I : GlobalFamilyInputs) : PolarisedDeformation.da.Sp := ⟨I.gl.smo, I.gl.glob, I.gl.exp, I.gl.wops, I.gl.p1, I.gl.locN, I.gl.bc, I.gl.ai, I.gl.locS,
  I.gl.locBC, I.inf⟩
theorem localSupport_eq_isobaricSupport (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) : sP A P hP = isobaricSupport A (PolarisedDeformation.pt k P hP).v := rfl
theorem step_V (S : PolarisedDeformation.da.Sp) [IsCMField a] [IsCMField a'] {d s σ η} (C : CycExt a a' d s σ η) (hd : d.Prime)
    (u : IsUnramifiedCMField a) (u' : IsUnramifiedCMField a') (v : AutomorphicTensorProduct.Pl a) (w : AutomorphicTensorProduct.Pl a') (e' : und C.le w = v) :
    ∃ B : Cl (ptV a v) → Multiset (Cl (ptV a' w)),
      (∀ (A : Isob a) (A' : Isob a'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B) ∧
      (∀ c, Cu c → AllCuspidal (B c) ∧ rk (B c) = dm c ∧ ∀ μ : Chr (ptV a v), Continuous μ →
        B (tw μ c) = (B c).map (tw (cN C.le w μ))) ∧
      ∀ c b, Cu c → Cu b → ip (B c) (B b) ≠ 0 → ∃ ξ : Chr (ptV a v), Continuous ξ ∧ c = tw ξ b := by
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd e' sp
    have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd e' sp)).symm
    refine ⟨fun c => {pull ε.symm.toRingHom c}, fun A A' uA uA' b => ?_, fun c hc => ⟨?_, ?_, fun χ _ => ?_⟩, fun c b _ _ h => ?_⟩
    · rw [((S.locS a a' d s σ η C hd u u' A A' uA uA').2 b).1 _ _ ε hε, Multiset.bind_singleton]
    · exact fun _ m => Multiset.mem_singleton.1 m ▸ BaseChangeAndInduction.cuspidal_pull_class tp hc
    · rw [BaseChangeAndInduction.rk, Multiset.map_singleton, Multiset.sum_singleton]; exact BaseChangeAndInduction.rank_pull_class tp _
    · beta_reduce
      rw [BaseChangeAndInduction.tw_pull, Multiset.map_singleton, PolarisedDeformation.da.cU_symm_eq_cN_of_split hε]
    · refine ⟨1, continuous_const, ?_⟩
      rw [BaseChangeAndInduction.tw_one]
      have : pull ε.symm.toRingHom c = pull ε.symm.toRingHom b := by
        by_contra n
        refine h ?_
        rw [BaseChangeAndInduction.ip, Multiset.map_singleton, Multiset.sum_singleton, Multiset.count_singleton, if_neg n]
      rw [← BaseChangeAndInduction.pull_symm' ε c, this, BaseChangeAndInduction.pull_symm']
  · obtain ⟨w', hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sp
    obtain rfl : w = w' := Finset.mem_singleton.1 (hw ▸ BaseChangeAndInduction.mem_placesOver₆.2 e')
    obtain ⟨B, b1, b2, b3, -⟩ := S.locBC a a' d s σ η C hd u u' v _ hw
    refine ⟨B, b1, b2, fun c b hc hb h => ?_⟩
    rw [b3 c b hc hb] at h
    have h' : ((Finset.range d).filter fun j => c = tw (lch η v ^ j) b).Nonempty := by
      rw [← Finset.card_pos]; exact Nat.pos_of_ne_zero (by exact_mod_cast h)
    obtain ⟨j, hj⟩ := h'
    exact ⟨_, (BaseChangeAndInduction.continuous_heckeChar_localChar η v).pow j, (Finset.mem_filter.1 hj).2⟩
theorem restrictChar_add (H : Subgroup G) (θ θ' : G → ℂ) : restrictConjCharacter H 1 (θ + θ') = restrictConjCharacter H 1 θ + restrictConjCharacter H 1 θ' := by
  funext g
  by_cases m : g ∈ H
  · simp [WeilDeligneTheory.restrictConjCharacter_of_mem m]
  · simp [WeilDeligneTheory.restrictConjCharacter_of_not_mem m]
theorem restrictChar_zero (H : Subgroup G) : restrictConjCharacter H 1 (0 : G → ℂ) = 0 := by
  funext g
  by_cases m : g ∈ H
  · simp [WeilDeligneTheory.restrictConjCharacter_of_mem m]
  · simp [WeilDeligneTheory.restrictConjCharacter_of_not_mem m]
theorem res_F (hR : MackeyRestriction) (h : k ≤ k') (F : Multiset (UnitaryHeckeCharacterOver k)) :
    ∃ F' : Multiset (UnitaryHeckeCharacterOver k'), ∀ P hP, RR F' P = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (RR F P) := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, fun P hP => by simp [RR, restrictChar_zero]⟩
  | cons c F ih =>
    obtain ⟨F', e⟩ := ih
    obtain ⟨F₁, e₁⟩ := hR k c k' h
    refine ⟨F₁ + F', fun P hP => ?_⟩
    have : RR (F₁ + F') P = RR F₁ P + RR F' P := by simp [RR]
    have t : RR (c ::ₘ F) P = c.R P + RR F P := by simp [RR]
    rw [this, t, restrictChar_add, e₁, e]
theorem fam_up (hR : MackeyRestriction) (h : k ≤ k') (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A') (P : Ideal Zb)
    (hP : P.IsMaximal) (B : Cl (PolarisedDeformation.pt k P hP) → Multiset (Cl (PolarisedDeformation.pt k' P hP)))
    (hB : ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → sP A' P hP = (sP A P hP).bind B) :
    ∀ p ∈ Fam k P hP, (p.1.bind B, restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 p.2) ∈ Fam k' P hP := by
  rintro _ ⟨A, F, R, rfl⟩
  obtain ⟨A', u', W⟩ := bc A R.1
  obtain ⟨F', e⟩ := res_F hR h F
  exact ⟨A', F', realises_restrict_of_weakBaseChange h W u' R e, Prod.ext (hB A A' R.1 u' W).symm (e P hP).symm⟩
theorem span_family_character (A : GaloisWeilCharacterProperties) (hPr : GlobalFamilyGammaProperty) (P : Ideal Zb) (hP : P.IsMaximal) (χ : Chr (PolarisedDeformation.pt k P hP)) (c : Continuous χ) :
    Sp (Fam k P hP) ({BaseChangeAndInduction.ch χ}, chQ (PolarisedDeformation.pt k P hP) χ) := by
  have t := Sp.tw _ χ c (Sp.base _ (hPr k P hP).one)
  have e : twP χ (({BaseChangeAndInduction.ch 1}, chQ (PolarisedDeformation.pt k P hP) 1) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) = ({BaseChangeAndInduction.ch χ}, chQ (PolarisedDeformation.pt k P hP) χ) := by
    have m : chQ (PolarisedDeformation.pt k P hP) χ = chQ (PolarisedDeformation.pt k P hP) 1 * chQ (PolarisedDeformation.pt k P hP) χ :=
      (congrArg (chQ (PolarisedDeformation.pt k P hP)) (one_mul χ)).symm.trans ((A (PolarisedDeformation.pt k P hP) 0 0 0 0).2.2.2.2.1 1 χ continuous_const).2.1
    have e2 : tw χ (BaseChangeAndInduction.ch (1 : Chr (PolarisedDeformation.pt k P hP))) = BaseChangeAndInduction.ch χ := by rw [BaseChangeAndInduction.twist_charClass]; exact congrArg BaseChangeAndInduction.ch (mul_one χ)
    simp [twP, e2, ← m]
  rwa [e] at t
end tg
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace bct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem paramChar_restrict_smul_prime {x y : Pt} {s : G} (e : y.P = s • x.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s x.k y.k) (φ : Par x) :
    chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) := funext fun g => by
  by_cases hg : g ∈ y.W
  · have t : WeilDeligneTheory.tau weil y g = WeilDeligneTheory.tau weil x (s⁻¹ * g * s) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, nrm, AutomorphicRepresentationsGL.GaloisRepresentationBasics.trd e h g]
      rw [show GaloisComparison.qq y.k y.P = GaloisComparison.qq x.k x.P from AutomorphicRepresentationsGL.GaloisRepresentationBasics.residue_card_eq e h])
    rw [parameterCharacter_eq_invariant weil y, AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_tr e h φ _ hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil x, t]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem sum_add' {x : Pt} (a b : Multiset (Cl x)) : ((a + b).map (wc x)).sum = (a.map (wc x)).sum + (b.map (wc x)).sum := by
  rw [Multiset.map_add, Multiset.sum_add]
theorem isobaricChar_eq_sum_map_support (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (S : RecS) (x : Pt) (A : Isob x.k) :
    wI x A = ((isobaricSupport A x.v).map (wc x)).sum := by
  have R := S h x
  induction A using Multiset.induction_on with
  | empty => simp [wI, parI, isobaricSupport, chP]; rfl
  | cons π A ih =>
    have G := g x.k π.rk π.f x.v π.2
    have e : chP x (π.f.par x) = ((supp (cl (x := x) (π.f.loc x.v))).map (wc x)).sum :=
      R.1 π.rk _ (ψv x.v) π.2 G.2.2.1 G.1 G.2.1
    have a : wI x (π ::ₘ A) = chP x (π.f.par x) + wI x A := by
      simp only [wI, parI, Multiset.cons_bind]
      exact (R.2 _ _).2.2.1
    have b : isobaricSupport (π ::ₘ A) x.v = supp (localComponentClass π.f x.v) + isobaricSupport A x.v := by simp [isobaricSupport]
    rw [a, b]
    exact (congrArg₂ (· + ·) e ih).trans (sum_add' (supp (cl (x := x) (π.f.loc x.v))) (isobaricSupport A x.v)).symm
theorem supercuspidal_supI (g : BaseChangeAndInduction.Glob) {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : ∀ b ∈ isobaricSupport A v, Cu b := fun b hb => by
  obtain ⟨π, -, hπ⟩ := Multiset.mem_bind.1 hb
  have G := g k π.rk π.f v π.2
  exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp (by rw [G.2.2.2.1]; exact π.2) b hπ
theorem step_V (I : AutomorphicTensorProduct.In) [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (e' : und C.le w = v) :
    ∃ B : Cl (ptV k v) → Multiset (Cl (ptV k' w)),
      (∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B) ∧
      (∀ c, Cu c → AllCuspidal (B c) ∧ rk (B c) = dm c ∧ ∀ μ : Chr (ptV k v), Continuous μ →
        B (tw μ c) = (B c).map (tw (cN C.le w μ))) := by
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd e' sp
    have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd e' sp)).symm
    refine ⟨fun c => {pull ε.symm.toRingHom c}, fun A A' uA uA' b => ?_, fun c hc => ⟨?_, ?_, fun χ _ => ?_⟩⟩
    · rw [((I.locS k k' d s σ η C hd u u' A A' uA uA').2 b).1 _ _ ε hε, Multiset.bind_singleton]
    · exact fun _ m => Multiset.mem_singleton.1 m ▸ BaseChangeAndInduction.cuspidal_pull_class tp hc
    · rw [BaseChangeAndInduction.rk, Multiset.map_singleton, Multiset.sum_singleton]; exact BaseChangeAndInduction.rank_pull_class tp _
    · beta_reduce
      rw [BaseChangeAndInduction.tw_pull, Multiset.map_singleton, PolarisedDeformation.da.cU_symm_eq_cN_of_split hε]
  · obtain ⟨w', hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sp
    obtain rfl : w = w' := Finset.mem_singleton.1 (hw ▸ BaseChangeAndInduction.mem_placesOver₆.2 e')
    obtain ⟨B, b1, b2, -, -⟩ := I.locBC k k' d s σ η C hd u u' v _ hw
    exact ⟨B, b1, b2⟩
theorem res_sum {α : Type*} (H : Subgroup G) (M : Multiset α) (f : α → G → ℂ) :
    restrictConjCharacter H 1 (M.map f).sum = (M.map fun a => restrictConjCharacter H 1 (f a)).sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using tg.restrictChar_zero H
  | cons a M ih => simp [tg.restrictChar_add, ih]
theorem base_up (h : k ≤ k') [IsCMField k] [IsCMField k'] (u' : IsUnramifiedCMField k') (b : Base k) : Base k' := by
  obtain ⟨-, E, a, l, ⟨m, z, c1, c2, c3⟩, r⟩ := b
  exact ⟨u', E, a, l.trans h, ⟨m, z, c1, h c2, c3⟩, r⟩
theorem step_pt (I : AutomorphicTensorProduct.In) [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k') {P : Ideal Zb} (hP : P.IsMaximal) (e' : und C.le (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v) :
    ∃ B : Cl (PolarisedDeformation.pt k P hP) → Multiset (Cl (PolarisedDeformation.pt k' P hP)),
      (∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → sP A' P hP = (sP A P hP).bind B) ∧
      (∀ c, Cu c → AllCuspidal (B c) ∧ rk (B c) = dm c ∧ ∀ μ : Chr (PolarisedDeformation.pt k P hP), Continuous μ →
        B (tw μ c) = (B c).map (tw (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) C.le)))) := by
  obtain ⟨B, b1, b2⟩ := step_V I C hd u u' _ _ e'
  refine ⟨B, fun A A' a b c => ?_, ?_⟩
  · have := b1 A A' a b c
    rw [tg.localSupport_eq_isobaricSupport, tg.localSupport_eq_isobaricSupport]
    exact this
  · intro c hc
    obtain ⟨p, q, r⟩ := b2 c hc
    refine ⟨p, q, fun μ hμ => ?_⟩
    exact r μ hμ
theorem sum_bind' {x y : Pt} (M : Multiset (Cl x)) (B : Cl x → Multiset (Cl y)) (F : Cl x → G → ℂ) (H : Subgroup G)
    (key : ∀ a ∈ M, ((B a).map (wc y)).sum = restrictConjCharacter H 1 (F a)) : ((M.bind B).map (wc y)).sum = restrictConjCharacter H 1 (M.map F).sum := by
  rw [res_sum, Multiset.map_bind, Multiset.sum_bind]
  exact congrArg Multiset.sum (Multiset.map_congr rfl key)
theorem wI_eq_sum_wc_sP (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (S : RecS) {P : Ideal Zb} (hP : P.IsMaximal) (A : Isob k) :
    wI (PolarisedDeformation.pt k P hP) A = ((sP A P hP).map (wc (PolarisedDeformation.pt k P hP))).sum := by
  have := isobaricChar_eq_sum_map_support h g S (PolarisedDeformation.pt k P hP) A
  rw [tg.localSupport_eq_isobaricSupport]
  exact this
theorem baseChange_spl (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (O : TowerStepSurjectivity) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hR : MackeyRestriction) (RI : SpanMemReciprocityFamily) (RS : RecS)
    (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K)
    [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k')
    (bk : Base k) {P : Ideal Zb} (hP : P.IsMaximal) (sp : PolarisedDeformation.Spl k P) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC C.le A A') : wI (PolarisedDeformation.pt k' P hP) A' = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (wI (PolarisedDeformation.pt k P hP) A) := by
  have e' : und C.le (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v := PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le
  have bk' := base_up C.le u' bk
  have sp' : PolarisedDeformation.Spl k' P := (PolarisedDeformation.ke.spl_iff k' P hP).2 (AutomorphicTensorProduct.split_of_split_placeBelow C.le _ (by rw [e']; exact (PolarisedDeformation.ke.spl_iff k P hP).1 sp))
  obtain ⟨B, b1, b2⟩ := step_pt I C hd u u' hP e'
  have l : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt k' P hP) := ⟨C.le, rfl⟩
  have pre := hPr k P hP
  have pre' := hPr k' P hP
  have spn := hS k P hP (hF k bk) sp
  have spn' := hS k' P hP (hF k' bk') sp'
  have tot := hT k P hP bk sp
  have tot' := hT k' P hP bk' sp'
  have bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC C.le A A' := fun A uA => by
    obtain ⟨A', a, b, -⟩ := I.bc k k' d s σ η C hd u u' A uA
    exact ⟨A', a, b⟩
  have up := (O (PolarisedDeformation.pt k P hP) _ (Fam k P hP) pre (PolarisedDeformation.pt k' P hP) _ (Fam k' P hP) l B spn pre'
    (fun p m => Sp.base _ (tg.fam_up hR C.le bc P hP B b1 p m)) b2).1
  have key : ∀ a, Cu a → ((B a).map (wc (PolarisedDeformation.pt k' P hP))).sum = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (wc (PolarisedDeformation.pt k P hP) a) := fun a ha => by
    obtain ⟨θ, hθ⟩ := tot a ha
    have r := (RI h _ _ _ pre spn tot _ hθ).2
    have t := up _ hθ
    have r' := (RI h _ _ _ pre' spn' tot' _ t).2
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at r
    simp only [Multiset.singleton_bind] at r'
    rw [← r, r']
  have fin := sum_bind' (sP A P hP) B (wc (PolarisedDeformation.pt k P hP)) (PolarisedDeformation.pt k' P hP).W fun a ha => key a (supercuspidal_supI I.glob A _ a ha)
  rw [← b1 A A' uA uA' W] at fin
  rw [wI_eq_sum_wc_sP h I.glob RS hP A', wI_eq_sum_wc_sP h I.glob RS hP A]
  exact fin
end bct
end LocalLanglandsCorrespondence
end
end
