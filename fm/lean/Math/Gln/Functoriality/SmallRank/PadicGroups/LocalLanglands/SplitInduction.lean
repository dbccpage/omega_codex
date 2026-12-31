import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonSplitTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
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
theorem D_eq (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) (H : AutomorphyLiftingStatement.loc k P ≤ Gal k') :
    (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt k' P hP).D :=
  le_antisymm (fun _ hg => ⟨hg.1, H hg⟩) (fun _ hg => ⟨hg.1, CharactersWithLocalConditions.Gal_anti h hg.2⟩)
theorem loc_of_split (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) (H : SplitIn h (PolarisedDeformation.pt k P hP).v) : AutomorphyLiftingStatement.loc k P ≤ Gal k' := by
  have := (PolarisedDeformation.ke.splitIn_iff k k' P hP h).1 H 1 (one_mem _)
  simpa using this
theorem wI_weakBaseChange_eq_resC (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (O : TowerStepSurjectivity) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hR : MackeyRestriction) (RI : SpanMemReciprocityFamily) (RS : RecS)
    (E : ExT) (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K)
    [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k')
    (bk : Base k) {P : Ideal Zb} (hP : P.IsMaximal) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC C.le A A') : wI (PolarisedDeformation.pt k' P hP) A' = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (wI (PolarisedDeformation.pt k P hP) A) := by
  by_cases sp : PolarisedDeformation.Spl k P
  · exact baseChange_spl h I O hPr hS hT hR RI RS hF C hd u u' bk hP sp uA uA' W
  obtain ⟨k₁, k₁', _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, u₁, u₁', -, -, b1, b2, b3⟩ :=
    BaseChangeAndInduction.Main.qEx k k' d s σ η C hd u u' {(PolarisedDeformation.pt k P hP).v}
  have e₀ := PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le
  have s1 : SplitIn C₁.le (PolarisedDeformation.pt k P hP).v := (b1 _ (Finset.mem_singleton_self _))
  have s2 : SplitIn C₂.le (PolarisedDeformation.pt k' P hP).v := b3 _ (by rw [e₀]; exact Finset.mem_singleton_self _)
  have sp₁ : PolarisedDeformation.Spl k₁ P := (PolarisedDeformation.ke.spl_iff k₁ P hP).2 (b2 _ (by rw [PolarisedDeformation.ke.under_place_point_of_le k k₁ P hP C₁.le]; exact Finset.mem_singleton_self _))
  obtain ⟨A₁, uA₁, W₁, X₁⟩ := I.bc k k₁ 2 s₁ σ₁ η₁ C₁ Nat.prime_two u u₁ A uA
  obtain ⟨A₂, uA₂, W₂, -⟩ := I.bc k₁ k₁' d s₃ σ₃ η₃ C₃ hd u₁ u₁' A₁ uA₁
  obtain ⟨A₃, uA₃, W₃, X₃⟩ := I.bc k' k₁' 2 s₂ σ₂ η₂ C₂ Nat.prime_two u' u₁' A' uA'
  have t1 := ((I.wops k k₁ C₁.le A A A₁ A₁).2 W₁).2.2.2.2.2 k₁' C₃.le A₂ W₂
  have t2 := ((I.wops k k' C.le A A A' A').2 W).2.2.2.2.2 k₁' C₂.le A₃ W₃
  have e : A₂ = A₃ := I.smo _ _ _ uA₂ uA₃ (by filter_upwards [t1, t2] with w a b; rw [a, b])
  subst e
  have R := baseChange_spl h I O hPr hS hT hR RI RS hF C₃ hd u₁ u₁' (base_up C₁.le u₁ bk) hP sp₁ uA₁ uA₂ W₂
  have D₁ := D_eq C₁.le hP (loc_of_split C₁.le hP s1)
  have D₂ := D_eq C₂.le hP (loc_of_split C₂.le hP s2)
  have E₁ : wI (PolarisedDeformation.pt k₁ P hP) A₁ = wI (PolarisedDeformation.pt k P hP) A := E (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k₁ P hP) ⟨C₁.le, rfl⟩ A A₁ D₁ X₁
  have E₂ : wI (PolarisedDeformation.pt k₁' P hP) A₂ = wI (PolarisedDeformation.pt k' P hP) A' := E (PolarisedDeformation.pt k' P hP) (PolarisedDeformation.pt k₁' P hP) ⟨C₂.le, rfl⟩ A' A₂ D₂ X₃
  have hW : (PolarisedDeformation.pt k₁' P hP).W = (PolarisedDeformation.pt k' P hP).W := (tr.W_eq (x := PolarisedDeformation.pt k' P hP) (y := PolarisedDeformation.pt k₁' P hP) ⟨C₂.le, rfl⟩ D₂).symm
  rw [← E₂, R, E₁, hW]
theorem wI_map_add (h : SupercuspidalCorrespondenceExists) (RS : RecS) (x : Pt) (A B : Isob x.k) : wI x (A + B) = wI x A + wI x B := by
  simp only [wI, parI, Multiset.add_bind]
  exact ((RS h x).2 _ _).2.2.1
theorem auxiliary_map_trivial_case (x : Pt) : wI x 0 = 0 := by
  simp [wI, parI, chP]
theorem wI_finset_sum {ι : Type*} (h : SupercuspidalCorrespondenceExists) (RS : RecS) (x : Pt) (s : Finset ι) (f : ι → Isob x.k) :
    wI x (∑ i ∈ s, f i) = ∑ i ∈ s, wI x (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using auxiliary_map_trivial_case x
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, wI_map_add h RS, ih]
theorem exists_ic_wI (h : SupercuspidalCorrespondenceExists) (RS : RecS) (x : Pt) (A : Isob x.k) : ∃ n, IC x n (wI x A) := ⟨_, ((RS h x).2 (parI x A) 0).2.2.2⟩
theorem wI_eq_zero_of_notMem (h : SupercuspidalCorrespondenceExists) (RS : RecS) (x : Pt) (A : Isob x.k) {g : G} (hg : g ∉ x.W) : wI x A g = 0 := by
  obtain ⟨n, ρ, -, e⟩ := exists_ic_wI h RS x A
  rw [e]
  simp [WeilDeligneTheory.ch, subgroupExtendByZero₃, hg]
theorem wI_induction_of_split (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (O : TowerStepSurjectivity) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal) (hR : MackeyRestriction) (RI : SpanMemReciprocityFamily) (RS : RecS)
    (E : ExT) (hF : ∀ (K : Fld) [NumberField K] [IsCMField K], AutomorphicTensorProduct.Base K → PolarisedDeformation.Fd K)
    [IsCMField k] [IsCMField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (u : IsUnramifiedCMField k) (u' : IsUnramifiedCMField k')
    (bk : Base k) {P : Ideal Zb} (hP : P.IsMaximal) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : IsWeakAutomorphicInduction C.le A' A) (H : AutomorphyLiftingStatement.loc k P ≤ Gal k') :
    wI (PolarisedDeformation.pt k P hP) A = ∑ j ∈ Finset.range d, wI (PolarisedDeformation.pt k' P hP) (cjI (σ ^ j) A') := by
  obtain ⟨hb, -⟩ := ((I.p1 k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1).1 W
  have R := wI_weakBaseChange_eq_resC h I O hPr hS hT hR RI RS E hF C hd u u' bk hP uA (BaseChangeAndInduction.TwistActionPoleCount.unit_orb σ d uA') hb
  have hW : (PolarisedDeformation.pt k P hP).W = (PolarisedDeformation.pt k' P hP).W := tr.W_eq (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt k' P hP) ⟨C.le, rfl⟩ (D_eq C.le hP H)
  have e := wI_finset_sum h RS (PolarisedDeformation.pt k' P hP) (Finset.range d) fun j => cjI (σ ^ j) A'
  refine Eq.trans ?_ ((R.symm.trans e))
  funext g
  by_cases hg : g ∈ (PolarisedDeformation.pt k' P hP).W
  · rw [restrictConjCharacter_of_mem hg]; simp
  · rw [restrictConjCharacter_of_not_mem hg]
    exact wI_eq_zero_of_notMem h RS _ _ (hW ▸ hg)
end bct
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
theorem wc_twist_of_reciprocity (h : SupercuspidalCorrespondenceExists) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) {x : Pt} {a : Cl x} (ha : Cu a) {μ : Chr x} (c : Continuous μ) :
    wc x (tw μ a) = wc x a * chQ x μ := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨f1, f2, f3⟩ := RF' h x ψ G
  have m : (({a}, wc x a) : SupportCharacterPair x) ∈ ReciprocityFamily x := ⟨fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact ha, by simp⟩
  have := (RI h x ψ _ f1 f2 f3 _ (Sp.tw _ μ c (Sp.base _ m))).2
  simpa [twP] using this.symm
theorem map_tw (h : SupercuspidalCorrespondenceExists) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) {x : Pt} (M : Multiset (Cl x)) (hM : ∀ a ∈ M, Cu a) {μ : Chr x} (c : Continuous μ) :
    ((M.map (tw μ)).map (wc x)).sum = (M.map (wc x)).sum * chQ x μ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    rw [wc_twist_of_reciprocity h RI RF' (hM a (by simp)) c, ih fun b hb => hM b (by simp [hb])]
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem wI_twI (h : SupercuspidalCorrespondenceExists) (g : BaseChangeAndInduction.Glob) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (RS : RecS) (η : Hecke k) (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) :
    wI (PolarisedDeformation.pt k P hP) (twI η A) = wI (PolarisedDeformation.pt k P hP) A * chQ (PolarisedDeformation.pt k P hP) (lch η (PolarisedDeformation.pt k P hP).v) := by
  have e : sP (twI η A) P hP = (sP A P hP).map (tw (lch η (PolarisedDeformation.pt k P hP).v)) := by
    rw [tg.localSupport_eq_isobaricSupport, tg.localSupport_eq_isobaricSupport]
    exact BaseChangeAndInduction.QuadraticBaseChangeDatum.isobaricSupport_twist₂ g η A _
  have a := wI_eq_sum_wc_sP h g RS hP (twI η A)
  rw [e] at a
  rw [wI_eq_sum_wc_sP h g RS hP A]
  have c : Continuous (lch η (PolarisedDeformation.pt k P hP).v) := BaseChangeAndInduction.continuous_heckeChar_localChar η _
  have b := map_tw h RI RF' (x := PolarisedDeformation.pt k P hP) (sP A P hP) (fun a ha => supercuspidal_supI g A _ a ha) c
  exact a.trans b
theorem eta_val {χ : Gal k →* ℂˣ} {η : Hecke k} (hc : Continuous χ) (a : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (w : (PolarisedDeformation.pt k P hP).W) : η.loc (PolarisedDeformation.pt k P hP).v (weilReciprocityMap (PolarisedDeformation.pt k P hP) w) = χ ⟨w, (WeilDeligneTheory.weilGroup_le_loc w.2).2⟩ :=
  ((η.loc_apply _ _).trans (a _)).trans
      (WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc _ P hP rfl w ⟨w, (WeilDeligneTheory.weilGroup_le_loc w.2).2⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _))
theorem ex_out {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (H : ¬ AutomorphyLiftingStatement.loc k P ≤ Gal k') :
    ∃ t ∈ (PolarisedDeformation.pt k P hP).W, t ∉ Gal k' := by
  by_contra hall
  push Not at hall
  obtain ⟨χ, hc, hχ, ar⟩ := SimpleTraceFormula.LocalDegreesAndTwists.chi_ex C
  have e1 : η.loc (PolarisedDeformation.pt k P hP).v = 1 := MonoidHom.ext fun a => by
    obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k P hP) a
    rw [eta_val hc ar hP w]
    exact (hχ _).2 (hall _ w.2)
  have sp := ((AutomorphicTensorProduct.places k k' d s σ η C hd (PolarisedDeformation.pt k P hP).v).2.1).2 e1
  exact H (loc_of_split C.le hP sp)
theorem normal_of_cyclicExtension {d s σ η} (C : CycExt k k' d s σ η) : PolarisedDeformation.da.Nor k k' := fun g hg a ha => by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have ha' : a ∈ Gal k := CharactersWithLocalConditions.Gal_anti C.le ha
  have m : g * a * g⁻¹ ∈ Gal k := mul_mem (mul_mem hg ha') (inv_mem hg)
  have e : (⟨g * a * g⁻¹, m⟩ : Gal k) = ⟨g, hg⟩ * ⟨a, ha'⟩ * ⟨g, hg⟩⁻¹ := rfl
  refine (hξ ⟨_, m⟩).1 ?_
  rw [e, map_mul, map_mul, map_inv, (hξ ⟨a, ha'⟩).2 ha]
  simp
theorem ex_t {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (H : ¬ AutomorphyLiftingStatement.loc k P ≤ Gal k') :
    ∃ (ξ : Gal k →* Multiplicative (ZMod d)) (t : Gal k), (∀ g, ξ g = 1 ↔ (g : G) ∈ Gal k') ∧ (t : G) ∈ (PolarisedDeformation.pt k P hP).W ∧
      ξ t = Multiplicative.ofAdd 1 ∧ σ = PolarisedDeformation.da.rs k' t := by
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨t₀, m₀, n₀⟩ := ex_out C hd hP H
  have g₀ : t₀ ∈ Gal k := (WeilDeligneTheory.weilGroup_le_loc m₀).2
  have c0 : Multiplicative.toAdd (ξ ⟨t₀, g₀⟩) ≠ 0 := fun e => n₀ ((hξ ⟨t₀, g₀⟩).1 (by
    apply Multiplicative.toAdd.injective; simpa using e))
  set c := Multiplicative.toAdd (ξ ⟨t₀, g₀⟩) with hc
  have e1 : ξ (⟨t₀, g₀⟩ ^ (c⁻¹).val) = Multiplicative.ofAdd 1 := by
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, ← hc, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ c0]
  refine ⟨ξ, ⟨t₀, g₀⟩ ^ (c⁻¹).val, hξ, ?_, e1, ?_⟩
  · exact pow_mem m₀ _
  · refine RingEquiv.ext fun a => Subtype.ext ?_
    rw [C.res, PolarisedDeformation.da.coe_rs_apply (normal_of_cyclicExtension C) (SetLike.coe_mem _) a]
    set t : Gal k := ⟨t₀, g₀⟩ ^ (c⁻¹).val
    have m : (s⁻¹ * (t : G)) ∈ Gal k' := (hξ ⟨s⁻¹ * t, mul_mem (inv_mem C.mem) t.2⟩).1 (by
      have : (⟨s⁻¹ * t, mul_mem (inv_mem C.mem) t.2⟩ : Gal k) = (⟨s, C.mem⟩ : Gal k)⁻¹ * t := rfl
      rw [this, map_mul, map_inv, hs, e1]
      simp)
    have := CharactersWithLocalConditions.mem_Gal.1 m a a.2
    rw [AlgEquiv.mul_apply] at this
    have e2 := congrArg s this
    simpa using e2.symm
theorem restriction_pow {d s σ η} (C : CycExt k k' d s σ η) {t : G} (ht : t ∈ Gal k) (j : ℕ) : PolarisedDeformation.da.rs k' (t ^ j) = PolarisedDeformation.da.rs k' t ^ j := by
  induction j with
  | zero => simpa using PolarisedDeformation.da.restrictAut_eq_one (K' := k') (one_mem _)
  | succ j ih => rw [pow_succ, pow_succ, PolarisedDeformation.da.restrictAut_mul₂ (normal_of_cyclicExtension C) (pow_mem ht j) ht, ih]
end bct
end LocalLanglandsCorrespondence
end
end
