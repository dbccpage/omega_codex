import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Niceness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BoundedExponents
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Unitarity
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SimpleSupercuspidalChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GammaFactorsOfLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplittingCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.Main
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'}
  {η : Hecke k}
theorem exists_converseTheoremDatum_induction (glob : Glob) (expF : LocalExponentBounds) (C : CycExt k k' d s σ η) (hd : d.Prime) (b : CF k') (hb : b.f.Unitary)
    (S : Finset (AutomorphicTensorProduct.Pl k)) (hS : ∀ v ∉ S, SplitIn C.le v ∨ ∀ w ∈ ov C.le v, (b.f.loc w).Sph) :
    ∃ φ : CD S (d * b.rk), ∀ v, φ.D v = Dat C.le η d b v :=
  ⟨⟨fun v => Dat C.le η d b v, fun v hv => dat_gen AutomorphicTensorProduct.places glob C hd b v (hS v hv), dat_unr glob expF C hd b hb⟩,
    fun _ => rfl⟩
def constantStepAPW (k : Fld) [NumberField k] (κ : ℕ) : ArithProgressionWeights k := ⟨fun _ => 0, fun _ => κ, fun _ => by simp, fun _ => rfl⟩
theorem solve (conv : ConverseTheoremClassForm) (i1 : I1c) (arch : Arch) (twc : TwistComponentsAgree) (feR : RankinSelbergTheory.GlobalFunctionalEquation₂) (glob : Glob) (expF : LocalExponentBounds)
    (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (locP : LocalIdentitiesOutsideS) (monoP : GammaFactorShiftOverS) (uniW : WeakLiftUnitarity)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsUnramifiedCMField k) (hk' : IsUnramifiedCMField k') (b : CF k') (hb : b.f.Unitary)
    (hbad : ∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph) {m : ℕ} (T : Types k (2 * m + 1)) (u₀ : AutomorphicTensorProduct.Pl k)
    (t : SimpleTraceFormula.SimpleSupercuspidalType u₀ (2 * m + 1)) (ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * m + 1)) u₀)) (l₀ : ℂ) (hT : AdmissibleTypes C b T u₀ t ρ₀ l₀) :
    ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction C.le {b} A ∧
      (∀ᶠ v in cofinite, satI A v = (InductionDatumUnramifiedExponents C.le η d b v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z))) ∧
      ∀ v ∉ T.S, SplitIn C.le v → ∀ p : ∀ w, Cl (ptV k' w) → Cl (ptV k v),
        (∀ w ∈ ov C.le v, ∃ e, IsSplitCompletionIso (incl C.le) v w e ∧ p w = pull e.toRingHom) →
        isobaricSupport A v = ∑ w ∈ ov C.le v, (isobaricSupport {b} w).map (p w) := by
  have hT' := hT
  obtain ⟨hpr, h1, hm, -, -, -, -, -, -, hout⟩ := hT'
  obtain ⟨φ, hφ⟩ := exists_converseTheoremDatum_induction glob expF C hd b hb T.S hout
  obtain ⟨B, hB⟩ := BaseChangeAndInduction.bdEx k T.S _ φ
  obtain ⟨κ0, hκ⟩ := conv k m (d * b.rk) T B 2 hk h1 hm hpr
  obtain ⟨A, -, hA⟩ := hκ (constantStepAPW k κ0) (fun _ => le_rfl) φ hB
    (nice_red i1 arch twc feR glob hS hP hE hN locP monoP C hd hk hk' b hb hbad T u₀ t ρ₀ l₀ hT φ hφ _)
  have hA' : ∀ v ∉ T.S, isobaricSupport A v = (Dat C.le η d b v).bind supp ∧ (UnrS (Dat C.le η d b v) → SphI A v) :=
    fun v hv => by rw [← hφ v]; exact ⟨(hA v hv).1, (hA v hv).2.1⟩
  have hw := isWeakInduction_of_datum AutomorphicTensorProduct.places glob C hd b A T.S hA'
  have hu : AutomorphicTensorProduct.Unit {b} := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hb
  refine ⟨A, (uniW k k' d s σ η C hd A {b}).2 hu hw, hw,
    (out_sat AutomorphicTensorProduct.places glob C hd b A T.S hA').mono fun v h => h.1, fun v hv hs p hp => ?_⟩
  exact out_ex glob C hd b A T.S hA' v hv hs p hp
end Ai
end BaseChangeAndInduction
end
end
section
namespace BaseChangeAndInduction
namespace Ai
theorem typP_of_glob_of_simpleSupercuspidal : Glob → SimpleTraceFormula.SimpleSupercuspidalProperties → TypeSelectionAvoidingSplit := typeSelection_of_simpleSupercuspidalProperties
theorem automorphicInduction_mono : WeakLiftNonSplitProperties → TwistComponentsAgree → RankinSelbergTheory.Sha → GammaFactorShiftOverS := monoP
end Ai
end BaseChangeAndInduction
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem ai0 (conv : ConverseTheoremClassForm) (i1 : I1c) (ssc : SimpleTraceFormula.SimpleSupercuspidalProperties) (lemG : GammaComparisonOverExtensions) (locN : WeakLiftNonSplitProperties) (arch : Arch) (twc : TwistComponentsAgree)
    (uniW : WeakLiftUnitarity) (smoi : UnitaryIsobaricStrongMultiplicityOne) (p1 : P1) (glob : Glob) (expF : LocalExponentBounds) (feR : RankinSelbergTheory.GlobalFunctionalEquation₂) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part)
    (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) : InductionExistsSplitOrSpherical := by
  intro k k' _ _ d s σ η C hd _ _ hk hk' b hb hbad
  have typ := Ai.typeSelection_of_simpleSupercuspidalProperties glob ssc
  have mono := Ai.monoP locN twc hS
  have loc := BaseChangeAndInduction.locP glob (g1L glob expF) (g1B lemG glob p1) locN p1 AutomorphicTensorProduct.places arch twc feR
  obtain ⟨m₁, T₁, u₁, t₁, ρ₁, l₁, hT₁, -, -⟩ := typ k k' d s σ η C hd hk hk' hk hk' b ∅ hb hbad
  obtain ⟨A₁, uA₁, wA₁, sA₁, eA₁⟩ := Ai.solve conv i1 arch twc feR glob expF hS hP hE hN loc mono uniW C hd hk hk'
    b hb hbad T₁ u₁ t₁ ρ₁ l₁ hT₁
  obtain ⟨m₂, T₂, u₂, t₂, ρ₂, l₂, hT₂, hx1, hx2⟩ := typ k k' d s σ η C hd hk hk' hk hk' b {u₁, cv u₁} hb hbad
  obtain ⟨A₂, uA₂, -, sA₂, eA₂⟩ := Ai.solve conv i1 arch twc feR glob expF hS hP hE hN loc mono uniW C hd hk hk'
    b hb hbad T₂ u₂ t₂ ρ₂ l₂ hT₂
  have e : A₁ = A₂ := smoi k A₁ A₂ uA₁ uA₂ ((sA₁.and sA₂).mono fun v h => h.1.trans h.2.symm)
  obtain ⟨-, -, -, -, -, -, -, -, hS₁, -⟩ := hT₁
  obtain ⟨-, -, -, -, -, -, -, -, hS₂, -⟩ := hT₂
  refine ⟨A₁, uA₁, wA₁, fun v p hp => ?_⟩
  obtain ⟨w, hw⟩ := placesOver_nonempty C.le v
  obtain ⟨e', he', -⟩ := hp w hw
  have hs : SplitIn C.le v := splitIn_of_completionEquiv C hd he'
  by_cases h1 : v ∈ T₁.S
  · have h2 : v ∉ T₂.S := fun h2 => by
      rcases hS₁ v h1 hs with rfl | rfl <;> rcases hS₂ _ h2 hs with h | h
      · exact hx1 (by rw [← h]; simp)
      · exact hx2 (by rw [← h]; simp)
      · exact hx1 (by rw [← h]; simp)
      · exact hx2 (by rw [← h]; simp)
    rw [e]; exact eA₂ v h2 hs p hp
  · exact eA₁ v h1 hs p hp
end BaseChangeAndInduction
end
end
section
namespace BaseChangeAndInduction.Main
open RankinSelbergTheory.Main
theorem arch' : Arch := arch h2 gj0 ms
theorem twistComponentsAgree_holds : TwistComponentsAgree := twC h2
theorem archimedeanBaseChange_holds : InfinitesimalCharacterOfLifts := archimedeanBaseChange_of_godementJacquet gj0 ms
theorem infOfGam' : InfOfGam := infOfGam gj0 ms
theorem arch2' : Arch2 := arch2 gj0 ms
variable (C : ConverseTheoremClassForm)
include C
theorem ai0 : InductionExistsSplitOrSpherical := BaseChangeAndInduction.ai0 C i1c SimpleTraceFormula.simpleSupercuspidal_types gammaComparisonOverExtensions_holds locN arch' twistComponentsAgree_holds uniW isobaricStrongMultiplicityOne_holds₂ p1 glob exponentBounds_holds fe sha part ent localFactorsHaveNoPoles_holds
theorem bc0 : BC0 := BaseChangeAndInduction.bc0 C SimpleTraceFormula.simpleSupercuspidal_types gammaComparisonOverExtensions_holds locN arch' twistComponentsAgree_holds uniW p1 wOps glob exponentBounds_holds bdEx ent fe sha part localFactorsHaveNoPoles_holds
theorem cm : BCw ∧ AIw ∧ Desc ∧ WeakLiftSplitExactness := cm_all (ai0 C) (bc0 C)
theorem locBC2 : LocBC2 := BaseChangeAndInduction.locBC2 gammaComparisonOverExtensions_holds glob wOps p1 AutomorphicTensorProduct.places supercuspidalGlobalisation_holds₃ (cm C).1 (cm C).2.1
theorem localBaseChange_holds : LocalBaseChangeOfSupports := BaseChangeAndInduction.localBaseChange_of_gammaComparison gammaComparisonOverExtensions_holds glob wOps p1 AutomorphicTensorProduct.places supercuspidalGlobalisation_holds₃ (cm C).1 (cm C).2.1
end BaseChangeAndInduction.Main
end
