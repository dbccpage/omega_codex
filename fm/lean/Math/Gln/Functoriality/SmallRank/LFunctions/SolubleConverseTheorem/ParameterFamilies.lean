import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanTotallyComplex
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.SimpleSupercuspidalChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SupercuspidalTypeTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Compositum
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
variable {K : Fld} [NumberField K]
theorem eq_of_meromorphicEq_of_continuousAt {f g : ℂ → ℂ} (h : MeromorphicEq f g) {s : ℂ} (cf : ContinuousAt f s) (cg : ContinuousAt g s) : f s = g s := by
  have h1 : {x | f x = g x} ∈ 𝓝[≠] s := by
    have := (mem_codiscrete.1 h) s
    exact disjoint_principal_right.1 this |> fun t => by simpa using t
  have : (𝓝[≠] s).NeBot := inferInstance
  refine tendsto_nhds_unique (l := 𝓝[≠] s) (f := f) (cf.tendsto.mono_left nhdsWithin_le_nhds) ?_
  exact (cg.tendsto.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono (show ∀ᶠ x in 𝓝[≠] s, f x = g x from h1) fun x hx => hx.symm)
theorem fin_split (f : AutomorphicTensorProduct.Pl K → ℂ) (B U : Finset (AutomorphicTensorProduct.Pl K)) (hU : U ⊆ B) (hB : ∀ v ∉ B, f v = 1) :
    (∏ᶠ v : {v // v ∉ U}, f v) = ∏ v ∈ B \ U, f v ∧ (∏ᶠ v, f v) = (∏ v ∈ U, f v) * ∏ v ∈ B \ U, f v := by
  constructor
  · rw [finprod_subtype_eq_finprod_cond (fun v => v ∉ U) (f := f)]
    have : (∏ᶠ (i) (_ : i ∉ U), f i) = ∏ᶠ i ∈ ((B \ U : Finset _) : Set (AutomorphicTensorProduct.Pl K)), f i := by
      refine finprod_congr fun v => ?_
      by_cases h : v ∈ U
      · simp [h]
      · by_cases h' : v ∈ B
        · simp [h, h']
        · simp [h, h', hB v h']
    rw [this, finprod_mem_coe_finset]
  · rw [finprod_eq_prod_of_mulSupport_subset (s := B) f (fun v hv => by
      by_contra h
      exact hv (hB v (by simpa using h))), Finset.prod_sdiff hU |>.symm, mul_comm]
structure LocalFactorsAt (U : Finset (AutomorphicTensorProduct.Pl K)) (ψ : LocalParameterFamily K) (C : AutomorphicTensorProduct.Pl K → ℂ) (Y : AutomorphicTensorProduct.Pl K → ℂ → ℂ) : Prop where
  L : ∀ u ∈ U, ∀ s, ParameterLFactorInv (l := locOf _) (ψ u) s = 1 ∧ ParameterLFactorInv (l := locOf _) (dualP (ψ u)) s = 1
  e : ∀ u ∈ U, ∀ s, epsPsi _ (ψv u) (ψ u) s = C u * Y u s
  C0 : ∀ u ∈ U, C u ≠ 0
theorem gp (v : AutomorphicTensorProduct.Pl K) : GoodPsi (ptV K v) (ψv v) := (WeilDeligneTheory.psi'.std _).2
theorem sub_hp {a : AutomorphicTensorProduct.Pl K → ℂ} {U : Finset (AutomorphicTensorProduct.Pl K)} (h : ∀ u ∈ U, a u = 1) {x : ℂ} (hp : HasProd a x) :
    HasProd (fun v : {v // v ∉ U} => a v) x := by
  have e : Function.mulSupport a ⊆ {v | v ∉ U} := fun v hv hu => hv (h v hu)
  exact (hasProd_subtype_iff_of_mulSupport_subset e).2 hp
abbrev e0 (ψ : LocalParameterFamily K) (v : AutomorphicTensorProduct.Pl K) (s : ℂ) : ℂ := epsPsi (ptV K v) (ψv v) (ψ v) s
theorem strip {U : Finset (AutomorphicTensorProduct.Pl K)} {ψ : LocalParameterFamily K} {C : AutomorphicTensorProduct.Pl K → ℂ} {Y : AutomorphicTensorProduct.Pl K → ℂ → ℂ} (A : LocalFactorsAt U ψ C Y) {c : ℂ} {g g' E Ed : ℂ → ℂ}
    (dE : Differentiable ℂ E) (dEd : Differentiable ℂ Ed)
    (hp : ∀ s : ℂ, 2 ≤ s.re → HasProd (fun v => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹) (E s) ∧
      HasProd (fun v => (ParameterLFactorInv (l := locOf _) (dualP (ψ v)) s)⁻¹) (Ed s))
    (he : ∀ᶠ v in cofinite, ∀ s, epsPsi _ (ψv v) (ψ v) s = 1)
    (eq : MeromorphicEq E fun s => c * g s * (∏ᶠ v, epsPsi _ (ψv v) (ψ v) s) * Ed (1 - s))
    (hg : MeromorphicEq g g') {α : ℝ} (cg : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g' s) :
    (∀ s : ℂ, 2 ≤ s.re → HasProd (fun v : {v // v ∉ U} => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ U} => (ParameterLFactorInv (l := locOf _) (dualP (ψ v)) s)⁻¹) (Ed s)) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = c * (∏ u ∈ U, C u) * (∏ u ∈ U, Y u s) * g' s *
      (∏ᶠ v : {v // v ∉ U}, e0 ψ v s) * Ed (1 - s) := by
  constructor
  · intro s hs
    exact ⟨sub_hp (a := fun v => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹) (fun u hu => by simp only [(A.L u hu s).1, inv_one]) (hp s hs).1,
      sub_hp (a := fun v => (ParameterLFactorInv (l := locOf _) (dualP (ψ v)) s)⁻¹) (fun u hu => by simp only [(A.L u hu s).2, inv_one]) (hp s hs).2⟩
  · intro s h1 h2
    have hfin := Filter.eventually_cofinite.1 he
    set B : Finset (AutomorphicTensorProduct.Pl K) := U ∪ hfin.toFinset with hBd
    have hB : ∀ v ∉ B, ∀ s, epsPsi _ (ψv v) (ψ v) s = 1 := fun v hv => by
      by_contra h
      exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
    have hUB : U ⊆ B := Finset.subset_union_left
    have sp := fun s => fin_split (fun v => epsPsi _ (ψv v) (ψ v) s) B U hUB (fun v hv => hB v hv s)
    have c1 : ∀ v, Continuous (epsPsi _ (ψv v) (ψ v)) := fun v => AutomorphicRepresentationsGL.Ld.eps_cont LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out (gp v) _
    have eR : MeromorphicEq E fun s => c * (∏ u ∈ U, C u) * (∏ u ∈ U, Y u s) * g' s * (∏ v ∈ B \ U, epsPsi _ (ψv v) (ψ v) s) * Ed (1 - s) := by
      refine eq.trans ?_
      filter_upwards [hg] with s e
      rw [(sp s).2, e, Finset.prod_congr rfl fun u hu => A.e u hu s, Finset.prod_mul_distrib]
      ring
    rw [(sp s).1]
    refine eq_of_meromorphicEq_of_continuousAt eR dE.continuous.continuousAt ?_
    have cE : ContinuousAt (fun s => Ed (1 - s)) s := (dEd.continuous.comp (continuous_const.sub continuous_id)).continuousAt
    have cY : ∀ u ∈ U, Continuous (Y u) := fun u hu => by
      have e : Y u = fun s => (C u)⁻¹ * epsPsi _ (ψv u) (ψ u) s := funext fun s => by
        rw [A.e u hu s, inv_mul_cancel_left₀ (A.C0 u hu)]
      rw [e]
      exact continuous_const.mul (c1 u)
    have c2 : ContinuousAt (fun s => ∏ u ∈ U, Y u s) s := (continuous_finsetProd _ fun u hu => cY u hu).continuousAt
    have c3 : ContinuousAt (fun s => ∏ v ∈ B \ U, epsPsi _ (ψv v) (ψ v) s) s := (continuous_finsetProd _ fun u _ => c1 u).continuousAt
    exact (((continuousAt_const.mul c2).mul (cg s h1 h2)).mul c3).mul cE
def parameterFamilyDatum (U : Finset (AutomorphicTensorProduct.Pl K)) {φ : LocalParameterFamily K} {m : ℕ} (hdim : ∀ v, parameterDim (l := locOf _) (φ v) = m)
    (hu : ∀ᶠ v in cofinite, Unr (l := locOf _) (φ v)) {D : ∀ v, Multiset (Cl (ptV K v))} (hD : ∀ v, IsLocalDatumOfParameter _ (ψv v) (φ v) (D v)) : CD U m :=
  ⟨D, fun v _ => ⟨(hD v).1, (hD v).2.1.trans (hdim v)⟩, ⟨1, hu.mono fun v h a ha => (hD v).2.2.2.2.2.2.1 h a ha⟩⟩
theorem loc_eq {φ : LocalParameterFamily K} {D : ∀ v, Multiset (Cl (ptV K v))} (hD : ∀ v, IsLocalDatumOfParameter _ (ψv v) (φ v) (D v)) {U : Finset (AutomorphicTensorProduct.Pl K)} {n : ℕ} (hn : 0 < n)
    (τ : Cusp K (Fin n)) (tmp : ∀ v, ∀ a ∈ τ.par (ptV K v), a.2 = 0) {P Pd : ∀ v, Cl (ptV K v) → Polynomial ℂ} {ε : ∀ v, Cl (ptV K v) → ℂ → ℂ}
    (hl : ∀ v ∉ U, ∀ a ∈ D v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (P v a) (Pd v a) (ε v a)) (v : AutomorphicTensorProduct.Pl K) (hv : v ∉ U) (s : ℂ) :
    ((D v).map fun a => evq v (P v a) s).prod = ParameterLFactorInv (l := locOf _) (tenP (l := locOf _) (τ.par (ptV K v)) (φ v)) s ∧
    ((D v).map fun a => evq v (Pd v a) s).prod = ParameterLFactorInv (l := locOf _) (dualP (tenP (l := locOf _) (τ.par (ptV K v)) (φ v))) s ∧
    ((D v).map fun a => ε v a s).prod = epsPsi _ (ψv v) (tenP (l := locOf _) (τ.par (ptV K v)) (φ v)) s := by
  have G := BaseChangeAndInduction.Main.glob K n τ v hn
  exact (hD v).2.2.2.2.2.2.2 n (τ.loc v) hn G.1 G.2.1 (tmp v) (P v) (Pd v) (ε v) (hl v hv) s
theorem close {φ : LocalParameterFamily K} {D : ∀ v, Multiset (Cl (ptV K v))} (hD : ∀ v, IsLocalDatumOfParameter _ (ψv v) (φ v) (D v)) {U : Finset (AutomorphicTensorProduct.Pl K)} {n : ℕ} (hn : 0 < n)
    (τ : Cusp K (Fin n)) (tmp : ∀ v, ∀ a ∈ τ.par (ptV K v), a.2 = 0) {P Pd : ∀ v, Cl (ptV K v) → Polynomial ℂ} {ε : ∀ v, Cl (ptV K v) → ℂ → ℂ}
    (hl : ∀ v ∉ U, ∀ a ∈ D v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (P v a) (Pd v a) (ε v a)) {ψ : LocalParameterFamily K}
    (hψ : ∀ v, ψ v = tenP (l := locOf _) (τ.par (ptV K v)) (φ v)) {E Ed : ℂ → ℂ}
    (st : ∀ s : ℂ, 2 ≤ s.re → HasProd (fun v : {v // v ∉ U} => (ParameterLFactorInv (l := locOf _) (ψ v) s)⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ U} => (ParameterLFactorInv (l := locOf _) (dualP (ψ v)) s)⁻¹) (Ed s)) :
    (∀ s : ℂ, 2 ≤ s.re → HasProd (fun v : {v // v ∉ U} => ((D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ U} => ((D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
    ∀ s : ℂ, (∏ᶠ v : {v // v ∉ U}, ((D v).map fun a => ε v a s).prod) = ∏ᶠ v : {v // v ∉ U}, e0 ψ v s := by
  have L := loc_eq hD hn τ tmp hl
  refine ⟨fun s hs => ⟨?_, ?_⟩, fun s => finprod_congr fun v => ?_⟩
  · convert (st s hs).1 using 2 with v
    rw [(L v.1 v.2 s).1, hψ]
  · convert (st s hs).2 using 2 with v
    rw [(L v.1 v.2 s).2.1, hψ]
  · rw [(L v.1 v.2 s).2.2, e0, hψ]
theorem pick {N : Fld} [NumberField N] (B : Set (AutomorphicTensorProduct.Pl K)) (hB : B.Finite) :
    ∃ p : AutomorphicTensorProduct.Pl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0, SplitIn (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p ∧ ∀ w : AutomorphicTensorProduct.Pl K, und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p → w ∉ B := by
  obtain ⟨p, hp, hq⟩ := ((splInf_le (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N)).sdiff (hB.image (und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K)))).nonempty
  exact ⟨p, hp, fun w hw hb => hq ⟨w, hb, hw⟩⟩
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isobaricCentralCharacter_at_embedding sum_fst sum_snd abs_re_isobaricEmbeddingParameter_lt_half unitary_isobaricCentralCharacter isTotallyComplex_extension₂)
theorem split_sub {F K N : Fld} [NumberField F] [NumberField K] [NumberField N] (h : F ≤ K) (hN : K ≤ N) {p : AutomorphicTensorProduct.Pl UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0}
    (hs : SplitIn (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p) {v : AutomorphicTensorProduct.Pl F} (hv : und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) v = p) : SplitIn h v := by
  refine (Q.splitIn_iff h v).2 fun P hP e => ?_
  have e' : P.under (𝓞 UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0) = p.asIdeal := by rw [← hv]; exact BaseChangeAndInduction.CompositumBaseChange.under_eq_placeUnder_asIdeal _ e
  have := (Q.splitIn_iff (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le N) p).1 hs P hP e'
  exact (inf_le_inf_left _ (Gal_anti (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F))).trans (this.trans (Gal_anti hN))
variable {K : Fld} [NumberField K]
theorem centralCharacter_complex_place [IsTotallyComplex K] (π : CF K) {E : CP K → Fin π.rk → ℤ × ℂ} (hE : ∀ w, π.f.parC w = Finset.univ.val.map (E w)) (w : CP K) (x : ℂˣ) :
    ((BaseChangeAndInduction.LocalBaseChange₃.omI ({π} : Isob K)).co w x : ℂ) = chC (∑ i, (E w i).1) (∑ i, (E w i).2) x := by
  have e : BaseChangeAndInduction.pE ({π} : Isob K) w.1.embedding = Finset.univ.val.map (E w) := by
    rw [← hE, ← BaseChangeAndInduction.Ar.embeddingParam_embedding₂]; simp [BaseChangeAndInduction.pE]
  rw [← sum_fst, ← sum_snd, ← e, ← isobaricCentralCharacter_at_embedding]
  rw [co_eq]
  congr 2
  unfold iE
  exact (embeddingCases_complex _ (fun w => iC w x) _ w).symm
theorem small_E [IsTotallyComplex K] (π : CF K) (hu : π.f.Unitary) {E : CP K → Fin π.rk → ℤ × ℂ} (hE : ∀ w, π.f.parC w = Finset.univ.val.map (E w)) :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ ∀ w i, |(E w i).2.re| ≤ α := by
  have uS : AutomorphicTensorProduct.Unit ({π} : Isob K) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hu
  have sm : ∀ p : CP K × Fin π.rk, |(E p.1 p.2).2.re| < 1 / 2 := fun p => by
    refine abs_re_isobaricEmbeddingParameter_lt_half uS p.1.1.embedding _ ?_
    have e : BaseChangeAndInduction.pE ({π} : Isob K) p.1.1.embedding = Finset.univ.val.map (E p.1) := by
      rw [← hE, ← BaseChangeAndInduction.Ar.embeddingParam_embedding₂]; simp [BaseChangeAndInduction.pE]
    rw [e]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ p.2)
  obtain ⟨α, a0, a1, aB⟩ := TotallyRealFunctoriality.InductionCentralCharacter.ex_alpha _ sm
  exact ⟨α, a0, a1, fun w i => aB (w, i)⟩
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isobaricCentralCharacter_at_embedding sum_fst sum_snd abs_re_isobaricEmbeddingParameter_lt_half unitary_isobaricCentralCharacter isTotallyComplex_extension₂)
open TotallyRealFunctoriality (TwS IsNiceForAllTwists ArchFE TpA)
variable {K : Fld} [NumberField K]
theorem arith (c c₀ a b g x y : ℂ) (h : c₀ ≠ 0) : c * a * b * g * x * y = c * (1 / c₀) * a * b * (c₀ * g) * x * y := by
  field_simp
theorem monomialLocalFactor_choice_rank_ge_three (hM : MonomialLocalFactor) (U : Finset (AutomorphicTensorProduct.Pl K)) (φ : LocalParameterFamily K) (hU : ∀ u ∈ U, Unr (l := locOf _) (φ u)) {n : ℕ} (hn : 2 ≤ n) (t : ∀ u : AutomorphicTensorProduct.Pl K, SimpleTraceFormula.SimpleSupercuspidalType u n) :
    ∃ (C : AutomorphicTensorProduct.Pl K → ℂ) (f : AutomorphicTensorProduct.Pl K → ℤ), (∀ u ∈ U, C u ≠ 0) ∧ ∀ u ∈ U, ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → (t u).In ρ l →
      (∀ a ∈ tenP (l := locOf _) (rec' (ptV K u) _ ρ) (φ u), ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV K u) _ ρ) (φ u)) s = C u * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u := by
  have e : ∀ u : AutomorphicTensorProduct.Pl K, ∃ (c : ℂ) (f : ℤ), (u ∈ U → c ≠ 0) ∧ (u ∈ U → ∀ (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good → (t u).In ρ l →
      (∀ a ∈ tenP (l := locOf _) (rec' (ptV K u) _ ρ) (φ u), ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (rec' (ptV K u) _ ρ) (φ u)) s = c * (l * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f) := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨c, f, c0, H⟩ := (hM K u (φ u) (hU u hu)).1 n (t u) hn
      exact ⟨c, f, fun _ => c0, fun _ => H⟩
    · exact ⟨1, 0, fun h => absurd h hu, fun h => absurd h hu⟩
  choose C f h0 h1 using e
  exact ⟨C, f, h0, h1⟩
theorem converseRankGeThree_of_hypotheses (hCP : CogdellPiatetskiShapiroConverseUnitary) (hP : CvP) (hD : SmallParameterDatumExists) (hT : TpS) (hG : GlobalFunctionalEquationOfPair) (hM : MonomialLocalFactor) (hS : SupportsToSystems) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hS0 : SimpleTraceFormula.SimpleSupercuspidalProperties) (hTw : TwF) : ConverseRankGeThree := by
  intro K K₁ _ _ p s σ η C hp F _ h S S₁ Θ hTC hAdm hU hS₁ hW hFl hrk hR T
  have tcF : IsTotallyComplex F := (hTw.2.2.2.2.2.1 F).2.2 hTC
  have tcK : IsTotallyComplex K := isTotallyComplex_extension₂ h tcF
  obtain ⟨φ, hφ, -, -⟩ := hP K K₁ p s σ η C hp F h S S₁ Θ hAdm hU hS₁ hW hFl
  have hsy : IsCharacterSystem K S.rk Θ := by
    have e : rank S₁ = S.rk := by
      have := ((BaseChangeAndInduction.Main.wOps K K₁ C.le {S} {S} S₁ S₁).2 hW).2.1
      simpa [rank] using this
    exact e ▸ hFl.1
  obtain ⟨⟨m, π⟩, hm⟩ := S
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have : 3 ≤ m := hrk; omega⟩
  have hn2 : 2 ≤ n := by have : 3 ≤ n + 1 := hrk; omega
  have hn0 : 0 < n := by omega
  set S : CF K := ⟨⟨n + 1, π⟩, hm⟩ with hSd
  obtain ⟨E, iE', pE'⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 π
  obtain ⟨α, a0, a1, aB⟩ := small_E S hU pE'
  have uS : AutomorphicTensorProduct.Unit ({S} : Isob K) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hU
  obtain ⟨𝒲, c₀, c₀0, fam, H⟩ := hC K n (fun w i => (E w i).1) (fun w i => (E w i).2) α (BaseChangeAndInduction.LocalBaseChange₃.omI {S}) hn0 (unitary_isobaricCentralCharacter uS) aB a1 (centralCharacter_complex_place S pE')
  have tn : ∀ u : AutomorphicTensorProduct.Pl K, Nonempty (SimpleTraceFormula.SimpleSupercuspidalType u n) := fun u => by
    obtain ⟨t, -⟩ := Ai.SimpleSupercuspidalChoice.exists_cuspidal_class_of_simpleSupercuspidalType hS0 K u hn0
    exact ⟨t⟩
  have t := fun u => (tn u).some
  obtain ⟨N, _, hKN, hN⟩ := hT K hAdm tcK
  obtain ⟨c, c0, HG⟩ := hG F K h tcF ((n + 1) * n)
  have hB : ({v | ¬ Unr (l := locOf _) (φ v)} ∪ (T : Set (AutomorphicTensorProduct.Pl K))).Finite := (Filter.eventually_cofinite.1 hφ.2).union T.finite_toSet
  obtain ⟨p₀, sp, hpB⟩ := pick (N := N) _ hB
  set U : Finset (AutomorphicTensorProduct.Pl K) := ov (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀ with hUd
  have mU : ∀ {w : AutomorphicTensorProduct.Pl K}, w ∈ U ↔ und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p₀ := BaseChangeAndInduction.mem_placesOver₆
  have unU : ∀ u ∈ U, Unr (l := locOf _) (φ u) := fun u hu => by
    by_contra hc
    exact hpB u (mU.1 hu) (Or.inl hc)
  have dUT : Disjoint U T := Finset.disjoint_left.2 fun u hu ht => hpB u (mU.1 hu) (Or.inr ht)
  obtain ⟨u₀, hu₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀
  obtain ⟨v₀, hv₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) p₀
  have neU : U.Nonempty := ⟨u₀, mU.2 hu₀⟩
  have spv : SplitIn h v₀ := split_sub h hKN sp hv₀
  have overU : ∀ w, und h w = v₀ → w ∈ U := fun w hw => mU.2 (by
    rw [← hv₀, ← hw]; exact AutomorphicTensorProduct.placeUnder_trans (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) h w)
  obtain ⟨C₁, f, hC₁, hmon⟩ := monomialLocalFactor_choice_rank_ge_three hM U φ unU hn2 t
  have exD : ∀ v, ∃ D, IsLocalDatumOfParameter _ (ψv v) (φ v) D := fun v => hD _ _ _ (gp v) (hφ.1 v).1
  choose D hDD using exD
  have dimS : ∀ v, parameterDim (l := locOf _) (φ v) = n + 1 := fun v => (hφ.1 v).2.2.1
  let φD : CD U (n + 1) := parameterFamilyDatum U dimS hφ.2 hDD
  have nice : IsNiceForAllTwists t φD 𝒲 2 := by
    refine ⟨c * (1 / c₀) * ∏ u ∈ U, C₁ u, f, mul_ne_zero (mul_ne_zero c0 (one_div_ne_zero c₀0)) (Finset.prod_ne_zero_iff.2 hC₁), fun ρ l hTw' => ?_⟩
    have cu : ∀ w, und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p₀ → Cu (localComponentClass ρ w) := fun w hw =>
      ⟨_, _, TotallyRealFunctoriality.supercuspidal_of_simpleType hn0 (t w) (BaseChangeAndInduction.Main.glob _ _ ρ w hn0).1 (hTw'.2 w (mU.2 hw)), rfl⟩
    let σ' : CF K := cf ρ hn0
    have tpE : TpE σ' := hN p₀ σ' sp hTw'.1 cu
    have rl : RealizesInducedTensor F h S Θ σ' := hR σ' hTw'.1 rfl tpE.1
    obtain ⟨Aρ, iρ, pρ⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 ρ
    have tmp : ∀ w i, (Aρ w i).2.re = 0 := fun w i => tpE.2.1.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq ρ w _).2 rfl) (Aρ w i) (by
      rw [pρ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    have Hm := fun u (hu : u ∈ U) => hmon u hu (ρ.loc u) (l u) (BaseChangeAndInduction.Main.glob _ _ ρ u hn0).1 (hTw'.2 u hu)
    have nc := HG S σ' Θ φ 0 0 _ _ 0 0 _ _ rfl hU hTw'.1 hsy hφ tpE rl iE' iρ ⟨v₀, spv, fun w hw a ha => (Hm w (overU w hw)).1 a ha⟩
    obtain ⟨Ee, Ed, dE, pE₁, dEd, pEd, hpr, he, heq⟩ := nc
    obtain ⟨g₀, fe, eg⟩ := H ρ 0 0 _ _ hTw'.1 tpE.2.1 iρ
    let Γ : ℂ → ℂ := gI (fun w i => (E w i).1) (fun w i => (E w i).2) (fun w i => (Aρ w i).1) (fun w i => (Aρ w i).2)
    have cΓ : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt Γ s := fun s h1 h2 => by
      have := TotallyRealFunctoriality.InductionCentralCharacter.G_cont (fun w i => (Aρ w i).1) (fun w i => (Aρ w i).2) (fun w i => (E w i).1) (fun w i => (E w i).2) tmp aB s h1 h2
      refine this.congr (Eventually.of_forall fun s => ?_)
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (Aρ w i).1, add_comm (Aρ w i).2]
    have cg : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt (fun s => c₀ * Γ s) s := fun s a b => continuousAt_const.mul (cΓ s a b)
    have fe' : ArchFE 𝒲 ρ α (fun s => c₀ * Γ s) := TotallyRealFunctoriality.InductionCentralCharacter.archFE_congr_of_meromorphic_eq fe cg eg
    have AU' : LocalFactorsAt U (tp σ' φ) C₁ (fun u s => (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) :=
      ⟨fun u hu s => (hM K u (φ u) (unU u hu)).2.2 _ (Hm u hu).1 s, fun u hu s => (Hm u hu).2 s, hC₁⟩
    have st := strip AU' dE dEd hpr he heq (MeromorphicEq.of_eq fun _ => rfl) cΓ
    refine ⟨α, fun s => c₀ * Γ s, Ee, Ed, a0, a1, fe', dE, pE₁, dEd, pEd, fun P Pd ε hl => ?_⟩
    have cl := close hDD hn0 ρ tpE.2.2 hl (ψ := tp σ' φ) (fun _ => rfl) st.1
    refine ⟨cl.1, fun s h1 h2 => ?_⟩
    have e1 : (∏ᶠ v : {v // v ∉ U}, ((φD.D v).map fun a => ε v a s).prod) = _ := cl.2 s
    rw [e1, st.2 s h1 h2]
    exact arith _ _ _ _ _ _ _ c₀0
  obtain ⟨A, -, hA⟩ := hCP K n U t φD (BaseChangeAndInduction.LocalBaseChange₃.omI {S}) 𝒲 2 hn2 neU (unitary_isobaricCentralCharacter uS)
    (fun v _ => ⟨(hDD v).2.2.1, (hDD v).2.2.2.2.2.1 (hφ.1 v).2.1⟩) fam nice
  exact ⟨U, A, dUT, fun P hP hv => hS K (n + 1) Θ φ A _ (D _) hsy hφ (hDD _) (hA _ hv) P hP rfl⟩
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
section
variable {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (b : l.Irr)
theorem tensor_singleton_cons (a : l.Irr × ℝ) (φ : l.Par) : tenP ({(b, 0)} : l.Par) (a ::ₘ φ) = (l.ten b a.1).map (fun c => (c, 0 + a.2)) + tenP ({(b, 0)} : l.Par) φ := by
  simp [tenP]
include L
theorem dim_tensor_singleton (φ : l.Par) : parameterDim (tenP ({(b, 0)} : l.Par) φ) = l.dim b * parameterDim φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [tenP, parameterDim]
  | cons a φ ih =>
    rw [tensor_singleton_cons]
    have d := L.dimTensor b a.1
    simp only [parameterDim, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, Function.comp_def] at ih d ⊢
    rw [ih, d, mul_add]
theorem sum_dim_mul_exponent_tensor_singleton (φ : l.Par) : ((tenP ({(b, 0)} : l.Par) φ).map fun a => (l.dim a.1 : ℝ) * a.2).sum = l.dim b * (φ.map fun a => (l.dim a.1 : ℝ) * a.2).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp [tenP]
  | cons a φ ih =>
    rw [tensor_singleton_cons]
    have d : (((l.ten b a.1).map fun c => (l.dim c : ℝ)).sum) = l.dim b * l.dim a.1 := by
      have := L.dimTensor b a.1
      have e := congrArg (Nat.cast : ℕ → ℝ) this
      rw [Nat.cast_multiset_sum, Multiset.map_map, Nat.cast_mul] at e
      simpa [Function.comp_def] using e
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, Function.comp_def, zero_add]
    rw [ih, Multiset.sum_map_mul_right, d]
    ring
theorem unramified_tensor_singleton (hb : l.unr b) {φ : l.Par} (h : Unr φ) : Unr (tenP ({(b, 0)} : l.Par) φ) := by
  intro a ha
  simp only [tenP, Multiset.singleton_bind, Multiset.mem_bind, Multiset.mem_map] at ha
  obtain ⟨a', ha', c, hc, rfl⟩ := ha
  obtain ⟨c', e, u, -⟩ := L.unramifiedTensor₂ b a'.1 hb (h a' ha')
  rw [e, Multiset.mem_singleton] at hc
  rw [hc]
  exact u
end
variable {K : Fld} [NumberField K]
theorem par_char (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (χ : Hecke K) (hu : UH χ) (v : AutomorphicTensorProduct.Pl K) : ∃ b : (locOf (ptV K v)).Irr, χ.cusp.par (ptV K v) = ({(b, 0)} : (locOf (ptV K v)).Par) := by
  obtain ⟨b, u, hb⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.exists_parQ_eq_singleton (x := ptV K v) LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out (χ.loc_cont v)
  have hn := LocalCoefficients.PrincipalSeriesSegments.par_norm (χ.loc_cont v) hb (SymplecticTransfer.unif v)
  have h1 : ‖((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ)‖ = 1 := BaseChangeAndInduction.norm_localCharacter_eq_one hu v _
  have q1 : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have n1 : ‖(SymplecticTransfer.unif v).val‖ = (SymplecticTransfer.qv v)⁻¹ := SymplecticTransfer.norm_unif v
  have h2 : ((SymplecticTransfer.qv v)⁻¹ : ℝ) ^ u = 1 := by
    rw [← n1]
    exact hn.symm.trans h1
  have q0 : (0 : ℝ) < (SymplecticTransfer.qv v)⁻¹ := inv_pos.2 (by linarith)
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow q0, Real.log_one, Real.log_inv] at h3
  have l1 : Real.log (SymplecticTransfer.qv v) ≠ 0 := (Real.log_pos q1).ne'
  have u0 : u = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (neg_eq_zero.1 h) l1
  refine ⟨(b, 0), ?_⟩
  rw [show χ.cusp.par (ptV K v) = parameterOfQuasicharacter _ (χ.loc v) from TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) χ, hb, u0]
  rfl
theorem hq_eq (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hW : WsA) (χ : Hecke K) (v : AutomorphicTensorProduct.Pl K) : LocalLanglandsCorrespondence.hq χ (ptV K v).P = chP _ (χ.cusp.par (ptV K v)) := by
  have e := ((hW K (CMBaseChange.heckeCharIsobaric χ) 0).2.2.2.2.1 χ).2
  rw [← e]
  unfold wS
  rw [dif_pos (ptV K v).max]
  have := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_point (ptV K v) (CMBaseChange.heckeCharIsobaric χ)
  refine this.trans ?_
  simp [LocalLanglandsCorrespondence.wI, LocalLanglandsCorrespondence.parI, CMBaseChange.heckeCharIsobaric]
  rfl
theorem isPar_twist_unitary_character (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hW : WsA) {lam : Hecke K} (hu : UH lam) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {φ : LocalParameterFamily K} (h : IsPar m Θ φ) :
    IsPar m (Θ * LocalLanglandsCorrespondence.hq lam) (tp (cf lam.cusp one_pos) φ) := by
  have LW := fun x => LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out.laws x
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := par_char Z lam hu v
    have e : tp (cf lam.cusp one_pos) φ v = tenP (l := locOf _) ({(b, 0)} : (locOf (ptV K v)).Par) (φ v) := by
      show tenP (l := locOf _) (lam.cusp.par (ptV K v)) (φ v) = _
      rw [hb]
    obtain ⟨h1, h2, h3, h4⟩ := h.1 v
    have d1 : (locOf (ptV K v)).dim b = 1 := by
      have := (LocalCoefficients.Det.parOps Z 1 (ptV K v) lam.cusp).2.2.2.2.1
      rw [hb] at this
      simpa [parameterDim] using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e]
      exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.smP_tenP (fun a ha => by rw [show a = (b, 0) from Multiset.mem_singleton.1 ha]) h1
    · rw [e]
      have h5 : ((φ v).map fun a => ((locOf (ptV K v)).dim a.1 : ℝ) * a.2).sum = 0 := h2
      exact (sum_dim_mul_exponent_tensor_singleton (LW _) b (φ v)).trans (by rw [h5, mul_zero])
    · rw [e]
      exact (dim_tensor_singleton (LW _) b (φ v)).trans (by rw [d1, one_mul, h3])
    · show chP _ (tenP (l := locOf _) (lam.cusp.par (ptV K v)) (φ v)) = _
      rw [LocalLanglandsCorrespondence.recs.chP_tenP, h4, Pi.mul_apply, hq_eq Z hW, mul_comm]
  · have e1 : ∀ᶠ v in cofinite, (lam.cusp.loc v).Sph := by
      exact (BaseChangeAndInduction.Main.glob K 1 lam.cusp (Classical.arbitrary _) one_pos).2.2.2.2.2.2.2.2.2.2.2.2
    filter_upwards [e1, h.2] with v s u
    obtain ⟨b, hb⟩ := par_char Z lam hu v
    have u1 := (LocalCoefficients.Det.parOps Z 1 (ptV K v) lam.cusp).2.2.2.2.2.1.1 s
    rw [hb] at u1
    show Unr (l := locOf _) (tenP (l := locOf _) (lam.cusp.par (ptV K v)) (φ v))
    rw [hb]
    exact unramified_tensor_singleton (LW _) b (u1 _ (Multiset.mem_singleton_self _)) u
theorem tempered_hecke_character (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) [IsTotallyComplex K] {χ : Hecke K} (hu : UH χ) {e t l r} (hi : AtInf χ e t l r) : TpE (cf χ.cusp one_pos) := by
  have uc : χ.cusp.Unitary := (Hecke.unitary_iff _).2 hu
  have tm : ∀ v, ∀ a ∈ (cf χ.cusp one_pos).f.par (ptV K v), a.2 = 0 := fun v a ha => by
    obtain ⟨b, hb⟩ := par_char Z χ hu v
    have h1 : a ∈ χ.cusp.par (ptV K v) := ha
    rw [hb] at h1
    rw [show a = (b, 0) from Multiset.mem_singleton.1 h1]
  refine ⟨(AutomorphicTensorProduct.sph_ev I {cf χ.cusp one_pos}).mono fun v s => ?_, ⟨fun w => ?_, fun w φ hφ a ha => ?_⟩, tm⟩
  · have s' := AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 s
    exact ((LocalLanglandsCorrespondence.uniP_of_in I Z K (cf χ.cusp one_pos) v uc).2.2.2 s').2 (tm v)
  · exact (IsEmpty.false w).elim
  · have e1 := (LocalHarmonicAnalysis.parC_jC_iff_eq χ.cusp w φ).1 hφ
    rw [e1, Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 χ w (l w) (r w * Complex.I) (hi.2 w), Multiset.mem_singleton] at ha
    rw [ha]
    simp
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isobaricCentralCharacter_at_embedding sum_fst sum_snd abs_re_isobaricEmbeddingParameter_lt_half unitary_isobaricCentralCharacter isTotallyComplex_extension₂)
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
variable {K : Fld} [NumberField K]
theorem ram_loc (w : AutomorphicTensorProduct.Pl K) : ∃ η : Chr (ptV K w), Continuous η ∧ IsOfFinOrder η ∧ ∃ y : (ptV K w).Kˣ, ‖(y : (ptV K w).K)‖ = 1 ∧ η y ≠ 1 := by
  obtain ⟨η, c, e, u, o, n⟩ := AutomorphicTensorProduct.exists_ramified_quadratic_character (ptV K w)
  refine ⟨η, c, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, e⟩, u, ?_, n⟩
  have e1 : ‖(u : (ptV K w).K)‖ = SymplecticTransfer.qv (ptV K w).v ^ (-WeilDeligneTheory.F.od u) := SymplecticTransfer.norm_of_val (ptV K w).v (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ u)
  rw [e1, o]
  simp
theorem monomialLocalFactor_choice_rank_two (hM : MonomialLocalFactor) (U : Finset (AutomorphicTensorProduct.Pl K)) (φ : LocalParameterFamily K) (hU : ∀ u ∈ U, Unr (l := locOf _) (φ u)) (lam : Hecke K)
    (hr : ∀ u ∈ U, ∃ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 ∧ lch lam u y ≠ 1) :
    ∃ (C : AutomorphicTensorProduct.Pl K → ℂ) (f : AutomorphicTensorProduct.Pl K → ℤ), (∀ u ∈ U, C u ≠ 0) ∧ ∀ u ∈ U, ∀ μ : Chr (ptV K u), Continuous μ → (∀ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 → μ y = 1) →
      (∀ a ∈ tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam u * μ)) (φ u), ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam u * μ)) (φ u)) s = C u * ((μ (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u := by
  have e : ∀ u : AutomorphicTensorProduct.Pl K, ∃ (c : ℂ) (f : ℤ), (u ∈ U → c ≠ 0) ∧ (u ∈ U → ∀ μ : Chr (ptV K u), Continuous μ → (∀ y : (ptV K u).Kˣ, ‖(y : (ptV K u).K)‖ = 1 → μ y = 1) →
      (∀ a ∈ tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam u * μ)) (φ u), ¬ IsUnramifiedIrreducible a.1.1) ∧
      ∀ s, epsPsi _ (ψv u) (tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam u * μ)) (φ u)) s = c * ((μ (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f) := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨c, f, c0, H⟩ := (hM K u (φ u) (hU u hu)).2.1 (lch lam u) (lam.loc_cont u) (hr u hu)
      exact ⟨c, f, fun _ => c0, fun _ => H⟩
    · exact ⟨1, 0, fun h => absurd h hu, fun h => absurd h hu⟩
  choose C f h0 h1 using e
  exact ⟨C, f, h0, h1⟩
theorem parameter_hecke_mul (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (lam μ : Hecke K) (v : AutomorphicTensorProduct.Pl K) (ψ : Par (ptV K v)) :
    tenP (l := locOf _) ((lam.mul μ).cusp.par (ptV K v)) ψ = tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam v * lch μ v)) ψ ∧
    tenP (l := locOf _) ((lam.mul μ).cusp.par (ptV K v)) ψ = tenP (l := locOf _) (μ.cusp.par (ptV K v)) (tenP (l := locOf _) (lam.cusp.par (ptV K v)) ψ) := by
  have e : (lam.mul μ).cusp.par (ptV K v) = parameterOfQuasicharacter _ (lch lam v * lch μ v) := by
    rw [show (lam.mul μ).cusp.par (ptV K v) = parameterOfQuasicharacter _ ((lam.mul μ).loc v) from TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) _]
    exact congrArg _ (BaseChangeAndInduction.localCharacter_mul lam μ v)
  refine ⟨by rw [e], ?_⟩
  have L := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems.out.laws (ptV K v)
  rw [e, ← L.tensorAssoc₂, show lam.cusp.par (ptV K v) = parameterOfQuasicharacter _ (lch lam v) from TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) _,
    show μ.cusp.par (ptV K v) = parameterOfQuasicharacter _ (lch μ v) from TotallyRealFunctoriality.ArtinLocalParameters₃.char_par' Z (ptV K v) _, LocalCoefficients.PrincipalSeriesSegments.par_mul (μ.loc_cont v) (lam.loc_cont v)]
  exact congrArg (fun c => tenP (l := locOf _) (parameterOfQuasicharacter (ptV K v) c) ψ) (mul_comm (lch lam v) (lch μ v))
theorem mul_character_mul_inv_character (lam : Hecke K) {P : Ideal Zb} (hP : P.IsMaximal) {m : ℕ} {θ : G → ℂ} (h : LocalLanglandsCorrespondence.IC (PolarisedDeformation.pt K P hP) m θ) :
    θ * LocalLanglandsCorrespondence.hq lam P * LocalLanglandsCorrespondence.hq (lam.pow (-1)) P = θ := by
  have G0 := LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m 0 θ 0
  have e1 := (G0.1 h).2.2.2.2.2.2.2
  have e2 := (G0.2.2.2.2.1 (lch lam (PolarisedDeformation.pt K P hP).v) (lch (lam.pow (-1)) (PolarisedDeformation.pt K P hP).v) (lam.loc_cont _)).2.1
  unfold LocalLanglandsCorrespondence.hq
  rw [dif_pos hP, dif_pos hP, mul_assoc]
  have e0 : ∀ w : AutomorphicTensorProduct.Pl K, lch lam w * lch (lam.pow (-1)) w = 1 := fun w => by
    rw [BaseChangeAndInduction.QuadraticBaseChangeDatum.localChar_inv]
    exact mul_inv_cancel (lch lam w)
  have e3 := e0 (PolarisedDeformation.pt K P hP).v
  have e4 := (congrArg (chQ (PolarisedDeformation.pt K P hP)) e3).symm.trans e2
  refine Eq.trans ?_ e1
  exact congrArg (θ * ·) e4.symm
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter Complex
open scoped Classical Pointwise Topology
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv.ParameterFamilies
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (isobaricCentralCharacter_at_embedding sum_fst sum_snd abs_re_isobaricEmbeddingParameter_lt_half unitary_isobaricCentralCharacter isTotallyComplex_extension₂)
attribute [local instance] LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
theorem converseRankTwo_of_hypotheses (IE : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hCP : CogdellPiatetskiShapiroRankTwoUnitary) (hPS : BaseChangeAndInduction.PSC) (hP : CvP) (hD : SmallParameterDatumExists) (hG : GlobalFunctionalEquationOfPair) (hM : MonomialLocalFactor) (hS : SupportsToSystems) (hX : FiniteOrderCharactersWithComponents) (hW : WsA)
    (hY : SyA) (hTw : TwF) : ConverseRankTwo := by
  intro K K₁ _ _ p s σ η C hp F _ h S S₁ Θ hTC hAdm hU hS₁ hWB hFl hrk hR T
  have tcF : IsTotallyComplex F := (hTw.2.2.2.2.2.1 F).2.2 hTC
  have tcK : IsTotallyComplex K := isTotallyComplex_extension₂ h tcF
  obtain ⟨φ, hφ, -, -⟩ := hP K K₁ p s σ η C hp F h S S₁ Θ hAdm hU hS₁ hWB hFl
  have hsy : IsCharacterSystem K S.rk Θ := by
    have e : rank S₁ = S.rk := by
      have := ((BaseChangeAndInduction.Main.wOps K K₁ C.le {S} {S} S₁ S₁).2 hWB).2.1
      simpa [rank] using this
    exact e ▸ hFl.1
  obtain ⟨⟨m, π⟩, hm⟩ := S
  obtain rfl : m = 2 := hrk
  set S : CF K := ⟨⟨2, π⟩, hm⟩ with hSd
  obtain ⟨E, iE', pE'⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 π
  obtain ⟨α, a0, a1, aB⟩ := small_E S hU pE'
  have uS : AutomorphicTensorProduct.Unit ({S} : Isob K) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hU
  obtain ⟨c, c0, HG⟩ := hG F K h tcF (2 * 1)
  have hB : ({v | ¬ Unr (l := locOf _) (φ v)} ∪ (T : Set (AutomorphicTensorProduct.Pl K))).Finite := (Filter.eventually_cofinite.1 hφ.2).union T.finite_toSet
  obtain ⟨p₀, sp, hpB⟩ := pick (N := K) _ hB
  set U : Finset (AutomorphicTensorProduct.Pl K) := ov (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀ with hUd
  have mU : ∀ {w : AutomorphicTensorProduct.Pl K}, w ∈ U ↔ und (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) w = p₀ := BaseChangeAndInduction.mem_placesOver₆
  have unU : ∀ u ∈ U, Unr (l := locOf _) (φ u) := fun u hu => by
    by_contra hc
    exact hpB u (mU.1 hu) (Or.inl hc)
  have dUT : Disjoint U T := Finset.disjoint_left.2 fun u hu ht => hpB u (mU.1 hu) (Or.inr ht)
  obtain ⟨u₀, hu₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) p₀
  obtain ⟨v₀, hv₀⟩ := AutomorphicTensorProduct.exists_placeUnder_eq (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) p₀
  have neU : U.Nonempty := ⟨u₀, mU.2 hu₀⟩
  have spv : SplitIn h v₀ := split_sub h le_rfl sp hv₀
  have overU : ∀ w, und h w = v₀ → w ∈ U := fun w hw => mU.2 (by
    rw [← hv₀, ← hw]; exact AutomorphicTensorProduct.placeUnder_trans (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le F) h w)
  choose χ0 q0 q1 q2 using fun w : AutomorphicTensorProduct.Pl K => ram_loc w
  obtain ⟨lam, fl, ul, hl⟩ := hX K U χ0 fun w _ => ⟨q0 w, q1 w⟩
  have co1 : ∀ (w : CP K) (y : ℂˣ), lam.co w y = 1 := fun w y => fl.2 _
  obtain ⟨C₁, f, hC₁, hmon⟩ := monomialLocalFactor_choice_rank_two hM U φ unU lam fun u hu => by
    rw [hl u hu]
    exact q2 u
  have hφ' := isPar_twist_unitary_character Z hW ul hφ
  set φ' : LocalParameterFamily K := tp (cf lam.cusp one_pos) φ with hφd
  have exD : ∀ v, ∃ D, IsLocalDatumOfParameter _ (ψv v) (φ' v) D := fun v => hD _ _ _ (gp v) (hφ'.1 v).1
  choose D hDD using exD
  have dimS : ∀ v, parameterDim (l := locOf _) (φ' v) = 2 := fun v => (hφ'.1 v).2.2.1
  let φD : CD U 2 := parameterFamilyDatum U dimS hφ'.2 hDD
  have hsy1 : IsCharacterSystem K 1 (LocalLanglandsCorrespondence.hq lam) := by
    have e := (hW K (CMBaseChange.heckeCharIsobaric lam) 0).1
    rw [((hW K (CMBaseChange.heckeCharIsobaric lam) 0).2.2.2.2.1 lam).2] at e
    simpa [CMBaseChange.heckeCharIsobaric, rank] using e
  have hsy' : IsCharacterSystem K 2 (Θ * LocalLanglandsCorrespondence.hq lam) := (((hY F K h 2 1 Θ (LocalLanglandsCorrespondence.hq lam)).1 hsy).2.2.1 hsy1).2.1
  have hps := fun w : CP K => hPS (E w 0).1 (E w 1).1 (E w 0).2 (E w 1).2 α ((BaseChangeAndInduction.LocalBaseChange₃.omI {S}).co w) (aB w 0) (aB w 1) a1 fun z => by
    have := centralCharacter_complex_place S pE' w z
    rwa [show ∑ i, (E w i).1 = (E w 0).1 + (E w 1).1 from Fin.sum_univ_two _, show ∑ i, (E w i).2 = (E w 0).2 + (E w 1).2 from Fin.sum_univ_two _] at this
  choose 𝒲C hL hF using hps
  have rp : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  let γC : CP K → ℤ → ℝ → ℂ → ℂ := fun w l t s => gC ((E w 0).1 + l) ((E w 0).2 + t * I) s * gC ((E w 1).1 + l) ((E w 1).2 + t * I) s
  have nice : Nice2 φD α 2 (fun _ _ _ _ => 1) γC := by
    refine ⟨c * ∏ u ∈ U, C₁ u, f, fun μ e t l r uμ hμ hi => ?_⟩
    have uν : UH (lam.mul μ) := fun a => by
      show ‖((lam.χ a * μ.χ a : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, ul a, uμ a, one_mul]
    have hiν : AtInf (lam.mul μ) e t l r := ⟨fun w => isEmptyElim w, fun w x => by
      have e1 : (lam.mul μ).co w x = lam.co w x * μ.co w x := rfl
      rw [e1, co1, one_mul]
      exact hi.2 w x⟩
    let σ' : CF K := cf (lam.mul μ).cusp one_pos
    have tpE : TpE σ' := tempered_hecke_character IE Z uν hiν
    have uσ : σ'.f.Unitary := (Hecke.unitary_iff _).2 uν
    have rl : RealizesInducedTensor F h S Θ σ' := hR σ' uσ rfl tpE.1
    obtain ⟨Aν, iν, pν⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 (lam.mul μ).cusp
    have eA : ∀ w, Aν w 0 = (l w, r w * I) := fun w => by
      have e1 := Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 (lam.mul μ) w (l w) (r w * I) (hiν.2 w)
      rw [pν] at e1
      simpa using e1
    have tmp : ∀ w i, (Aν w i).2.re = 0 := fun w i => by
      rw [Subsingleton.elim i 0, eA]
      simp
    have Hm := fun u (hu : u ∈ U) => hmon u hu (lch μ u) (μ.loc_cont u) (hμ u hu)
    have tpu : ∀ u, tp σ' φ u = tenP (l := locOf _) (parameterOfQuasicharacter _ (lch lam u * lch μ u)) (φ u) := fun u => (parameter_hecke_mul Z lam μ u (φ u)).1
    have nc := HG S σ' Θ φ 0 0 _ _ 0 0 _ _ rfl hU uσ hsy hφ tpE rl iE' iν ⟨v₀, spv, fun w hw a ha => (Hm w (overU w hw)).1 a (tpu w ▸ ha)⟩
    obtain ⟨Ee, Ed, dE, pE₁, dEd, pEd, hpr, he, heq⟩ := nc
    let Γ : ℂ → ℂ := gI (fun w i => (E w i).1) (fun w i => (E w i).2) (fun w i => (Aν w i).1) (fun w i => (Aν w i).2)
    have cΓ : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt Γ s := fun s h1 h2 => by
      have := TotallyRealFunctoriality.InductionCentralCharacter.G_cont (fun w i => (Aν w i).1) (fun w i => (Aν w i).2) (fun w i => (E w i).1) (fun w i => (E w i).2) tmp aB s h1 h2
      refine this.congr (Eventually.of_forall fun s => ?_)
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (Aν w i).1, add_comm (Aν w i).2]
    have AU' : LocalFactorsAt U (tp σ' φ) C₁ (fun u s => ((lch μ u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) :=
      ⟨fun u hu s => (hM K u (φ u) (unU u hu)).2.2 _ (fun a ha => (Hm u hu).1 a (tpu u ▸ ha)) s,
        fun u hu s => (congrArg (fun y => epsPsi _ (ψv u) y s) (tpu u)).trans ((Hm u hu).2 s), hC₁⟩
    have st := strip AU' dE dEd hpr he heq (MeromorphicEq.of_eq fun _ => rfl) cΓ
    refine ⟨Ee, Ed, dE, pE₁, dEd, pEd, fun P Pd ε hl' => ?_⟩
    have tmpμ : ∀ v, ∀ a ∈ μ.cusp.par (ptV K v), a.2 = 0 := (tempered_hecke_character IE Z uμ hi).2.2
    have cl := close hDD one_pos μ.cusp tmpμ hl' (ψ := tp σ' φ) (fun v => (parameter_hecke_mul Z lam μ v (φ v)).2) st.1
    refine ⟨cl.1, fun s h1 h2 => ?_⟩
    have e1 : (∏ᶠ v : {v // v ∉ U}, ((φD.D v).map fun a => ε v a s).prod) = _ := cl.2 s
    have eG : Γ s = ∏ w, γC w (l w) (r w) s := by
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
      show gC ((E w 0).1 + (Aν w 0).1) ((E w 0).2 + (Aν w 0).2) s * gC ((E w 1).1 + (Aν w 0).1) ((E w 1).2 + (Aν w 0).2) s = _
      rw [eA]
    have eG' : gI (fun w i => (E w i).1) (fun w i => (E w i).2) (fun w i => (Aν w i).1) (fun w i => (Aν w i).2) s = _ := eG
    rw [e1, st.2 s h1 h2]
    simp only [Finset.prod_const_one, mul_one]
    rw [eG']
    try rfl
  obtain ⟨A, -, hA⟩ := hCP K U φD (BaseChangeAndInduction.LocalBaseChange₃.omI {S}) α 2 (fun _ => ∅) 𝒲C (fun _ _ _ _ => 1) γC neU a0 a1 (unitary_isobaricCentralCharacter uS)
    (fun v _ => ⟨(hDD v).2.2.1, (hDD v).2.2.2.2.2.1 (hφ'.1 v).2.1⟩) (fun w => isEmptyElim w) (fun w => ⟨hL w, hF w⟩) nice
  refine ⟨U, twI (lam.pow (-1)) A, dUT, fun P hP hv => ?_⟩
  have e1 := hS K 2 (Θ * LocalLanglandsCorrespondence.hq lam) φ' A _ (D _) hsy' hφ' (hDD _) (hA _ hv) P hP rfl
  have e2 := ((hW K A 0).2.2.2.2.1 (lam.pow (-1))).1
  rw [e2, Pi.mul_apply, e1, Pi.mul_apply]
  exact mul_character_mul_inv_character lam hP (hsy.1 P hP)
end SolubleTowers.Cv.ParameterFamilies
end
end
section
open NumberField Filter
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.Cv
theorem converseRankGeThree_of_functionalEquation (hCP : CogdellPiatetskiShapiroConverseUnitary) (hP : CvP) (hD : SmallParameterDatumExists) (hT : TpS) (hG : GlobalFunctionalEquationOfPair) (hM : MonomialLocalFactor) (hS : SupportsToSystems) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hS0 : SimpleTraceFormula.SimpleSupercuspidalProperties) (hTw : SolubleTowers.TwF) : ConverseRankGeThree :=
  SolubleTowers.Cv.ParameterFamilies.converseRankGeThree_of_hypotheses hCP hP hD hT hG hM hS hC hS0 hTw
theorem converseRankTwo_of_functionalEquation (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hCP : CogdellPiatetskiShapiroRankTwoUnitary) (hPS : BaseChangeAndInduction.PSC) (hP : CvP) (hD : SmallParameterDatumExists) (hG : GlobalFunctionalEquationOfPair) (hM : MonomialLocalFactor) (hS : SupportsToSystems) (hX : SolubleTowers.FiniteOrderCharactersWithComponents) (hW : SolubleTowers.N.WsA)
    (hY : SolubleTowers.N.SyA) (hTw : SolubleTowers.TwF) : ConverseRankTwo :=
  SolubleTowers.Cv.ParameterFamilies.converseRankTwo_of_hypotheses I Z hCP hPS hP hD hG hM hS hX hW hY hTw
end SolubleTowers.Cv
theorem SolubleTowers.N.conv : SolubleTowers.Cv.ConverseRankGeThree → SolubleTowers.Cv.ConverseRankTwo → SolubleTowers.N.Conv := by
  intro h3 h2 K K₁ _ _ p s σ η C hp F _ h S S₁ Θ hTC hAdm hU hS₁ hW hFl hrk hR T
  rcases hrk.eq_or_lt with e | e
  · exact h2 K K₁ p s σ η C hp F h S S₁ Θ hTC hAdm hU hS₁ hW hFl e.symm hR T
  · exact h3 K K₁ p s σ η C hp F h S S₁ Θ hTC hAdm hU hS₁ hW hFl e hR T
end
end
