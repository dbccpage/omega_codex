import Gln.Functoriality.TensorProducts.Niceness.TensorDatum
open NumberField Filter Complex
open scoped Classical SimpleTraceFormula.SpectralComparison
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ tensorRealParameter₂ dimR)
open AdmissibleField.In (tenC)
open BaseChangeAndInduction.LocalBaseChange₃ (om1)
open SolubleTowers.Cv.ParameterFamilies (gp)
open FontaineMazurTheory.TensorNiceness
set_option maxHeartbeats 1000000 in
theorem tensorDatumIsNice_holds : TensorDatumIsNice := by
  intro hG hB k _ adm hZ n n' N π π' ψ u hn hn' hN uπ uπ' hψ su su'
  have H := AdmissibleField.prerequisites_holds hG
  have X := AdmissibleField.exactLifts hG
  have Z := H.Z
  have n0 : 0 < n := by omega
  have n0' : 0 < n' := by omega
  have hlt : n < N := by nlinarith
  have N0 : 0 < N := by omega
  have Lw := fun v => LocalCoefficients.wlf.laws (ptV k v)
  have f1 : ∀ v, ψ.fin v = tenP (l := locOf _) (π.par (ptV k v)) (π'.par (ptV k v)) := hψ.1
  have f2 : ∀ w, ψ.re w = tensorRealParameter₂ (π.parR w) (π'.parR w) := hψ.2.1
  have f3 : ∀ w, ψ.co w = tenC (π.parC w) (π'.parC w) := hψ.2.2
  have t : ∀ w : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType w N := fun w => (SimpleTraceFormula.simpleSupercuspidal_types k w N (SimpleTraceFormula.SpectralComparison.mv N w) N0).1.some
  choose β Δ ρ hs using fun v : AutomorphicTensorProduct.Pl k => seg_ex (N := N + 1) Z (gp v) (ψ.fin v) (by
    rw [f1, (Lw v).dim_tensorParameter, par_dim Z, par_dim Z, hN])
  have sf : ∀ v, ∀ a ∈ ψ.fin v, |a.2| ≤ 1 := fun v a ha => by
    rw [f1] at ha
    obtain ⟨b, hb, b', hb', -, e⟩ := mem_tensorParameter.1 ha
    have h1 := abs_lt.1 (((H.smf Z).2 k (cf π n0) v uπ).1 b hb)
    have h2 := abs_lt.1 (((H.smf Z).2 k (cf π' n0') v uπ').1 b' hb')
    rw [e, abs_le]
    constructor <;> linarith
  let φ : CD {u} (N + 1) := ⟨fun v => SegmentClasses (β v) (Δ v), fun v _ => (hs v).gen, 1, by
    filter_upwards [CompletedLFunctionTheory.StandardCharacterFactors.unr_par Z π n0, CompletedLFunctionTheory.StandardCharacterFactors.unr_par Z π' n0'] with v a b
    exact (hs v).unr Z (by rw [f1]; exact (Lw v).unramified_tensorParameter a b) (sf v)⟩
  let d : StandardModuleDatum {u} (N + 1) := ⟨φ, β, Δ, fun v _ => (hs v).lt, fun v _ => rfl⟩
  let ω : Hecke k := ((om1 (cf π n0)).pow n').mul ((om1 (cf π' n0')).pow n)
  have c1 : π.IsCC (om1 (cf π n0)) := π.exists_cc.choose_spec
  have c2 : π'.IsCC (om1 (cf π' n0')) := π'.exists_cc.choose_spec
  have uω : UH ω := BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_mul (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_pow (TotallyRealFunctoriality.InductionCentralCharacter.centralCharacter_unitary_of_unitary (cf π n0) uπ) _) (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_pow (TotallyRealFunctoriality.InductionCentralCharacter.centralCharacter_unitary_of_unitary (cf π' n0') uπ') _)
  have ms := RankinSelbergTheory.Main.ms k n π n0 uπ
  have ms' := RankinSelbergTheory.Main.ms k n' π' n0' uπ'
  obtain ⟨e, l, kk, c, b, p, o, sm, hr, hc⟩ := hB k (N + 1) ψ.re ψ.co 1 (fun w => ⟨by
      rw [f2, ← hN]
      exact (CompletedLFunctionTheory.In.dim_tensor_real_parameter _ _).trans (by rw [CompletedLFunctionTheory.In.dim_realParameter_cusp, CompletedLFunctionTheory.In.dim_realParameter_cusp]), fun a ha => by
      rw [f2] at ha
      obtain ⟨b, hb, b', hb', -, e⟩ := (mem_tensorParameter (l := locR)).1 ha
      have h1 := abs_lt.1 (ms.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) b hb)
      have h2 := abs_lt.1 (ms'.1 w _ ((LocalHarmonicAnalysis.parR_iff π' w _).2 rfl) b' hb')
      rw [e, abs_lt]
      constructor <;> linarith⟩) fun w => ⟨by rw [f3, card_complexTensorParameter, CompletedLFunctionTheory.In.card_par, CompletedLFunctionTheory.In.card_par, hN], fun a ha => by
      rw [f3] at ha
      obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
      obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 ha
      have h1 := abs_lt.1 (ms.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) b hb)
      have h2 := abs_lt.1 (ms'.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π' w _).2 rfl) b' hb')
      rw [Prod.snd_add, Complex.add_re, abs_lt]
      constructor <;> linarith⟩
  have P := LocalLanglandsCorrespondence.recs.locP Z
  refine ⟨t, d, ω, e, l, kk, c, uω, fun v _ => ⟨?_, (hs v).sum⟩, b, p, o, hr, hc, cen_blk ω b p (fun w x => ?_) fun w z => ?_,
    fun 𝒲 hA => ⟨2, nice H X.2.2.2.2.2.2.1 X.1 (AdmissibleField.admissibleFieldClauses_hold hG) adm hZ n0 n0' hlt (by omega) uπ uπ' hψ
      ((P.cas (ptV k u) _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π u)).1 su) ((P.cas (ptV k u) _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' u)).1 su') t φ
      (fun v _ => (hs v).sum_map_segmentClasses_eq Z) b p sm hr hc hA⟩⟩
  · refine ((hs v).ccm (Nat.succ_pos N)).trans ((centralCharacter_of_rec_eq_tenP (x := ptV k v) Z (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' v) (hs v).gρ
      ((hs v).rρ.trans (f1 v))).trans ?_)
    rw [BaseChangeAndInduction.localCharacter_mul, BaseChangeAndInduction.localCharacter_zpow, BaseChangeAndInduction.localCharacter_zpow, BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar, BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar]
    refine MonoidHom.ext fun y => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.zpow_apply, zpow_natCast]
  · have sq : ((SignType.sign (x : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne x.ne_zero with q | q
      · simp [sign_neg q]
      · simp [sign_pos q]
    rw [← hr, f2, CompletedLFunctionTheory.In.prod_map_fR_tenR sq, CompletedLFunctionTheory.In.dim_realParameter_cusp, CompletedLFunctionTheory.In.dim_realParameter_cusp, ← CompletedLFunctionTheory.In.ccR π c1, ← CompletedLFunctionTheory.In.ccR π' c2]
    show ((((om1 (cf π n0)).re w x ^ (n' : ℤ) * (om1 (cf π' n0')).re w x ^ (n : ℤ) : ℂˣ)) : ℂ) = _
    simp
  · rw [← hc, f3, CompletedLFunctionTheory.In.prod_map_fC_tenC z.ne_zero, CompletedLFunctionTheory.In.card_par, CompletedLFunctionTheory.In.card_par, ← CompletedLFunctionTheory.In.ccC π c1, ← CompletedLFunctionTheory.In.ccC π' c2]
    show ((((om1 (cf π n0)).co w z ^ (n' : ℤ) * (om1 (cf π' n0')).co w z ^ (n : ℤ) : ℂˣ)) : ℂ) = _
    simp
end FontaineMazurTheory
