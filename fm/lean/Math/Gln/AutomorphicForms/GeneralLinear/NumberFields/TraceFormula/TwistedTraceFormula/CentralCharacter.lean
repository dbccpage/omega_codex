import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0 cv IsBoundedCuspidalOfLevel)
open GeneralLinearForms.NoTransfers (Splits Eta)
open GeneralLinearForms.GodementJacquet (ip)
open RamanujanBound.Statement (HasSatake)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground

theorem params_eventuallyEq_or_traces_orthogonal {f g : Form k} {a b : Sys k} (ha : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1) (hb : ∀ᶠ v in cofinite, Sat v g.φ (b v) ∧ ∀ z ∈ b v, ‖z‖ = 1) :
    (LanglandsGroupStatements.Bd fun v => tr a v * conj (tr b v)) ∧ (a = b → HasMeanInnerProduct (tr a) (tr b) 1) ∧ (a =ᶠ[cofinite] b ∧ HasMeanInnerProduct (tr a) (tr b) 1 ∨ HasMeanInnerProduct (tr a) (tr b) 0) := by
  obtain ⟨S, -, hS⟩ := exists_par_cus_of_eventually_sat ha
  obtain ⟨T, -, hT⟩ := exists_par_cus_of_eventually_sat hb
  have M := Descent.auxiliary_assembly_step_holds k
  have := IsUnimodularCuspidalOff.ip M (hS.mono (T := S ∪ T) Finset.subset_union_left) (hT.mono Finset.subset_union_right)
  refine ⟨(M.tm _ hS.tm).mul (M.tm _ hT.tm), fun e => by rwa [ite_eq_left (show EqOff _ a b from fun v _ => congrFun e v)] at this, ?_⟩
  split_ifs at this with e
  exacts [.inl ⟨(ev_notMem _).mono e, this⟩, .inr this]

theorem twistedCentralCharacter_holds (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [AdeleTopologyProperties k] [AdeleTopologyProperties K] : TwistedCentralCharacter k K := by
  intro _ m hm α φ α' φ' hφ h0 hz hφ' hα z x
  by_cases h0' : φ' = 0
  · simp [h0']
  obtain ⟨η, -, c, s⟩ := (adelic_analysis_character_statement k).1 ⟨m, hm, φ, Arcs.LocalZetaIntegralTheory.cusp_of hφ h0⟩
  obtain ⟨η', i', c', s'⟩ := (adelic_analysis_character_statement K).1 ⟨m, hm, φ', Arcs.LocalZetaIntegralTheory.cusp_of hφ' h0'⟩
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨T, hT⟩ := number_field_places_unramified_statement k K
  have p : ∀ᶠ v in cofinite, v ∉ T ∧ (Finset.univ.val.map (α v)).prod = 1 := (ev_notMem T).and ((Arcs.LocalZetaIntegralTheory.sat_ae hφ).mono fun v hv => by
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k 1 v).1
    rw [← zpow_one (Multiset.prod _), ← (s v _ hv).1 ϖ 1 hϖ]
    exact mul_right_cancel₀ hy ((c _ y).symm.trans ((hz _ y).trans (one_mul _).symm)))
  obtain ⟨S, hS⟩ := (numberFieldPlaces_aux_holds k K).1 (eventually_cofinite.1 p).toFinset
  let e : Pl K → ℂ := fun w => (Finset.univ.val.map (α' w)).prod
  have q := (Arcs.LocalZetaIntegralTheory.sat_ae hφ').mono fun w hw => s' w _ hw
  have A := separating_hecke_characters_galois_statement k K
  have e1 : ∀ᶠ w in cofinite, ProductsFromTransfers.HasResidueDegreeOne ℚ w → e w - 1 = 0 := (ev_notMem S).mono fun w hw d => by
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hw
    have : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩
    have t : w.asIdeal.inertiaDeg (𝓞 ℚ) = (w.under (𝓞 k)).asIdeal.inertiaDeg (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 k) := Ideal.inertiaDeg_tower ..
    simp only [e]
    rw [hα w fun w' h => ⟨(A.frob w' (hT w' (h ▸ hw.1))).1, ?_⟩, hw.2, sub_self]
    obtain ⟨σ, rfl⟩ := A.trans w w' h.symm
    exact (A.under σ w).2.1.trans (Nat.eq_one_of_mul_eq_one_left (t.symm.trans d))
  have M := Descent.auxiliary_assembly_step_holds K
  have b : LanglandsGroupStatements.Bd fun w => e w - 1 := M.bd _ 2 (q.mono fun w hw => (norm_sub_le _ _).trans (by rw [hw.2]; norm_num))
  have m1 := M.add _ _ _ _ b ⟨1, by simp⟩ ((Descent.degs K).small _ b e1) M.one
  obtain ⟨f, hf⟩ := (Descent.allFieldsUnramifiedCharacterRules_holds K).one
  obtain ⟨cf, sf⟩ := ideleClassCharacterIsCuspForm_holds K η' i'
  obtain ⟨h, -⟩ | h := (params_eventuallyEq_or_traces_orthogonal (f := ⟨1, one_pos, _, cf⟩) (g := f) (a := ch e) (b := ch fun _ => 1) (q.mono fun w hw => ⟨sf w _ hw.1, by simpa [ch, e] using hw.2⟩)
    (.of_forall fun w => ⟨hf w (by simp), by simp [ch]⟩)).2.2
  · have h' := q.and h
    refine (c' z x).trans ?_
    rw [adelic_analysis_weak_approximation K η' (eventually_cofinite.1 h').toFinset i' fun w hw => ?_]
    · exact one_mul _
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hw
    exact (show e w = 1 from Multiset.singleton_inj.1 hw.2) ▸ hw.1.1
  · refine absurd (tendsto_nhds_unique m1 (?_ : HasDirichletMean₂ _ 0)) (by simp)
    unfold HasMeanInnerProduct at h
    convert h using 1
    ext w; simp [tr, ch]

end GeneralLinearForms.TwistedTrace
