import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriEigenvector₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → RecurrencesAndSeparation.St_lvl → TriangularCharacterEigenvector → ExistsTriangularEigenvectorOfLevel := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hlvl hxe1a k _ _ _ _ v ϖ f r ξ α hϖ hX
  obtain ⟨hr, hl, h0, g, hS, hI, hU⟩ := hX
  haveI := (hq k).2.1
  obtain ⟨w, a, h1, h2⟩ := hS.exists
  have hn : f.n = g.n := by rw [← h1.1, h2.1]
  obtain ⟨n, pos, φf, hf⟩ := f
  obtain ⟨n', pos', φg, hg⟩ := g
  simp only at hn
  subst hn
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hs0 : 0 < √(q v) := Real.sqrt_pos.mpr hq0
  have hvr : ∀ r : ℕ, Valued.v (ϖ.val ^ r) = WithZero.exp (-(r : ℤ)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, map_mul, ih, hϖ, ← WithZero.exp_add]; congr 1; push_cast; ring
  have hIw : IwX v (ϖ.val ^ r) ξ φg := by
    intro x hx d hd hlow y
    refine hI x hx d hd (fun a b hab => ?_) y
    rw [← hvr r, ← (((hbas k).nrm v (x.val a b)).2.2 (ϖ.val ^ r)).1]
    exact hlow a b hab
  obtain ⟨r', ξ', c, hξ', hCh, hIw', hUo⟩ := hxe1a k v ϖ n r ξ φg _ hϖ hr hg.ne hIw hU
  have hEig : Eigen (⟨n, pos', φg, hg⟩ : Form k) := hS.mono fun u ⟨a, _, ha⟩ => ⟨a, ha⟩
  obtain ⟨φ', ⟨hc, hSg, hM⟩, hrel, -, -⟩ := hlvl k v ⟨n, pos', φg, hg⟩ hEig (hU 1 one_pos pos').1
  have hClf : InCuspidalClass ⟨n, pos, φf, hf⟩ φ' := by
    refine ⟨hc, ?_, hM⟩
    filter_upwards [hS, hSg] with u ⟨a, x1, x2⟩ ⟨a', x3, x4⟩
    have : a = a' := hsatU k ⟨n, pos', φg, hg⟩ u a a' x2 x3
    exact ⟨a, x1, this ▸ x4⟩
  have hOn1 : IsTrivialOffPlaces ({v} : Finset (Pl k)) (1 : G k n) := ⟨map_one _, fun u _ => map_one _⟩
  have hOnj := fun x => GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co.on_jFin (hcmp k n) v x
  haveI : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  letI : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  have hgen : ∀ {ι : Type} [Fintype ι] (X : ι → GL (Fin n) (v.adicCompletion k)) (e : ℂ), (∀ y, ∑ b, φg (y * finitePlaceEmbedding v (X b)) = e * φg y) → ∀ y, ∑ b, φ' (y * finitePlaceEmbedding v (X b)) = e * φ' y := by
    intro ι _ X e hrl y
    have hact : ∀ F : G k n → ℂ, act (∑ b, Finsupp.single (finitePlaceEmbedding v (X b) : G k n) (1 : ℂ) - Finsupp.single 1 e) F = fun g0 => ∑ b, F (g0 * finitePlaceEmbedding v (X b)) - e * F g0 := by
      intro F; funext g0
      rw [act, Finsupp.sum_sub_index (fun y a b => by ring), ← Finsupp.sum_finset_sum_index (fun x => by ring) (fun x a b => by ring), Finsupp.sum_single_index (by ring)]
      congr 1
      · exact Finset.sum_congr rfl fun b _ => by rw [Finsupp.sum_single_index (by ring), one_mul]
      · rw [mul_one]
    have h3 := hrel (∑ b, Finsupp.single (finitePlaceEmbedding v (X b) : G k n) (1 : ℂ) - Finsupp.single 1 e) (fun y' hy' => by
      rcases Finset.mem_union.mp (Finsupp.support_sub hy') with h5 | h5
      · obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h5)
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        exact hOnj _
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h5)]
        exact hOn1) (by
      rw [hact]; funext g0
      show ∑ b, φg (g0 * finitePlaceEmbedding v (X b)) - e * φg g0 = 0
      rw [hrl g0, sub_self])
    rw [hact] at h3
    exact sub_eq_zero.mp (congrFun h3 y)
  refine ⟨r', ξ', φ', c, hξ', hCh, hClf, ?_, fun i hi hi' => ⟨?_, ?_⟩⟩
  · intro x hx d hd hlow y
    have := hgen (ι := Unit) (fun _ => x) _ (fun y => by simpa using hIw' x hx d hd hlow y) y
    simpa using this
  · funext y
    have := hgen (fun b : Blk n i → 𝓞 k ⧸ v.asIdeal => uni (lf v b) * blockScalarDiagonal i ϖ) (c i) (fun y => by
      have e1 := congrFun (hUo i hi hi').1 y
      rw [IwahoriHeckeOperator₆, finsum_eq_sum_of_fintype] at e1
      exact e1) y
    rw [IwahoriHeckeOperator₆, finsum_eq_sum_of_fintype]
    exact this
  · rw [(hUo i hi hi').2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hs0 _).le]

end GeneralLinearForms.Proofs₂.IwahoriEigenvector₂
