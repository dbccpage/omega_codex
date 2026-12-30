import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.FinitePlaceNewvectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.TestVector
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.ConverseTheoremPreliminaries (Same)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.AdaptedFunctions (AdelicFactorPlace)
open GeneralLinearForms.DeterminantOperators (sS)

omit [AdeleTopologyProperties k] in
theorem logDet_jFin_eq_log_norm (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : lnd (finitePlaceEmbedding v x : G k n) = Real.log ‖x.val.det‖ := by
  obtain ⟨a, b, c⟩ := (adelicAnalysis_aux_three_holds k n).jF v x
  have e : ∀ w, pv w (GeneralLinearGroup.det (finitePlaceEmbedding v x : G k n)).val = (gv w (finitePlaceEmbedding v x)).val.det := fun w => RingHom.map_det ..
  rw [lnd, (adelic_analysis_logarithm_statement k).fin _ {v} ((RingHom.map_det ..).trans ((congrArg (·.val.det) a).trans det_one)) fun w hw => by rw [e, c w (by simpa using hw)]; simp,
    Finset.sum_singleton, e, b]

omit [AdeleTopologyProperties k] in
theorem same_trans {f g h : Form k} (a : Same f g) (b : Same f h) : Same g h :=
  (a.and b).mono fun v ⟨⟨x, x1, x2⟩, y, y1, y2⟩ => ⟨x, x2, satake_uniqueness k f v y x y1 x1 ▸ y2⟩

theorem at_place (σ : k →+* ℂ) {Q : Prop} {φ : AdelicBoundedContinuous k n} (li : St_lie k)
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜), P.Inf → P.InfinitesimalCharacterCompatible σ → (IsSmoothVector₃ φ → SmoothAt P.j φ) → Q) : Q := by
  rcases (s_CayleyRelation_St_exE k σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
  · obtain ⟨P, p1, p2, p3⟩ := (s_PoincareParseval_St_pcI k _ σ rfl).1 e
    exact h ℝ P p1 p2 fun s => p3 n ▸ ((li.place n φ σ s).1 e).1
  · obtain ⟨P, p1, p2, p3⟩ := (s_PoincareParseval_St_pcI k _ σ rfl).2 e e1 e2
    exact h ℂ P p1 p2 fun s => p3 n ▸ ((li.place n φ σ s).2 e e1 e2).1

variable (k)
theorem s_cond (li : St_lie k) : St_cond k := by
  have E := s_ClassicalMaassForms_St_Etw k
  have L := adelic_analysis_logarithm_statement k
  refine ⟨?_, fun f S a l C σ => ?_, fun f S α a l y hf C => ⟨⟨f.n, f.pos, tw y f.φ, (E _ y _).2.2.2.1 f.cusp⟩, rfl,
    fun v hv => (E _ y _).2.2.2.2.2.2 v _ (hf v hv), fun v hv => ?_, fun σ => ?_⟩⟩
  · rintro ⟨_ | m, h, φ₀, h₀⟩ S e
    · omega
    obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
    obtain ⟨φ, cl⟩ := s_LocalZetaFunction_eigenformClassNonempty k _ e
    obtain ⟨g, -, sg, -, hl, -⟩ := s_ExactTransfers_St_max k _ e
    choose l hl using hl
    have : ∀ v : Pl k, ∃ (a : ℕ) (μ : Measure (v.adicCompletion k)) (_ : μ.IsAddHaarMeasure) (c : ℤ → ℂ), HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c ∧ Ord c a := fun v => by
      obtain ⟨ψ, c, h1, h2⟩ := s_LocalZetaFunction_St_gs1 k v volume _ φ cl
      have gs := s_LocalZetaFunction_St_gs2 k v _ _ ψ c h1 h2
      obtain ⟨a, ha⟩ := (s_new k m v D 1 _ h φ₀ h₀ c hD e gs).1
      exact ⟨a, _, inferInstance, c, gs, ha⟩
    choose a ha using this
    exact ⟨a, l, fun v _ => ha v, fun σ => ⟨g, sg, hl σ⟩⟩
  · obtain ⟨g, sg, i⟩ := C.inf σ
    have := (numberFieldPlaces_residueCard_holds k).2.1
    obtain ⟨v, x, x1, x2⟩ := sg.exists
    exact at_place σ (φ := (0 : AdelicBoundedContinuous k 0)) li fun 𝕜 _ P _ p _ => ((p _ _ _).1 i).1.trans (x2.1.symm.trans x1.1)
  · obtain ⟨μ, _, c, ⟨⟨e₀, h0⟩, gs⟩, o⟩ := C.fin v hv
    refine ⟨μ, ‹_›, fun e => c e * exp (y * Real.log (q v ^ (-e)) * I), ⟨⟨e₀, fun e h => by simp [h0 e h]⟩, fun φ ⟨cf, sf, M, hM, lv⟩ => ?_⟩,
      mul_ne_zero o.1 (exp_ne_zero _), fun e h => by simp [o.2 e h]⟩
    have E' := E _ (-y) φ
    filter_upwards [gs (tw (-y) φ) ⟨E'.2.2.2.1 cf, sf.mono fun w ⟨x, x1, x2⟩ => ⟨_, (E _ y f.φ).2.2.1 ▸ (E _ (-y) _).2.2.2.2.2.2 w x x1, E'.2.2.2.2.2.2 w x x2⟩,
      M, hM, E'.2.2.2.2.2.1 M lv⟩] with R h e g
    have e1 := congrFun E'.2.2.1
    simp only [neg_neg] at e1
    generalize tw (-y) φ = ψ at h e1
    rw [← e1, ClassicalMaassForms.tw, mul_mul_mul_comm, ← h, LocalZetaFunction.LocalMatrixIntegral, LocalZetaFunction.LocalMatrixIntegral, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [GodementJacquet.ex0, LocalZetaFunction.restrictToDetValuation]
    split_ifs with h1 h2
    · rw [← e1, ClassicalMaassForms.tw, (reduction_theory_aux_two k _).lnd.2.1, logDet_jFin_eq_log_norm, h1.unit_spec, (((adelic_analysis_basis_statement k).nrm v _).2.1 e).1 h2, ofReal_add, mul_add, add_mul, exp_add]; ring
    all_goals simp
  · obtain ⟨g, sg, i⟩ := C.inf σ
    refine ⟨⟨g.n, g.pos, tw y g.φ, (E _ y _).2.2.2.1 g.cusp⟩, sg.mono fun w ⟨x, x1, x2⟩ => ⟨_, (E _ y _).2.2.2.2.2.2 w x x1, (E _ y _).2.2.2.2.2.2 w x x2⟩,
      at_place σ (φ := (0 : AdelicBoundedContinuous k 0)) li fun 𝕜 _ P p1 p _ => (p _ _ _).2 ?_⟩
    obtain ⟨-, -, d1, d2, d3⟩ := (poincare_parseval_aux_one k 𝕜 P g.n).dg
    let c : 𝕜ˣ →* ℂ := ⟨⟨fun t => exp (y * ln (P.ι t) * I), by simp [p1.ln, ArchimedeanWhittaker.md]⟩, fun s t => by simp [d3, L.mul, mul_add, add_mul, exp_add]⟩
    refine Proofs₂.ExactTransfers_twI.inf_tw (c := c) archimedean_models_aux_one ?_ (fun x z => ?_) ((p _ _ _).1 i)
    · simpa [ArchimedeanWhittaker.rA] using Proofs₂.ExactTransfers_hkA.infinitesimalCharacter_gl_one s_ArchimedeanModels_detCharacterShiftsDiagonalOperators (.id _) (fun z : GL (Fin 1) 𝕜 => c (ArchimedeanWhittaker.dt z)) (0, y * I)
        fun x z => by rw [ArchimedeanWhittaker.dt, map_mul, map_mul, mul_comm]; simp [c, ArchimedeanWhittaker.ch, p1.ln, mul_right_comm, ArchimedeanWhittaker.dt]
    · rw [(reduction_theory_aux_two k _).lnd.2.1, lnd, lnd, d1, ofReal_add, mul_add, add_mul, exp_add]; rfl

open GeneralLinearForms.Proofs₂.ParameterListDuality GeneralLinearForms.Proofs₂.WhittakerTransposeInverse in
theorem mirror {f : Form k} {S a l} (C : Cond f S a l) (σ) : ArchimedeanSizeProduct (l (ComplexEmbedding.conjugate σ)) = ArchimedeanSizeProduct (l σ) := by
  rcases (s_CayleyRelation_St_exE k σ).2.2 with e | ⟨e, a1, a2⟩
  · rw [ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 ((s_CayleyRelation_St_exE k σ).1 e))]
  obtain ⟨g, sg, i⟩ := C.inf σ
  obtain ⟨g', sg', i'⟩ := C.inf (ComplexEmbedding.conjugate σ)
  obtain ⟨P, -, p2, p3⟩ := (s_PoincareParseval_St_pcI k _ σ rfl).2 e a1 a2
  obtain ⟨P', -, q2, q3⟩ := (s_PoincareParseval_St_pcI k _ _ (InfinitePlace.mk_conjugate_eq σ)).2 (e.trans starRingAut) (continuous_conj.comp a1) fun x => congrArg conj (a2 x)
  have jj : P'.j = P.j.comp (ComplexPlaces.cjG g'.n) := by
    rw [p3, q3]
    refine MonoidHom.ext fun x => Units.ext (Matrix.ext fun a b => ?_)
    have : conj ((x.val - 1) a b) = ((ComplexPlaces.cjG _ x).val - 1) a b := by simp [ComplexPlaces.cjG, one_apply, apply_ite conj]
    exact congrArg (fun x : ℂ => (1 : Matrix _ _ (Ad k)) a b + (show Ad k from (Pi.single (M := fun w : InfinitePlace k => w.Completion) _ (e.symm x), 0))) this
  have j := (p2 _ _ _).2 (inf_t s_ArchimedeanModels_St_capR P.j transposeInverse₃ transpose_inv_mul (fun x => transpose_inv_embedding ..) _ _ ((s_ComplexPlaces_St_cjA _ _ _ _ _).1 (jj ▸ (q2 _ _ _).1 i')))
  have c := s_IwahoriForms_St_barF k _ _ g'.cusp
  have c' : IsCuspForm fun x => conj (g'.φ (transposeInverse₃ x)) := (adelicAnalysis_cusp_holds k _ _).2 (c.cont.comp (everyPlace_unim_holds k _).2.1)
    (s_GodementJacquet_St_iota k _ _ c.cont ((adelicAnalysis_cusp_holds k _ _).1 c)) (fun z => (c.cen z⁻¹).imp fun e he x => by rw [transpose_inv_mul, transpose_inv_scalar, he])
    (c.bdd.imp fun _ h _ => h _) fun h => c.ne (funext fun x => by simpa [transpose_inv_transpose_inv] using congrFun h (transposeInverse₃ x))
  rw [s_ExactTransfers_St_inU k g ⟨_, g'.pos, _, c'⟩ σ _ _ ((same_trans sg sg').mono fun v ⟨x, x1, x2⟩ => ⟨x, x1, ?_⟩) i j]
  · simp [ArchimedeanSizeProduct]
  have u := Descent.unr k g v x x1
  have := s_GammaMultiplicativity_dualSatakeParametersInverse k _ v _ _ ((s_IwahoriForms_St_barS k v _ _).1 x x2) fun h => by simpa using u 0 (by simpa using h)
  rwa [Multiset.map_map, Multiset.map_congr rfl fun z hz => (by simp [← inv_eq_conj (u z hz)] : _ = id z), Multiset.map_id] at this

theorem s_sym (li : St_lie k) : St_sym k := by
  refine fun f S a l E C => ⟨fun φ cl sm σ => at_place σ (φ := φ) li fun 𝕜 _ P p1 p2 s => (p2 _ _ _).2 ?_, ?_⟩
  · borelize 𝕜
    obtain ⟨ν, hν⟩ := (haar_measure_and_test_functions_exist 𝕜 f.n).1
    obtain ⟨g, sg, i⟩ := C.inf σ
    exact s_ExactTransfers_St_wk2 𝕜 _ ν _ _ _ _ hν (s sm) ((globalArchimedeanVectors_kil_holds k 𝕜 P f ν _ p1 hν).2.1 g φ sg ((p2 _ _ _).1 i) cl)
  have B := adelic_analysis_basis_statement k
  have H1 : ∀ σ, 1 ≤ ArchimedeanSizeProduct (l σ) := fun σ => Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun x hx => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; simp
  have H0 : ∀ σ, ArchimedeanSizeProduct (l σ) ≠ 0 := fun σ => by linarith [H1 σ]
  have He : ∀ σ, ArchimedeanSizeProduct (l (InfinitePlace.mk σ).embedding) = ArchimedeanSizeProduct (l σ) := fun σ => (InfinitePlace.embedding_mk_eq σ).elim (fun e => by rw [e]) fun e => by rw [e, mirror k C]
  choose ϖ hϖ using fun v : Pl k => Proofs₂.RankinSelbergHolomorphy.unif_ex v
  choose x x1 x2 using fun e : ℤ => B.ex (fun w => ArchimedeanSizeProduct (l w.1.embedding) ^ (-e), fun w => ArchimedeanSizeProduct (l w.1.embedding) ^ (-e)) (fun v => if v ∈ S then ((ϖ v).val ^ a v) ^ e else 1)
    (S.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
  have iv : x 1 * x (-1) = 1 := B.ext _ _ (by rw [map_mul, x1, x1, map_one]; ext <;> simp [H0]) fun v => by rw [map_mul, x2, x2, map_one]; split_ifs <;> simp
  have nv : ∀ v, ‖pv v (x 1)‖ = if v ∈ S then (q v ^ a v)⁻¹ else 1 := fun v => by
    rw [x2]; split_ifs <;> simp [Proofs₂.TorusLaurentExpansion.nrm_unif adelic_analysis_basis_statement v (hϖ v)]
  have q1 : ∀ v : Pl k, 1 ≤ q v ^ a v := fun v => one_le_pow₀ (one_le_two.trans ((numberFieldPlaces_residueCard_holds k).1 v))
  have np : ∀ w, mixedEmbedding.normAtPlace w (pinf (x 1)) = (ArchimedeanSizeProduct (l w.embedding))⁻¹ := fun w => by
    have := abs_of_nonneg (zero_le_one.trans (H1 w.embedding))
    rcases w.isReal_or_isComplex with h | h
    · simp [x1, mixedEmbedding.normAtPlace_apply_of_isReal h, this]
    · simp [x1, mixedEmbedding.normAtPlace_apply_of_isComplex h, this]
  refine ⟨⟨x 1, x (-1), iv, mul_comm (x 1) _ ▸ iv⟩, ⟨fun σ => ?_, nv⟩, ⟨?_, fun v => ?_⟩, ?_⟩
  · simp only [sS, x1, He]; split_ifs <;> simp
  · simp only [mixedEmbedding.norm_eq_sup'_normAtPlace, Finset.sup'_le_iff, np]; exact fun w _ => inv_le_one_of_one_le₀ (H1 _)
  · rw [nv]; split_ifs; exacts [inv_le_one_of_one_le₀ (q1 v), le_rfl]
  have c1 := one_le_analyticConductor S a l 0
  rw [ln, ← Real.log_inv, ← Real.exp_log (zero_lt_one.trans_le c1), analyticConductor, mul_inv, mul_comm]
  congr 3
  · rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun h => hv (by simp [nv, show v ∉ S from h]), ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v hv => by simp [nv, hv]
  · have := map_sum (Multiset.mapAddMonoidHom fun z : ℂ => 1 + ‖z‖) l Finset.univ
    simp only [Multiset.coe_mapAddMonoidHom] at this
    simp only [mixedEmbedding.norm_apply, np, ofReal_zero, zero_mul, add_zero, this, Multiset.prod_sum, inv_pow, Finset.prod_inv_distrib, inv_inv]
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
    exact Finset.prod_congr rfl fun w _ => by
      rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun σ h => (Finset.mem_filter.1 h).2 ▸ He σ

end GeneralLinearForms.Growth
