import Gln.AutomorphicForms.GeneralLinear.TemperedSphericalParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.InfinitesimalCharacterSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ClassData
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.Archimedean.UnitaryConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_SphT
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace GeneralLinearForms.Proofs₂.TemperedEverywhere_core GeneralLinearForms.Proofs₂.ComplexPlaceConjugation InfinitePlace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem twist_mul_conj_twist (u : ℝ) (F W : G k n → ℂ) (g : G k n) : ClassicalMaassForms.tw u F g * conj (ClassicalMaassForms.tw u W g) = F g * conj (W g) := by
  have : exp (u * lnd g * I) * conj (exp (u * lnd g * I)) = 1 := by
    rw [mul_conj, ← ofReal_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  simp only [ClassicalMaassForms.tw, map_mul]
  rw [mul_mul_mul_comm, this, mul_one]

theorem temperedAt_comp_conj {j : GL (Fin n) ℂ →* G k n} {φ : G k n → ℂ} (h : IsTemperedAtPlace j φ) : IsTemperedAtPlace (j.comp (ComplexPlaces.cjG n)) φ := by
  obtain ⟨ψ, h1, h2, μ, m1, m2, h3⟩ := h
  refine ⟨ψ, h1, h2, μ, m1, m2, fun ν hν p hp => ?_⟩
  have : BorelSpace (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker := ⟨rfl⟩
  have cc : Continuous (ComplexPlaces.cjG n) := Units.continuous_map (continuous_id.matrix_map continuous_conj)
  have hk : ∀ x : (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker, ComplexPlaces.cjG n x.1 ∈ (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker := fun x => by
    have h1 : x.1.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.1 x.2)
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show ((starRingEnd ℂ).mapMatrix x.1.val).det = 1
    rw [← RingHom.map_det, h1, map_one]
  let E : (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker ≃* (GeneralLinearGroup.det : GL (Fin n) ℂ →* ℂˣ).ker :=
    { toFun := fun x => ⟨_, hk x⟩
      invFun := fun x => ⟨_, hk x⟩
      left_inv := fun x => Subtype.ext (conjGL_involutive _)
      right_inv := fun x => Subtype.ext (conjGL_involutive _)
      map_mul' := fun x y => Subtype.ext (map_mul (ComplexPlaces.cjG n) x.1 y.1) }
  have cE : Continuous E := (cc.comp continuous_subtype_val).subtype_mk _
  exact (h3 _ (E.isHaarMeasure_map ν cE cE) p hp).comp_of_map cE.measurable.aemeasurable

variable [AdeleTopologyProperties k]

theorem mean (B : St_base) (tw : ClassicalMaassForms.St_Etw) (slz : ConverseTheoremPreliminaries.SliceMeasureIntegration) (sa2 : KernelsHeckeCharacters.St_sa2) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (hb : CompactWeightProperties) (nuk : ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure) (hpc : PoincareParseval.AllPlaceFactorProperties) {𝕜 : Type} [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (hP : P.Inf)
    (f : Form k) (hf : FxK P.j f.φ) (w : AdelicBoundedContinuous k f.n) (h : IsCuspForm (⇑w : G k f.n → ℂ)) (hc : InCuspidalClass ⟨f.n, f.pos, w, h⟩ w) (u : ℝ) (z1 : IsPositiveScalarInvariant (ClassicalMaassForms.tw u f.φ)) (z2 : IsPositiveScalarInvariant (ClassicalMaassForms.tw u w))
    (hip : ip (ClassicalMaassForms.tw u f.φ) (ClassicalMaassForms.tw u w) ≠ 0) : ∃ v₀, InCuspidalClass ⟨f.n, f.pos, w, h⟩ v₀ ∧ FxK P.j v₀ := by
  obtain ⟨ν, hν⟩ := nuk 𝕜 f.n
  obtain ⟨cb', bb, bi, b0⟩ := hb 𝕜 f.n ν hν
  obtain ⟨hprob, hU, hinv⟩ := hν
  have A := hpc k 𝕜 P f.n
  have fin := (slz k f.n f.pos).1
  have hj : Measurable (P.j : GL (Fin f.n) 𝕜 → G k f.n) := A.cont.1.measurable
  have hβ : Integrable bK ν := Integrable.of_bound cb'.measurable.aestronglyMeasurable 2 (hU.mono fun o ho => (bb o ho).1)
  obtain ⟨η, S, a, M, h1, h2, h3, h4⟩ := cl_data B _ _ hc
  refine ⟨cb hβ hj w, h4 _ M (in_cb_of_in_translate B _ hj w η S a (fun v hv => (h1.2.2 v hv).1) fun x _ =>
      ((hsp k _ η S ∅ a 1 fun v hv => (h1.2.2 v hv).1).2 w).1 _ (fun u _ => (A.ap u (hP.fin u)).1 x) h1) h2 (lev_cb_of_lev_translate _ hj w _ M fun x _ => by
      rw [← (A.inf hP.fin).1 x]
      exact ((hsp k _ 1 Set.univ Set.univ (fun _ => 0) M fun v hv => absurd trivial hv).2 w).2 _ h3) fun h0 => ?_, fun o ho hd g => ?_⟩
  · obtain ⟨F, hF⟩ := exists_boundedContinuous_of_cuspForm f.cusp
    obtain ⟨F', hF'⟩ := exists_boundedContinuous_of_cuspForm ((tw k _ u f.φ).2.2.2.1 f.cusp)
    obtain ⟨W, hW⟩ := exists_boundedContinuous_of_cuspForm ((tw k _ u w).2.2.2.1 h)
    have b1 : IsBoundedAutomorphicScalarFixed F' := hF' ▸ bz B tw f.cusp z1
    have b2 : IsBoundedAutomorphicScalarFixed W := hW ▸ bz B tw h z2
    have e : ∀ y, ∫ g, f.φ (g * y) * conj (w (g * y)) ∂mu0 k f.n = ip (ClassicalMaassForms.tw u f.φ) (ClassicalMaassForms.tw u w) := fun y => by
      have := (sa2 k _ F' (star W) f.pos b1.1 b1.2.2.1 b1.2.2.2 (F'.integrable _) (fun γ g h => congrArg conj (b2.2.2.1 γ g h)) fun x g => congrArg conj (b2.2.2.2 x g)).1 y
      simp only [← twist_mul_conj_twist u f.φ w, ← hF', ← hW]
      exact this
    have e2 := innerProduct_convolution_right hβ hj F w
    rw [h0, integral_congr_ae (g := fun x => conj (bK x) * ip (ClassicalMaassForms.tw u f.φ) (ClassicalMaassForms.tw u w)) (hU.mono fun x hx => by
      by_cases b : bK x = 0
      · simp [b]
      · beta_reduce
        rw [← e (P.j x)]
        simp only [hf x hx ((bb x hx).2 b), hF, ip]), integral_mul_const, integral_conj] at e2
    exact mul_ne_zero ((map_ne_zero _).2 b0) hip (e2.symm.trans (by simp [ip]))
  · rw [cb_apply_eq_integral, cb_apply_eq_integral]
    conv_rhs => rw [← (hinv o ho).1]
    refine Eq.trans ?_ (integral_map (f := fun x => bK x * w (g * P.j x)) (measurable_const_mul o).aemeasurable (cb'.mul (w.continuous.comp (continuous_const.mul A.cont.1))).measurable.aestronglyMeasurable).symm
    exact integral_congr_ae (hU.mono fun x hx => by simp only [(bi o x ho hd).1, map_mul, mul_assoc])

theorem zero (l l' : Multiset ℂ) (h : ∀ z ∈ l, 0 ≤ z.re) (h' : ∀ z ∈ l', 0 ≤ z.re) (e : (l + l').sum.re = 0) : ∀ z ∈ l, z.re = 0 := by
  intro z hz
  have h1 : ∀ x ∈ (l + l').map re, 0 ≤ x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact (Multiset.mem_add.1 hy).elim (h y) (h' y)
  have h2 := Multiset.single_le_sum h1 _ (Multiset.mem_map_of_mem _ (Multiset.mem_add.2 (Or.inl hz)))
  have h3 : ((l + l').map re).sum = (l + l').sum.re := (map_multiset_sum reAddGroupHom _).symm
  exact le_antisymm (h2.trans_eq (h3.trans e)) (h z hz)

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → ClassicalMaassForms.St_Etw → ClassicalMaassForms.GoodSpaceContainsEigenform → GodementJacquet.St_orth → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → SmoothVectors₃.LevelEigenspaceClosed → SphericalVectors.CompactWeightProperties → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → LocalZetaFunction.SatakeParametersUnique → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → ExactTransfers.St_max → ExactTransfers.ConjugateInfinitesimalRealPartZero → TemperedSphericalParameters.TemperedSphericalParametersGlobal → TemperedSphericalParameters.SphericalParametersImaginary := by
  intro B hq tw e0 orth slz sa2 hsp hb nuk sU exE pc pcI hm wk kil mx trI glo k _ _ τ f l hl hs ht
  have := B.adl k
  obtain ⟨Q, q1, q2, q3⟩ := spc exE pc pcI hm wk kil f hl
  obtain ⟨w, h, u, hQ, hc, -, hae, z1, z2, hip⟩ := out2 B hq tw e0 orth f ∅ (fun _ => 0) (fun _ h => absurd h (Finset.notMem_empty _)) Q q1 q2
  obtain ⟨g, -, g2, g3⟩ := mx k ⟨f.n, f.pos, w, h⟩ (hc.2.1.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)
  obtain ⟨m, hm1⟩ := g3.2.1 τ
  obtain rfl : m = l := q3 w h hQ hc g m g2 hm1
  obtain ⟨m', hm2⟩ := g3.2.1 (ComplexEmbedding.conjugate τ)
  have tp : (∀ x hx, IsTemperedAtPlace (infinitePlaceEmbedding x (Completion.ringEquivRealOfIsReal hx)) (⇑w)) ∧ ∀ x hx, IsTemperedAtPlace (infinitePlaceEmbedding x (Completion.ringEquivComplexOfIsComplex hx)) (⇑w) := by
    rcases ht with ⟨hE, t⟩ | t
    · have tr : ∀ {K : Type} [Field K] [TopologicalSpace K] {j : GL (Fin f.n) K →* G k f.n}, IsTemperedAtPlace j f.φ → IsTemperedAtPlace j w := fun ⟨ψ, p1, p2, p3⟩ =>
        ⟨ψ, p1, (hE.and (hae.and p2)).mono fun v ⟨⟨b, e1⟩, e2, e3⟩ a ha => sU k v _ _ _ _ h.ne (e2 b e1) ha ▸ e3 b e1, p3⟩
      exact ⟨fun x hx => tr (t.2.1 x hx), fun x hx => tr (t.2.2.1 x hx)⟩
    · exact ⟨(t ⟨f.n, f.pos, w, h⟩ rfl).2.1, (t ⟨f.n, f.pos, w, h⟩ rfl).2.2.1⟩
  have key : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) σ r, P.Inf → P.InfinitesimalCharacterCompatible σ → HasInfinitesimalCharacter σ g.φ r → FxK P.j f.φ → IsTemperedAtPlace P.j (⇑w) → ∀ z ∈ r, 0 ≤ z.re := fun 𝕜 _ P σ r p1 p2 hr hf t => by
    obtain ⟨v₀, v1, v2⟩ := mean B tw slz sa2 hsp hb nuk pc P p1 f hf w h hc u z1 z2 hip
    exact glo k 𝕜 P ⟨f.n, f.pos, w, h⟩ g v₀ r p1 v1 v2 t g2 ((p2 _ _ _).1 hr)
  rcases hs with ⟨hr, hs⟩ | ⟨hr, hs⟩
  · have hw : (InfinitePlace.mk τ).IsReal := isReal_mk_iff.2 hr
    obtain ⟨P, p1, p2, p3⟩ := (pcI k _ τ rfl).1 (Completion.ringEquivRealOfIsReal hw)
    have := key ℝ P τ m p1 p2 hm1 (p3 _ ▸ fun o h1 h2 => hs _ o h1 (h2 (Module.finrank_self ℝ))) (p3 _ ▸ tp.1 _ hw)
    exact zero m m this this (trI k g τ m m hm1 (by rwa [ComplexEmbedding.isReal_iff.1 hr]))
  · have hw : (InfinitePlace.mk τ).IsComplex := not_isReal_iff_isComplex.1 fun e => hr (isReal_mk_iff.1 e)
    have c₀ : Continuous (Completion.ringEquivComplexOfIsComplex hw) := (Completion.isometry_extensionEmbedding _).continuous
    have x₀ : ∀ x : k, Completion.ringEquivComplexOfIsComplex hw (algebraMap k _ x) = (InfinitePlace.mk τ).embedding x :=
      fun x => Completion.extensionEmbedding_coe _ _
    have cc : Continuous (starRingAut : ℂ ≃+* ℂ) := continuous_star
    obtain ⟨e, e1, e2, e3⟩ : ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ (∀ x : k, e (algebraMap k _ x) = τ x) ∧ IsTemperedAtPlace (infinitePlaceEmbedding _ e) (⇑w) := by
      rcases mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ)).symm with h | h
      · exact ⟨_, c₀, fun x => by rw [x₀, ← h], tp.2 _ hw⟩
      · refine ⟨(Completion.ringEquivComplexOfIsComplex hw).trans starRingAut, cc.comp c₀, fun x => ?_, by rw [jc]; exact temperedAt_comp_conj (tp.2 _ hw)⟩
        show star (Completion.ringEquivComplexOfIsComplex hw (algebraMap k _ x)) = _
        rw [x₀, ← h]; exact star_star _
    obtain ⟨P, p1, p2, p3⟩ := (pcI k _ τ rfl).2 e e1 e2
    obtain ⟨P', r1, r2, r3⟩ := (pcI k _ _ (mk_conjugate_eq τ)).2 (e.trans starRingAut) (cc.comp e1) fun x => congrArg star (e2 x)
    refine zero m m' (key ℂ P τ m p1 p2 hm1 (p3 _ ▸ fun o h1 _ => hs e e1 e2 o h1) (p3 _ ▸ e3)) (key ℂ P' _ m' r1 r2 hm2 ?_ ?_) (trI k g τ m m' hm1 hm2)
    · rw [r3, jc]
      exact fun o h1 _ => hs e e1 e2 _ (ArchimedeanUnitaryConjugation.conj_mul_conjTranspose_eq_one o h1)
    · rw [r3, jc]
      exact temperedAt_comp_conj e3

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_SphT
