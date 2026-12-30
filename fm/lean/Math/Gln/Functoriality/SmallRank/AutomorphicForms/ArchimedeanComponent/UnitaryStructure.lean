import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Arc
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
theorem pack' {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ]
    {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (h : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) : ∃ (E : URep H) (i : σ →ₗ[ℂ] E.E), Function.Injective i ∧ DenseRange i ∧
    (∀ φ : σ, ‖i φ‖ = (eLpNorm φ.1 2 (μ.restrict D)).toReal) ∧
    (∀ g (φ ψ : σ), ψ.1 = rt g φ.1 → i ψ = E.ρ g (i φ)) ∧ CompactApproximateIdentity (ur E) μ ∧
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → H), Continuous p →
      ∀ α : X → ℂ, Continuous α → ∀ φ : σ, ∃ ψ : σ, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        i ψ = ∫ x, α x • E.ρ (p x) (i φ) ∂ν := by
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  refine ⟨hsURep h hD hΓ, EisensteinContinuation.N.jH h.1, EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD, EisensteinContinuation.N.denseRange_jH h.1, EisensteinContinuation.N.norm_hilbertEmbedding h.1, fun g φ ψ e => ?_,
    compactApproximateIdentity_of_smoother h.1 hD hΓ hf hs, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩
  · exact (congrArg _ (Subtype.ext e)).trans (EisensteinContinuation.N.π0_j h.1 hD g φ).symm
  · obtain ⟨m, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv h.1 hD ν hp hα (.of_compactSpace _) φ
    exact ⟨_, rfl, e.symm⟩
open WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem dat' (π : Cusp K (Fin n)) {s} (hs : Cen π.1 s) (μ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))) (D) (hμ : μ.IsHaarMeasure)
    (hD : IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ) : ∃ d : Dat π, d.s = s ∧
    ∀ φ : π.1, ‖d.i φ‖ = (eLpNorm (res1 φ.1) 2 (μ.restrict D)).toReal := by
  obtain ⟨-, μ', D', hμ', hD', h⟩ := π.2
  replace h := LocalHarmonicAnalysis.StrongMultiplicityOne₂.cuspRep_change_fundamentalDomain hD hD' h
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  obtain ⟨E, i, i1, i2, i0, i3, i4, i5⟩ := pack' h hD Γ1_fin hf sm
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  refine ⟨⟨s, unitaryPullback E pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, i ∘ₗ r, i1.comp ri,
    (congrArg Dense (rs.range_comp i)).mpr i2, fun g φ => ?_,
    ⟨μ.map Subtype.val, ⟨fun C hC => ?_⟩, compactApproximateIdentity_ucomp_map_val E μ i4⟩, fun X _ _ _ _ _ ν _ p hp α hα φ => ?_⟩, rfl, fun φ => i0 (r φ)⟩
  · refine .trans ?_ (congrArg _ (i3 (AutomorphicRepresentationsGL.pj g) (r φ) ⟨_, h.1.2.1 _ _ (r φ).2⟩ rfl))
    rw [← map_smul]
    refine congrArg i (Subtype.ext (funext fun x => ?_))
    have := k _ φ.2 x.1 g
    rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  · rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top
  · obtain ⟨ψ, e1, e2⟩ := i5 X ν _ (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (fun x => α x * Complex.exp (s * tG (p x)))
      (by have := continuous_logNormDet (K := K) (ι := Fin n); fun_prop) (r φ)
    obtain ⟨ψ, rfl⟩ := rs ψ
    refine ⟨ψ, funext fun g => ?_, e2⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = _ from congrFun e1 (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
variable {π : Cusp K (Fin n)} (D : Dat π) {𝕜 : Type} [RCLike 𝕜]
include D in
set_option maxHeartbeats 4000000 in
theorem arch' (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {e : ℝ}
    (he : ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (χ : _) (a : A.E), BoundedIntertwiners A (ur D.E) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      (∀ g, χ g = Complex.exp (D.s * tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)))) ∧ Ch χ ∧ a ≠ 0 ∧
      π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap ((MonoidHom.inl _ _).comp j0) (LinearMap.range (cf A χ a)) π.1 T ∧
      (∀ f ∈ LinearMap.range (cf A χ a), T f ∈ π.fin) ∧ φ ∈ (LinearMap.range (cf A χ a)).map T} := by
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    obtain ⟨E, ip, hE, P⟩ := D.pk (NumberFieldFlath.flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (NumberFieldFlath.archimedeanMatrixGroup K n).cpt (adm_of (NumberFieldFlath.archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (NumberFieldFlath.ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((NumberFieldFlath.archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
        ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
          by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
    refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
    have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
    rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    refine s2 (this.resolve_left fun h => ?_)
    simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨(Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  let χ : GL (Fin n) 𝕜 → ℂ := fun g => Complex.exp (D.s * tG (j g))
  have hχ : Ch χ := ⟨⟨fun x => Complex.exp (D.s * (e * Real.log ‖(of x).det‖ : ℝ)), fun x hx =>
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm 𝕜 hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (he g)⟩,
    fun a b => by simp only [χ, map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [χ, tG_eq_zero_of_mem_KA (jK k hk)]⟩
  have := A.nontriv
  obtain ⟨a0, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨s, hs⟩ := (cf A χ a0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective A hχ ha))
  have hs' : ∀ u, s (cf A χ a0 u) = u := DFunLike.congr_fun hs
  refine ⟨A, χ, a0, hA, fun _ => rfl, hχ, ha, fun φ hφ => ?_⟩
  have kx := (D.fin_iff ⟨φ, hφ.1⟩).1 hφ
  have eφ := D.rp_i_eq_self ⟨φ, hφ.1⟩
  generalize D.i ⟨φ, hφ.1⟩ = x at kx eφ
  set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ U := kx
  let L : U →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) A (LinearMap.range L)
  let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
  have ad : ∀ b g y, adjoint (Φ b).1 (D.E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
  have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
    show ⟪_, U.starProjection _⟫_ℂ = _
    rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show D.E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, jK _ k.2, rfl⟩)]))
  have WV : W0 ≤ KFiniteVectorSpace A := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact kx.map (π' := ur A) (adjoint (Φ b).1).toLinearMap fun k hk => ⟨_, jK k hk, (ad b k x).symm⟩)
  let u := stdOrthonormalBasis ℂ W0
  have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  let β : A.E → B.E →L[ℂ] D.E.E := fun a => LinearMap.mkContinuous
    { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
  have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
    obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
    refine sub_eq_zero.1 (total D.E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
    · rintro g _ ⟨b, a, rfl⟩
      refine Submodule.subset_span ⟨B.ρ ⟨_, dec g⟩ b, A.ρ (p g.1) a, ?_⟩
      rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
    · rintro _ ⟨b, a, rfl⟩
      have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
        adjoint_inner_right] at this
      rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
  rw [show φ = ∑ i, (D.rp ((Φ (adjoint (β (u i).1) x)).1 (u i).1)).1 by
    rw [← Submodule.coe_sum, ← map_sum, ← ex, eφ]]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  have kc : IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (adjoint (β (u i).1) x) := kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
    fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  generalize adjoint (β (u i).1) x = c at kc
  have kf : ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ((Φ c).1 v.1) := fun v => by
    set Z := Submodule.span ℂ ((fun k => B.ρ k c) '' {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n})
    have : FiniteDimensional ℂ Z := kc
    have : FiniteDimensional ℂ (sp A v.1) := v.2
    let b2 : Z →ₗ[ℂ] sp A v.1 →ₗ[ℂ] D.E.E := LinearMap.mk₂ ℂ (fun b a => (Φ b.1).1 a.1) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift b2)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := k2 _ (mem_KA'.1 hk).1
    refine ⟨(⟨_, Submodule.subset_span ⟨⟨_, dec k⟩, mul_mem (inv_mem (jK _ m)) hk, rfl⟩⟩ : Z) ⊗ₜ
      ⟨_, kSpan_invariant A _ _ m _ (mem_kSpan_self A _)⟩, ?_⟩
    show (Φ (B.ρ _ c)).1 (A.ρ _ v.1) = D.E.ρ k _
    rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
  let T' : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
    π.1.subtype ∘ₗ D.rp ∘ₗ (Φ c).1.toLinearMap ∘ₗ (KFiniteVectorSpace A).subtype ∘ₗ s
  have eT : ∀ v, T' (cf A χ a0 v) = (D.rp ((Φ c).1 v.1)).1 := fun v => by simp [T', hs']
  have eI : ∀ v : KFiniteVectorSpace A, D.i (D.rp ((Φ c).1 v.1)) = (Φ c).1 v.1 := fun v => D.inclusion_representative_of_kFinite T (kf v)
  have hι : ∀ g y, (Φ c).1 (A.ρ g y) = D.E.ρ (j g) ((Φ c).1 y) := (Φ c).2
  clear_value T'
  generalize (Φ c).1 = ι at eT eI hι kf
  refine ⟨T', ?_, ?_, _, ⟨⟨_, WV (u i).2⟩, rfl⟩, eT _⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨by rw [eT]; exact (D.rp _).2, fun k hk => ?_, fun X g => ?_⟩
    · rw [rt_cf_eq_cf_kV A hχ a0 hk, eT, eT]
      refine congrArg Subtype.val (D.inj (a₂ := ⟨_, π.rinv _ _ (D.rp (ι v.1)).2⟩) ?_)
      exact (eI _).trans ((hι k v.1).trans ((congrArg _ (eI v).symm).trans (D.i_K (jK k hk) _).symm))
    · rw [show lieDerivativeAlong _ X _ = _ from lD_cf_eq_cf_DL_add A hχ a0 X v, eT, eT]
      refine D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (((Continuous.prodMk_left 1).comp cj).comp (continuous_expG X))
        (by simp [expG_zero]) (fun t => ?_) g
      rw [eI, eI]
      exact der A hχ ι (fun g => D.E.ρ (j g)) hι X v t
  · rintro _ ⟨v, rfl⟩
    rw [eT]
    exact (D.fin_iff _).2 ((eI v).symm ▸ kf v)
end UnitaryTraceComparison.Arc
