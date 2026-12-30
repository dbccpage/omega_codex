import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.PureVectors
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.CuspidalMatrixCoefficients
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ EisensteinContinuation.N WhittakerModels
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG eR eC)
open AutomorphicRepresentationsGL.Loc (cp Kf cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem exists_inner_eq_petersson_integral (hn : 0 < n) (hu : π.Unitary) (b : Bool) (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] :
    ∃ (D : Dat π) (h : _) (W : _), Md b ν (tE D h) D.i W ∧ ∃ (μ : Measure (G1 K (Fin n))) (D0 : Set _), μ.IsHaarMeasure ∧
      IsFundamentalDomain (Γ1 K (Fin n)) D0 μ ∧ ∀ φ φ' : π.1, ⟪D.i φ', D.i φ⟫_ℂ = ∫ y in D0, φ.1 y.1 * conj (φ'.1 y.1) ∂μ := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, s0, hs⟩ := hu
  obtain ⟨-, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D hμ hD
  have := WhittakerFunctionals.right_of_lattice μ hD hf
  let r := (res1 (K := K) (ι := Fin n)).submoduleMap π.1
  have rs := (res1 (K := K) (ι := Fin n)).submoduleMap_surjective π.1
  have ri : Function.Injective r := fun a b e => Subtype.ext (funext fun g => by
    rw [hs.eq a.2, hs.eq b.2]; exact congrArg _ (congrFun (congrArg Subtype.val e) (AutomorphicRepresentationsGL.pj g)))
  have k : ∀ φ ∈ π.1, ∀ g x, φ (g * x) = Complex.exp (s * tG g) * (Complex.exp (s * tG x) * φ (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj x).1) :=
    fun φ hφ g x => by rw [hs.eq hφ, logNormDet_mul, AutomorphicRepresentationsGL.normOneProj_mul]; push_cast; rw [mul_add, Complex.exp_add, mul_assoc]
  have cv : ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
      (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] (p : X → G K n), Continuous p → ∀ α : X → ℂ, Cc α →
      ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
        jH h.1 (r ψ) = ∫ x, (α x * Complex.exp (s * tG (p x))) • π0 h.1 (pj (p x)) (jH h.1 (r φ)) ∂ν :=
    fun X _ _ _ _ ν _ _ p hp α hα φ => by
    obtain ⟨m, e2⟩ := integral_smul_rep_jH_eq_jH_conv h.1 hD ν (AutomorphicRepresentationsGL.continuous_normOneProj.comp hp) (α := fun x => α x * Complex.exp (s * tG (p x)))
      (hα.1.mul ((cS s s0).cont.comp hp)) hα.2.mul_right (r φ)
    obtain ⟨ψ, e1⟩ := rs ⟨_, m⟩
    refine ⟨ψ, funext fun g => ?_, (congrArg _ e1).trans e2.symm⟩
    rw [hs.eq ψ.2, show ψ.1 (AutomorphicRepresentationsGL.pj g).1 = ∫ x, _ ∂ν from congrFun (congrArg Subtype.val e1) (AutomorphicRepresentationsGL.pj g), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [k _ φ.2 g (p x)]
    show _ * (_ * φ.1 (AutomorphicRepresentationsGL.pj g * AutomorphicRepresentationsGL.pj (p x)).1) = _
    ring
  have fc : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → G K n)) := ⟨fun C hC => by
    rw [me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top⟩
  have ca := compactApproximateIdentity_ucomp_map_val (hsURep h hD Γ1_fin) μ (compactApproximateIdentity_of_smoother h.1 hD Γ1_fin hf sm)
  let d : Dat π := ⟨s, unitaryPullback (hsURep h hD Γ1_fin) pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩, jH h.1 ∘ₗ r,
    (EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD).comp ri, (congrArg Dense (rs.range_comp (jH h.1))).mpr (denseRange_jH h.1), fun g φ => by
      refine .trans ?_ (congrArg _ (π0_j h.1 hD (AutomorphicRepresentationsGL.pj g) (r φ)).symm)
      rw [← map_smul]
      refine congrArg (jH h.1) (Subtype.ext (funext fun x => ?_))
      have := k _ φ.2 x.1 g
      rw [tG_eq_zero_of_mem_G1, AutomorphicRepresentationsGL.normOneProj_coe] at this
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
      exact this, ⟨_, fc, ca⟩,
    fun X _ _ _ _ _ ν _ p hp α hα φ => cv X ν p hp α ⟨hα, .of_compactSpace _⟩ φ⟩
  obtain ⟨W, S, hW⟩ := exSt' (additiveCharacter_property b) hD
  have le : π.1.map res1 ≤ C2S (Γ1 K (Fin n)) μ D ∅ := fun φ a => let c := h.1.1 a; ⟨c.1, c.2.1, c.2.2.1, fun _ h => h.elim⟩
  obtain ⟨U, -, t1, t2⟩ := RestrictedProductFlath.exists_inc h.1 hD (cuspidalL2Space_closed_invariant hD) le
  obtain ⟨W, M⟩ : ∃ W, Md b ν (tE d s0) d.i W := by
   refine exists_whittakerModel_of_smoothing b ν d s0 hD U (fun φ => ⟨_, t1 (r φ), rfl⟩) (fun g x => t2 _ x) fc ca (fun a ha x hx => ?_)
    fun a ha φ => cv _ ν (fun x => (x, 1)) (Continuous.prodMk_left 1) a ha φ
   obtain ⟨φ, e⟩ := S.mem ν h.1 ha (v := x) hx
   obtain ⟨φ, rfl⟩ := rs φ
   exact ⟨φ, e⟩
  refine ⟨d, s0, W, M, μ, D, hμ, hD, fun φ φ' => (inner_hilbertEmbedding h.1 (r φ) (jH h.1 (r φ'))).trans (integral_congr_ae ?_)⟩
  filter_upwards [jH_ae_eq_restrict h.1 (r φ')] with y hy
  exact congrArg (fun z => _ * conj z) hy
theorem ex_one {b} {π : Cusp K (Fin n)} (g : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (ψb b v)) : ∃ W, Adm b π W ∧ ∀ p, W p 1 = 1 := by
  obtain ⟨α, a⟩ := C4.ae_hecke π
  have u : ∀ᶠ v in cofinite, Unram v (ψb (K := K) b v) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)).mono fun v h => by
    cases b
    exacts [C4.ψf v ▸ unram_inv h, C4.ψt v ▸ h]
  have : ∀ v, ∃ W ∈ Wh (π.loc v) (ψb b v), W 1 = 1 ∧ (HeckeM (π.loc v) (α v) ∧ Unram v (ψb b v) →
      ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) := fun v => by
    by_cases e : HeckeM (π.loc v) (α v) ∧ Unram v (ψb b v)
    · obtain ⟨W, p, q⟩ := sph_cs (g v).good e.1 (g v).choose_spec.c e.2 (g v).gen
      exact ⟨W, p, cs_one q, fun _ k hk => cs_K q hk⟩
    · obtain ⟨W, p, q⟩ := (g v).one
      exact ⟨W, p, q, fun z => absurd z e⟩
  choose W p q r using this
  exact ⟨W, ⟨p, (a.and u).mono fun v h => ⟨q v, r v h⟩⟩, q⟩
def RealBlockMatrix (M : ArchimedeanMatrixAlgebra₂ K n) : Matrix ((Σ _ : AutomorphicRepresentationsGL.RP K, Fin n × RealBasisIndex ℝ) ⊕ Σ _ : CP K, Fin n × RealBasisIndex ℂ)
    ((Σ _ : AutomorphicRepresentationsGL.RP K, Fin n × RealBasisIndex ℝ) ⊕ Σ _ : CP K, Fin n × RealBasisIndex ℂ) ℝ :=
  fromBlocks (blockDiagonal' fun w => of (rl (M.1 w))) 0 0 (blockDiagonal' fun w => of (rl (M.2 w)))
theorem Lm_add (x y : ArchimedeanMatrixAlgebra₂ K n) : RealBlockMatrix (x + y) = RealBlockMatrix x + RealBlockMatrix y := by
  simp only [RealBlockMatrix, fromBlocks_add, add_zero, ← blockDiagonal'_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; rfl
theorem Lm_smul (c : ℝ) (x : ArchimedeanMatrixAlgebra₂ K n) : RealBlockMatrix (c • x) = c • RealBlockMatrix x := by
  simp only [RealBlockMatrix, fromBlocks_smul, smul_zero, ← blockDiagonal'_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]; rfl
theorem fix_test (ν : Measure (ArchimedeanGL₃ K n)) [ν.IsHaarMeasure] (E : URep (ArchimedeanGL₃ K n)) (u : Bool → E.E)
    (hu : ∀ i, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (ArchimedeanMaximalCompactGL K n) (u i)) :
    ∃ a, (glL (AutomorphicRepresentationsGL.RP K) (CP K) n).Test a ∧ ∀ i, ∫ g, a (rI g) • E.ρ g (u i) ∂ν = u i := by
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := HarishChandraAdmissibility.exists_smooth_conjInvariant_fixing_kFinite ν (archimedeanMatrixGroup K n) E u hu univ_mem
  let L : ArchimedeanMatrixAlgebra₂ K n → (archimedeanMatrixGroup K n).ι → (archimedeanMatrixGroup K n).ι → ℝ := RealBlockMatrix
  have l : IsLinearMap ℝ L := ⟨Lm_add, Lm_smul⟩
  have e : ∀ g, a (L (rI g)) = α g := fun g => (a2 g).symm
  exact ⟨fun M => a (L M), ⟨a1.comp (IsLinearMap.mk' L l).toContinuousLinearMap.contDiff, by
    rwa [show (fun g => a (L ((glL _ _ n).r g))) = α from funext e]⟩, by simpa only [e] using a4⟩
theorem ex_T {j0 : GL (Fin n) ℂ →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) ℂ} (P : InfinitePlaceEmbedding₂ j0 p) (E : URep (ArchimedeanGL₃ K n))
    (A : URep (GL (Fin n) ℂ)) (h : BoundedIntertwiners A (ur E) j0 ≠ ⊥) : ∃ T ∈ BoundedIntertwiners A (ur E) j0, ∃ c : ℂ, c ≠ 0 ∧
      (∀ u u', ⟪T u, T u'⟫_ℂ = c * ⟪u, u'⟫_ℂ) ∧ ∀ u ∈ KFiniteVectorSpace A, GlobalFlathSymplectic.IsKFiniteVector₂ (ur E) (ArchimedeanMaximalCompactGL K n) (T u) := by
  obtain ⟨B, Φ, a, b⟩ := multiplicitySpaceIrreducible_holds (H := ArchimedeanGL₃ K n) _ p.ker j0 p.ker.subtype ⟨P.cj, continuous_subtype_val,
    fun x y => P.cm x y.1 y.2, fun g => ⟨p g, ⟨(j0 (p g))⁻¹ * g, by simp [MonoidHom.mem_ker, P.pj]⟩, by simp⟩⟩ E A h
  have cl : IsClosed (p.ker : Set (ArchimedeanGL₃ K n)) := isClosed_singleton.preimage P.cp
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup cl
  obtain ⟨x, x0, kx⟩ := GlobalFlathSymplectic.ex_kf B ((ArchimedeanMaximalCompactGL K n).subgroupOf p.ker)
    (cl.isClosedEmbedding_subtypeVal.isCompact_preimage (archimedeanMatrixGroup K n).cpt)
  refine ⟨_, (Φ x).2, _, inner_self_ne_zero.2 x0, b x x, fun u hu => GlobalFlathSymplectic.IsKFiniteVector₂.mono (kf_mul (ur E)
    (A := j0 '' UnitaryMaximalCompact ℂ (Fin n)) (B := Subtype.val '' ((ArchimedeanMaximalCompactGL K n).subgroupOf p.ker : Set p.ker)) ?_ ?_ ?_) fun k hk => ?_⟩
  · rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩; exact P.cm y z.1 z.2
  · exact GlobalFlathSymplectic.IsKFiniteVector₂.map (π := ur A) hu (Φ x).1.toLinearMap (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, ((Φ x).2 k u).symm⟩)
  · exact GlobalFlathSymplectic.IsKFiniteVector₂.map (π := ur B) (π' := ur E) kx ⟨⟨fun y => (Φ y).1 u, fun y z => by simp⟩, fun c y => by simp⟩
      (by rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, (a k x u).symm⟩)
  · exact ⟨j0 (p k), ⟨_, P.k2 k hk, rfl⟩, (j0 (p k))⁻¹ * k, ⟨⟨(j0 (p k))⁻¹ * k, by simp [MonoidHom.mem_ker, P.pj]⟩,
      Subgroup.mem_subgroupOf.2 (mul_mem (inv_mem (P.k1 _ (P.k2 k hk))) hk), rfl⟩, by simp⟩
theorem exists_JS_ne_bot (D : Dat π) (h : D.s.re = 0) : ∃ E, JS' E (tE D h) ≠ ⊥ := by
  obtain ⟨μ, _, ca⟩ := D.compactApproximateIdentity₂
  obtain ⟨⟨E, hE⟩, -⟩ := unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI D.E μ ca
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hE
  refine ⟨twU E ((cS D.s h).comp (MonoidHom.inl _ _) (Continuous.prodMk_left 1)), (Submodule.ne_bot_iff _).2
    ⟨T, ⟨fun g u => (map_smul T _ _).trans (congrArg _ (hT.1 g u)), ?_⟩, T0⟩⟩
  filter_upwards [hT.2, Kf_open.mem_nhds (one_mem _)] with k a hk u
  refine (tρ D h _ _).trans ?_
  rw [character_eq_one_of_mem_normOne h (Loc.KA_le_G1 heckeAbs (mem_KA'.2 ⟨one_mem _, hk⟩)), one_smul]; exact a u
theorem hom_E (D : Dat π) (h : D.s.re = 0) (D' : Dat π) (h' : D'.s.re = 0) {E' : URep (ArchimedeanGL₃ K n)} (hE' : JS' E' (tE D' h') ≠ ⊥)
    {G0 : Type} [Group G0] [TopologicalSpace G0] {A : URep G0} {j0 : G0 →* ArchimedeanGL₃ K n}
    (hA : BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥) : BoundedIntertwiners A (ur E') j0 ≠ ⊥ := by
  obtain ⟨E, hE⟩ := exists_JS_ne_bot D h
  obtain ⟨e, he⟩ := unitaryEquiv_of_local_components E E' (fun w => let ⟨A, a, b⟩ := exists_common_archimedean_component (plR w) D h D' h' ((same_self π).1 w)
      ⟨A, GlobalFlathSymplectic.hom_down StrongMultiplicityOne₂.flI.toGen2 hE a, GlobalFlathSymplectic.hom_down StrongMultiplicityOne₂.flI.toGen2 hE' b⟩)
    fun w => let ⟨A, a, b⟩ := exists_common_archimedean_component (plC w) D h D' h' ((same_self π).2 w)
      ⟨A, GlobalFlathSymplectic.hom_down StrongMultiplicityOne₂.flI.toGen2 hE a, GlobalFlathSymplectic.hom_down StrongMultiplicityOne₂.flI.toGen2 hE' b⟩
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 (GlobalFlathSymplectic.hom_down StrongMultiplicityOne₂.flI.toGen2 hE hA)
  exact (Submodule.ne_bot_iff _).2 ⟨e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T,
    fun g u => (congrArg e (hT g u)).trans (he _ _), fun z => T0 (ContinuousLinearMap.ext fun u =>
      e.injective ((DFunLike.congr_fun z u).trans (map_zero e).symm))⟩
theorem l2_eq {μ μ₁ : Measure (G1 K (Fin n))} {D D₁} (a : μ.IsHaarMeasure) (b : μ₁.IsHaarMeasure)
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) (h1 : IsFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁) :
    ∃ c : ℂ, ∀ φ ∈ π.1, ∀ φ' ∈ π.1, ∫ y in D, φ y.1 * conj (φ' y.1) ∂μ = c * ∫ y in D₁, φ y.1 * conj (φ' y.1) ∂μ₁ := by
  have e := Measure.isMulLeftInvariant_eq_smul μ μ₁
  generalize Measure.haarScalarFactor μ μ₁ = c at e
  have c0 : c ≠ 0 := by rintro rfl; exact NeZero.ne μ (by simpa using e)
  refine ⟨(c : ℝ), fun φ p φ' q => ?_⟩
  have h2 : IsFundamentalDomain (Γ1 K (Fin n)) D₁ μ := h1.mono (e ▸ Measure.smul_absolutelyContinuous)
  rw [hD.setIntegral_eq h2 fun γ x => by
    obtain ⟨-, _, _, -, -, h⟩ := π.2
    have x1 := (h.1.1 ⟨φ, p, rfl⟩).2.1 γ.1 γ.2 x
    have x2 := (h.1.1 ⟨φ', q, rfl⟩).2.1 γ.1 γ.2 x
    exact congrArg₂ (fun y z => y * conj z) x1 x2, e, Measure.restrict_smul, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]
set_option maxHeartbeats 1000000 in
theorem coefSpan (sc : ScOf) : H.CoefSpan := by
  intro K _ _ n π w D h A μ₁ D₁ hn hu hμ₁ hD₁ hA u ku v kv
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  obtain ⟨d, s0, W, M, μ, D0, hμ, hD, l2⟩ := exists_inner_eq_petersson_integral hn hu true ν
  obtain ⟨c0, hc0⟩ := l2_eq (π := π) hμ hμ₁ hD hD₁
  obtain ⟨E1, hE⟩ := exists_JS_ne_bot d s0
  obtain ⟨T, hT, c, c1, c2, kT⟩ := ex_T (plC w) E1 A (hom_E D h d s0 hE hA)
  obtain ⟨a, ta, ha⟩ := fix_test ν E1 (fun i => T (if i then u else v)) fun i => kT _ (by cases i <;> assumption)
  have := E1.nontriv
  obtain ⟨x1, hx⟩ := exists_ne (0 : E1.E)
  obtain ⟨b0, tb, x0⟩ := ex_t (ν := ν) hx
  obtain ⟨κ, a0, t0, n0⟩ := M.nz hn hE x0
  have hΛ := M.wf E1 κ
  have F := M.fac sc hn hu (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE) hΛ t0 n0
  obtain ⟨μ', _, ca⟩ := M.compactApproximateIdentity₂
  obtain ⟨ip, P⟩ := (unitaryFlathProperty_holds _ _ _ _ StrongMultiplicityOne₂.flI (tE d s0) μ' ca).2 E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  obtain ⟨rp, hr⟩ := M.rp
  obtain ⟨l, l0, hl⟩ := M.core hr sc hn hu hE hΛ t0 n0
  obtain ⟨Φ0, -, e0, -, w0⟩ := hl a0 _ t0
  obtain ⟨-, g2⟩ := fin_fac (b := true) P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩ l0 e0 n0 fun y k => by
    simpa only [inv_one, one_mul] using w0 y 1 k
  obtain ⟨W0, p, q⟩ := ex_one (b := true) (π := π) fun v => C4.ψt v ▸ C4.gw (facEx sc) hn hu v
  obtain ⟨y, hy⟩ := g2 W0 p
  have y0 : ip y y ≠ 0 := fun z => by
    have := P.pd.1 y (by rintro rfl; simpa [q] using hy 1)
    rw [z] at this; exact lt_irrefl _ this
  have key : ∀ i : Bool, ∃ φ : π.1, d.i φ = y.1 (T (if i then u else v)) ∧ H.HasProductWhittakerFunction π φ.1 ∧
      IsRightTranslationFinite ((jC w) '' (UnitaryMaximalCompact ℂ (Fin n) : Set _)) φ.1 := fun i => by
    have kx := kT (if i then u else v) (by cases i <;> assumption)
    obtain ⟨Φ, f1, -, f2, f3⟩ := hl a (T (if i then u else v)) ta
    have e := (f1 y).trans (congrArg y.1 (ha i))
    refine ⟨Φ y, e, ⟨(Φ y).2, f2 (.inr kx) y, _, W0, (F.2 a _ ta).1, p,
      funext fun g => (f3 y g.1 g.2).trans (congrArg _ (hy g.2))⟩, ?_⟩
    have : FiniteDimensional ℂ _ := kx
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => E1.ρ k (T (if i then u else v))) ''
      (ArchimedeanMaximalCompactGL K n : Set _))).map (π.1.subtype ∘ₗ rp ∘ₗ y.1.toLinearMap)) (Submodule.span_le.2 ?_)
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨_, (plC w).k1 k hk, rfl⟩, ?_⟩
    exact congrArg Subtype.val ((congrArg rp ((y.2.1 _ _).trans ((congrArg _ e.symm).trans (M.eqv _ _).symm))).trans (hr _))
  obtain ⟨φ', e', p', f'⟩ := key true
  obtain ⟨φ, e, p1, f1⟩ := key false
  refine ⟨1, fun _ => (ip y y * c)⁻¹ * c0, fun _ => φ.1, fun _ => φ'.1, fun _ => ⟨Submodule.subset_span p1,
    Submodule.subset_span p', p1.2.1, p'.2.1, f1, f'⟩, fun g => ?_⟩
  have z := (l2 ⟨_, π.rinv (jC w g) _ φ.2⟩ φ').trans (hc0 _ (π.rinv (jC w g) _ φ.2) _ φ'.2)
  rw [M.eqv, e, e'] at z
  have z2 : (tE d s0).ρ (jC w g) (y.1 (T v)) = y.1 (T (A.ρ g v)) := ((congrArg y.1 (hT g v)).trans (y.2.1 _ _)).symm
  simp only [if_true, Bool.false_eq_true, if_false] at z
  rw [z2, P.inner_eq, c2] at z
  rw [Fin.sum_univ_one, mul_assoc]
  exact ((eq_inv_mul_iff_mul_eq₀ (mul_ne_zero y0 c1)).2 ((mul_assoc _ _ _).trans z))
end RankinSelbergTheory.CuspidalMatrixCoefficients
