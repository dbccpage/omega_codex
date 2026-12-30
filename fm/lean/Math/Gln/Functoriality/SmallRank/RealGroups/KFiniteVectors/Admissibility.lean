import Gln.Functoriality.SmallRank.RealGroups.KFiniteVectors.CommutingOperators
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.HarishChandraIrreducibility
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact Kf_compact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
theorem conv' {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] {p : X → AutomorphicRepresentationsGL.GA K (Fin n)} (hp : Continuous p)
    {α : X → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) (φ : π.1) :
    ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
      D.i ψ = ∫ x, (α x * Complex.exp (D.s * tG (p x))) • D.E.ρ (p x) (D.i φ) ∂ν := by
  have := isCompact_iff_compactSpace.1 hs.isCompact
  have m : MeasurableSet (tsupport α) := hs.isCompact.measurableSet
  have : IsFiniteMeasure (ν.comap (Subtype.val : tsupport α → X)) := ⟨by
    rw [(MeasurableEmbedding.subtype_coe m).comap_apply, image_univ, Subtype.range_coe]
    exact hs.isCompact.measure_lt_top⟩
  obtain ⟨ψ, e1, e2⟩ := D.conv (tsupport α) (ν.comap Subtype.val) (fun x => p x.1) (hp.comp continuous_subtype_val)
    (fun x => α x.1) (hα.comp continuous_subtype_val) φ
  refine ⟨ψ, e1.trans (funext fun g => ?_), e2.trans ?_⟩
  · rw [integral_subtype_comap m fun x => α x * φ.1 (g * p x), setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  · rw [integral_subtype_comap m fun x => (α x * Complex.exp (D.s * tG (p x))) • D.E.ρ (p x) (D.i φ),
      setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_smul]]
theorem adm {x} (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : ∃ W : Submodule ℂ D.E.E, FiniteDimensional ℂ W ∧
    ∀ c : D.E.E →L[ℂ] D.E.E, (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ∀ y, c (D.E.ρ k y) = D.E.ρ k (c y)) → c x ∈ W := by
  have T : Tp K n := tp
  obtain ⟨E, ip, -, P⟩ := D.pk (flI T)
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (NumberFieldFlath.ArchimedeanGeneralLinear K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have k1 : ∀ b ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨hb, one_mem _⟩
  obtain ⟨J, Jo, -, hJ⟩ := T.1 _ (inter_mem (D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 hx) (T.2.mem_nhds (one_mem _)))
  obtain ⟨m, e, -, -, -, h⟩ := P.basis J Jo
  choose W w1 w2 using fun b => exists_finiteDimensional_commutant_orbit (archimedeanMatrixGroup K n) E (u := adjoint (e b).1 x) (hx.map (π' := ur E)
    (adjoint (e b).1).toLinearMap fun k hk => ⟨_, k1 k hk, (adj_tw _ _ _ ((e b).2.1 k) _).symm⟩)
  refine ⟨⨆ a, ⨆ b, (W b).map (e a).1.toLinearMap, inferInstance, fun c hc => ?_⟩
  rw [← h (c x) fun k hk => by rw [← hc _ (k2 _ (hJ hk).2), (hJ hk).1]]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [← h x fun k hk => (hJ hk).1, map_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
    ⟨_, w2 b (adjoint (e a).1 ∘L c ∘L (e b).1) fun k hk y => ?_, rfl⟩)
  show adjoint (e a).1 (c ((e b).1 _)) = _
  rw [(e b).2.1, hc _ (k1 k hk), adj_tw _ _ _ ((e a).2.1 k)]; rfl
theorem mem_dense {R : Submodule ℂ D.E.E} (hR : Dense (R : Set D.E.E))
    (hc : ∀ (ν : Measure (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)) [IsFiniteMeasure ν] (e : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n → ℂ), Continuous e → ∀ r ∈ R,
      ∫ k, e k • D.E.ρ k r ∂ν ∈ R) {x}
    (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : x ∈ R := by
  obtain ⟨W, fd, h⟩ := adm D hx
  have := isCompact_iff_compactSpace.1 (isCompact_adelicMaximalCompact₄ (K := K) (n := n))
  exact mem_of D.E isCompact_adelicMaximalCompact₄ (normalizedHaar _ univ) hR (hc _) hx h
theorem kf_abs {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : UnitaryContinuousRep H) (j : G →* H) {S : Set H} {C : Set G} (hC : IsCompact C)
    (e : ∀ k ∈ S, ∃ a ∈ S, ∃ b ∈ C, k = a * j b ∧ ∀ c, j c * a = a * j c) {x} (hx : IsKFiniteVector₂ π S x) (sm : x ∈ OpenFixedVectors π j) (h : G) :
    IsKFiniteVector₂ π S (π.ρ (j h) x) := by
  have lc : IsLocallyConstant fun b : G => π.ρ (j (b * h)) x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun b0 =>
      (((show Continuous fun b : G => (b0 * h)⁻¹ * (b * h) by fun_prop).tendsto' b0 1
        (by simp)).eventually sm).mono fun b e => by
        have := congrArg (π.ρ (j (b0 * h))) e
        rwa [← π.mul, ← map_mul, mul_inv_cancel_left] at this
  have := isCompact_iff_compactSpace.1 hC
  have fn := (lc.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite
  set U := Submodule.span ℂ ((fun k => π.ρ k x) '' S)
  have : FiniteDimensional ℂ U := hx
  have := fn.to_subtype
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ z : Set.range ((fun b => π.ρ (j (b * h)) x) ∘
    (Subtype.val : C → _)), U.map (π.L (j (z.2.choose.1 * h))).toLinearMap) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨a, ha, b, hb, rfl, cm⟩ := e k hk
  have m : π.ρ (j (b * h)) x ∈ Set.range ((fun b => π.ρ (j (b * h)) x) ∘ (Subtype.val : C → _)) := ⟨⟨b, hb⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem ⟨_, m⟩ ⟨_, Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
  have e : π.ρ (j (m.choose.1 * h)) x = π.ρ (j (b * h)) x := m.choose_spec
  show π.ρ (j (m.choose.1 * h)) (π.ρ _ x) = π.ρ _ (π.ρ _ x)
  rw [← π.mul, cm, π.mul, e, ← π.mul, ← π.mul, map_mul j, mul_assoc]
theorem kf_fin {x} (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) (h : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (D.E.ρ (1, h) x) :=
  kf_abs (ur D.E) (MonoidHom.inr _ _) (Kf_compact (K := K) (ι := Fin n)) (fun k hk =>
    ⟨(k.1, 1), mem_KA'.2 ⟨(mem_KA'.1 hk).1, one_mem _⟩, k.2, (mem_KA'.1 hk).2, by simp, fun c => by simp⟩) hx
    (D.sm (flI tp) (Kf_open.mem_nhds (one_mem _)) (fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩) hx) h
variable (w : AutomorphicRepresentationsGL.RP K)
def Good (A : URep (GL (Fin n) ℝ)) (ι : A.E →L[ℂ] D.E.E) : Prop :=
  (∀ g y, ι (A.ρ g y) = D.E.ρ (AutomorphicRepresentationsGL.jR w g) (ι y)) ∧ ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (ι v.1)
theorem jR_mem_KA_of_mem_KU {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) : AutomorphicRepresentationsGL.jR w k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := mem_KA'.2 ⟨⟨fun u _ => by
  by_cases e : u = w
  · subst e; simpa [AutomorphicRepresentationsGL.jR] using hk
  · simp [AutomorphicRepresentationsGL.jR, e], one_mem _⟩, one_mem _⟩
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem dec : ∃ A : URep (GL (Fin n) ℝ), ∀ x, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x →
    x ∈ Submodule.span ℂ {y | ∃ ι, Good D w A ι ∧ ∃ v : KFiniteVectorSpace A, y = ι v.1} := by
  have T : Tp K n := tp
  let j0 : GL (Fin n) ℝ →* NumberFieldFlath.ArchimedeanGeneralLinear K n := (MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℝ) w)
  let p : NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) ℝ := (Pi.evalMonoidHom _ w).comp (MonoidHom.fst _ _)
  have cj : Continuous j0 := continuous_fst.comp (continuous_realPlaceEmbedding₂ w)
  have cp : Continuous p := (continuous_apply w).comp continuous_fst
  have pj : ∀ a, p (j0 a) = a := by simp [p, j0]
  have cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a := fun a b h => Prod.ext (funext fun u => by
    by_cases e : u = w
    · subst e; simp [j0, show b.1 u = 1 from h]
    · simp [j0, e]) (by simp [j0])
  have k1 : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n := fun k hk => (mem_KA'.1 (jR_mem_KA_of_mem_KU w hk)).1
  have k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact ℝ (Fin n) := fun k hk => hk.1 w trivial
  have hj : AutomorphicRepresentationsGL.jR w = (MonoidHom.inl _ _).comp j0 := rfl
  clear_value j0 p
  unfold Good
  generalize AutomorphicRepresentationsGL.jR (ι := Fin n) w = j at hj ⊢
  have jK : ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => hj ▸ mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) ℝ), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    subst hj
    obtain ⟨E, ip, hE, P⟩ := D.pk (flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (archimedeanMatrixGroup K n).cpt (adm_of (archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (NumberFieldFlath.ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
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
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (hj ▸ cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨hj ▸ (Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  refine ⟨A, fun x kx => ?_⟩
  set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ U := kx
  let L : U →ₗ[ℂ] (UnitaryMaximalCompact ℝ (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ ℝ n) A (LinearMap.range L)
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
  rw [ex]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  have kc : IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (adjoint (β (u i).1) x) := kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
    fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  generalize adjoint (β (u i).1) x = c at kc
  refine ⟨(Φ c).1, ⟨(Φ c).2, fun v => ?_⟩, ⟨_, WV (u i).2⟩, rfl⟩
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
end KFiniteVectors.HarishChandraIrreducibility
