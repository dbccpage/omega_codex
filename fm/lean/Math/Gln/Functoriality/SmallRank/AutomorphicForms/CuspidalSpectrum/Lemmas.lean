import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.AbstractFlath
open scoped Topology InnerProductSpace ENNReal
open MeasureTheory Filter ContinuousLinearMap
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CuspidalSpectrum
open LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ σ' : Submodule ℂ (H → ℂ)} (hD : IsFundamentalDomain Γ D μ)
theorem mem_fwd (h : ClosedInv Γ 𝒩 μ D σ) (φ : C2S Γ μ D 𝒩) :
    jH (cuspidalL2Space_closed_invariant hD) φ ∈ fwd (cuspidalL2Space_closed_invariant hD) σ ↔ φ.1 ∈ σ := by
  rw [← mem_back, back_fwd _ (fun _ a => h.1 a) h]
theorem fwd_irr (h : CuspRep Γ 𝒩 μ D σ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) :
    (LC 𝒩 hD).IrrSub (fwd (cuspidalL2Space_closed_invariant hD) σ) := by
  have bf := back_fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) (fun _ a => h.1.1 a) h.1
  refine ⟨fwd_ci _ hD h.1.2.1, fun e => h.2.1 (eq_bot_iff.2 fun φ hφ => ?_), fun W le ci => ?_⟩
  · have := (mem_fwd hD h.1 ⟨φ, h.1.1 hφ⟩).2 hφ
    rw [e] at this
    exact congrArg Subtype.val (hilbertEmbedding_injective _ hD (this.trans (map_zero _).symm))
  rcases h.2.2 (back _ W) (bf ▸ Submodule.map_mono (Submodule.comap_mono le)) (back_closed _ hD ci) with e | e
  · refine .inl ?_
    rw [← fwd_back _ hD hΓ ci, e]
    refine eq_bot_iff.2 (Submodule.topologicalClosure_minimal _ ?_ (by simp))
    rintro _ ⟨φ, hφ, rfl⟩
    rw [show φ = 0 from Subtype.ext hφ, map_zero]; exact zero_mem _
  · exact .inr (by rw [← e, fwd_back _ hD hΓ ci])
include hD in
theorem schur (h : CuspRep Γ 𝒩 μ D σ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {z : H}
    (hz : ∀ g, z * g = g * z) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ φ ∈ σ, rt z φ = c • φ := by
  obtain ⟨c, hc⟩ := WhittakerFunctionals.schur_op (hsURep h hD hΓ) ((lTwoClosureRep h.1 hD).L z) fun g x => by
    show (lTwoClosureRep h.1 hD).ρ z ((lTwoClosureRep h.1 hD).ρ g x) = (lTwoClosureRep h.1 hD).ρ g ((lTwoClosureRep h.1 hD).ρ z x)
    rw [← UnitaryContinuousRep.mul, ← UnitaryContinuousRep.mul, hz]
  refine ⟨c, ?_, fun φ hφ => congrArg Subtype.val (hilbertEmbedding_injective h.1 hD (a₁ := rtL h.1 z ⟨φ, hφ⟩) (a₂ := c • (⟨φ, hφ⟩ : σ)) ?_)⟩
  · have := (hsURep h hD hΓ).nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : (hsURep h hD hΓ).E)
    have e := ((lTwoClosureRep h.1 hD).ρ z).norm_map x
    rw [show (lTwoClosureRep h.1 hD).ρ z x = _ from hc x, norm_smul] at e
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hx) (e.trans (one_mul _).symm)
  · rw [← π0_j h.1 hD, map_smul]; exact hc _
include hD in
theorem eig_closed {z : H} (hz : ∀ g, z * g = g * z) {c : ℂ} {φ} (hφ : φ ∈ C2 Γ 𝒩 μ D)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ' ∈ C2 Γ 𝒩 μ D, rt z φ' = c • φ' ∧ eLpNorm (φ - φ') 2 (μ.restrict D) < ε) :
    rt z φ = c • φ := by
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  let W : Submodule ℂ (LC 𝒩 hD).E := LinearMap.ker ((LC 𝒩 hD).L z - c • (1 : _ →L[ℂ] _) :).toLinearMap
  have m : ∀ x, x ∈ W ↔ (LC 𝒩 hD).ρ z x = c • x := fun x => sub_eq_zero
  have ci : (LC 𝒩 hD).IsClosedInvariant W := ⟨ContinuousLinearMap.isClosed_ker _, fun g x hx => (m _).2 (by
    rw [← UnitaryContinuousRep.mul, hz, UnitaryContinuousRep.mul, (m x).1 hx, map_smul])⟩
  have k : ∀ ψ : C2S Γ μ D 𝒩, ψ.1 ∈ back hσ W ↔ rt z ψ.1 = c • ψ.1 := fun ψ => by
    rw [mem_back, m, show (LC 𝒩 hD).ρ z (jH hσ ψ) = _ from π0_j hσ hD z ψ, ← map_smul, (hilbertEmbedding_injective hσ hD).eq_iff,
      Subtype.ext_iff]; rfl
  exact (k ⟨φ, hφ⟩).1 ((back_closed hσ hD ci).2.2 φ hφ fun ε e => let ⟨a, b, d, f⟩ := h ε e; ⟨a, (k ⟨a, b⟩).2 d, f⟩)
theorem ex_iso {π : UnitaryContinuousRep H} {Z Z'} (h : π.IrrSub Z) (h' : π.IrrSub Z') (no : ¬ Z ⟂ Z') :
    ∃ T : π.E →L[ℂ] π.E, (∀ g x, T (π.ρ g x) = π.ρ g (T x)) ∧ (∀ x, T x ∈ Z') ∧ ∀ x ∈ Z, ‖T x‖ = ‖x‖ := by
  have := h'.1.hop
  have m : Z'.starProjection ∘L Z.subtypeL ∈ BoundedIntertwiners h.irreducibleSubrep π (MonoidHom.id _) := fun g u => h'.1.proj g u.1
  obtain ⟨c, -, hc⟩ := hom_inner m m
  have e : ∀ x ∈ Z, ‖Z'.starProjection x‖ ^ 2 = ‖c‖ * ‖x‖ ^ 2 := fun x hx => by
    simpa [inner_self_eq_norm_sq_to_K] using congrArg norm (hc ⟨x, hx⟩ ⟨x, hx⟩)
  have c0 : 0 < ‖c‖ := norm_pos_iff.2 fun z => no fun x hx => by
    have := e x hx
    rw [z, norm_zero, zero_mul, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this
    rwa [← Submodule.ker_starProjection]
  refine ⟨((√‖c‖ : ℝ) : ℂ)⁻¹ • Z'.starProjection, fun g x => by simp [h'.1.proj g x],
    fun x => Z'.smul_mem _ (Z'.starProjection_apply_mem x), fun x hx => ?_⟩
  have : ‖Z'.starProjection x‖ = √‖c‖ * ‖x‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, e x hx, mul_pow, Real.sq_sqrt c0.le]
  have s := Real.sqrt_pos.2 c0
  rw [smul_apply, norm_smul, this, norm_inv, Complex.norm_real, Real.norm_of_nonneg s.le,
    inv_mul_cancel_left₀ s.ne']
theorem inter (h : CuspRep Γ 𝒩 μ D σ) (h' : CuspRep Γ 𝒩 μ D σ') (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
    (ca : CompactApproximateIdentity (LC 𝒩 hD) μ) (no : ¬ fwd (cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD) σ ⟂ fwd (cuspidalL2Space_closed_invariant hD) σ') :
    ∃ (U : Submodule ℂ (H → ℂ)) (T : (H → ℂ) →ₗ[ℂ] (H → ℂ)), U ≠ ⊥ ∧ U ≤ σ ∧ IsRightInvariantSpace U ∧
      ∀ φ ∈ U, T φ ∈ σ' ∧ (∀ g, T (rt g φ) = rt g (T φ)) ∧
        eLpNorm (T φ) 2 (μ.restrict D) = eLpNorm φ 2 (μ.restrict D) := by
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have i := fwd_irr hD h hΓ
  obtain ⟨T, t1, t2, t3⟩ := ex_iso i (fwd_irr hD h' hΓ) no
  obtain ⟨L, hL⟩ := (jH hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hilbertEmbedding_injective hσ hD))
  obtain ⟨j, hj⟩ := (jH hσ).exists_extend
  replace hL : ∀ x, L (jH hσ x) = x := DFunLike.congr_fun hL
  replace hj : ∀ x : C2S Γ μ D 𝒩, j x.1 = jH hσ x := DFunLike.congr_fun hj
  let W := fwd hσ σ ⊓ (LinearMap.range (jH hσ)).comap T.toLinearMap
  refine ⟨back hσ W, Submodule.subtype _ ∘ₗ L ∘ₗ T.toLinearMap ∘ₗ j, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 i.2.1
    have wp := half_pos (norm_pos_iff.2 w0)
    obtain ⟨α, ac, as, aU, a0, a1, -⟩ := ca _ (π0_near hσ hD w _ wp)
    have ac' : Continuous fun x => (α x : ℂ) := Complex.continuous_ofReal.comp ac
    have as' : HasCompactSupport fun x => (α x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
    obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac' as' w
    obtain ⟨m', e'⟩ := ev_mem hσ hD hΓ ac' as' (T w)
    have it := integrable_smul_rep_apply hσ hD μ continuous_id ac' as' w
    have := i.1.hop
    have mZ : IntegratedRepresentationOperator hσ hD μ continuous_id ac' as' w ∈ fwd hσ σ := by
      rw [← (fwd hσ σ).orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro u hu
      refine (integral_inner it u).symm.trans ?_
      have : ∀ x, ⟪u, π0 hσ (id x) w⟫_ℂ = 0 := fun x => (Submodule.mem_orthogonal' _ _).1 hu _ (i.1.2 x w hw)
      simp only [inner_smul_right, this, mul_zero, integral_zero]
    refine (Submodule.ne_bot_iff _).2 ⟨_, (mem_back hσ ⟨_, m⟩).2 ⟨e ▸ mZ, _, e'.trans ?_⟩, fun z => ?_⟩
    · rw [e]
      refine .trans ?_ (T.integral_comp_comm it)
      exact integral_congr_ae (.of_forall fun x => (congrArg _ (t1 x w).symm).trans (map_smul T _ _).symm)
    · have nr := near (ac.integrable_of_hasCompactSupport as) a0 a1 it fun x hx => aU hx
      rw [show (∫ x, (α x : ℂ) • π0 hσ (id x) w ∂μ) = 0 from
        e.symm.trans ((congrArg _ (Subtype.ext z)).trans (map_zero _)), zero_sub, norm_neg] at nr
      linarith
  · rintro _ ⟨φ, a, rfl⟩; exact (mem_fwd hD h.1 φ).1 a.1
  · rintro g _ ⟨φ, ⟨a, ψ, b⟩, rfl⟩
    refine ⟨rtL hσ g φ, ⟨?_, rtL hσ g ψ, ?_⟩, rfl⟩
    · exact π0_j hσ hD g φ ▸ i.1.2 g _ a
    · rw [← π0_j hσ hD, ← π0_j hσ hD, b]; exact (t1 g _).symm
  · rintro _ ⟨φ, ⟨a, ψ, b⟩, rfl⟩
    replace b : jH hσ ψ = T (jH hσ φ) := b
    have e : (Submodule.subtype _ ∘ₗ L ∘ₗ T.toLinearMap ∘ₗ j) ((C2S Γ μ D 𝒩).subtype φ) = ψ.1 := by
      show (L (T (j φ.1))).1 = _; rw [hj, ← b, hL]
    rw [e]
    refine ⟨(mem_fwd hD h'.1 ψ).1 (b ▸ t2 _), fun g => ?_, ?_⟩
    · show (L (T (j (rtL hσ g φ).1))).1 = (rtL hσ g ψ).1
      rw [hj, ← π0_j hσ hD, show T (π0 hσ g _) = π0 hσ g _ from t1 g _, ← b, π0_j hσ hD, hL]
    · have := t3 _ a
      rw [← b, norm_hilbertEmbedding, norm_hilbertEmbedding] at this
      exact (ENNReal.toReal_eq_toReal_iff' ψ.2.2.2.1.eLpNorm_ne_top φ.2.2.2.1.eLpNorm_ne_top).1 this
theorem compactApproximateIdentity_sub {π : UnitaryContinuousRep H} (h : CompactApproximateIdentity π μ) {W} (hW : π.IsClosedInvariant W) : CompactApproximateIdentity (π.sub hW) μ := fun U hU => by
  obtain ⟨α, ac, as, aU, a0, a1, cp⟩ := h U hU
  refine ⟨α, ac, as, aU, a0, a1, ?_⟩
  have := hW.1.completeSpace_coe
  have ai : Integrable (fun x => (α x : ℂ)) μ := (ac.integrable_of_hasCompactSupport as).ofReal
  have e : ∀ v : W, (∫ x, (α x : ℂ) • (π.sub hW).ρ x v ∂μ : W).1 = ∫ x, (α x : ℂ) • π.ρ x v.1 ∂μ := fun v =>
    (W.subtypeL.integral_comp_comm ((π.sub hW).op_int ai v)).symm
  obtain ⟨Q, hQ, n⟩ := cp
  exact ⟨Subtype.val ⁻¹' Q, hW.1.isClosedEmbedding_subtypeVal.isCompact_preimage hQ,
    mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds n) fun v hv => show _ ∈ Q from e v ▸ hv⟩
end hs
section fl
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} {f : Gen2 j1 j2} {π : UnitaryContinuousRep H} {E : URep G1}
  {ip} (P : FlathSmoothTensorDecomposition f π E ip)
include P
theorem sph_of {J : Subgroup G2} (hJ : IsOpen (J : Set G2)) {x} (x0 : x ≠ 0) (hx : ∀ k ∈ J, π.ρ (j2 k) x = x) :
    ∃ y ≠ 0, ∀ k ∈ J, UnitaryMultiplicityRepresentation f E π k y = y := by
  obtain ⟨m, e, -, a, -, b⟩ := P.basis J hJ
  by_contra! c
  refine x0 ((b x hx).symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  have : e i = 0 := by
    by_contra z
    obtain ⟨k, hk, n⟩ := c _ z
    exact n (a i k hk)
  rw [this]; rfl
theorem of_sph (lg : HasCompactOpenSubgroupBasis G2) (X : Submodule ℂ π.E) (hX : ∀ h, ∀ x ∈ X, π.ρ (j2 h) x ∈ X) {x} (hx : x ∈ X)
    (sm : x ∈ OpenFixedVectors π j2) (x0 : x ≠ 0) {y : JSp E π j1 j2} (y0 : y ≠ 0) :
    ∃ z ∈ X, z ≠ 0 ∧ ∀ k, UnitaryMultiplicityRepresentation f E π k y = y → π.ρ (j2 k) z = z := by
  obtain ⟨m, e, -, a, b⟩ := GlobalFlathSymplectic.good lg P X hX hx sm
  obtain ⟨i, hi⟩ : ∃ i, adjoint (e i).1 x ≠ 0 := by
    by_contra! c
    exact x0 (a.symm.trans (Finset.sum_eq_zero fun i _ => by rw [c, map_zero]))
  refine ⟨_, b i y, fun z => ?_, fun k hk => DFunLike.congr_fun (congrArg Subtype.val hk) _⟩
  have := P.inner_eq y y (adjoint (e i).1 x) (adjoint (e i).1 x)
  rw [z, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
  simpa [this.resolve_right hi] using P.pd.1 y y0
end fl
end SimpleTraceFormula.CuspidalSpectrum
