import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Main
open scoped Topology ENNReal
open MeasureTheory Filter Set
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI G1 Γ1 tG pj res1 Cen Cusp finitePlaceEmbeddingGL)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.CuspidalSpectrum
open LocalHarmonicAnalysis EisensteinContinuation.N
open SymplecticTransfer hiding pj GA G1
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {c : ℝ} (S : Soft K n) (hc : 0 < c)
  [LG (GA K (Fin n))] [Countable (Gam K n c)] {μ : Measure (GA K (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA K (Fin n))}
  (hD : IsFundamentalDomain (Gam K n c) D μ)
include S in
theorem smoother (h : ∀ (a : ArchimedeanGL₄ K n → ℂ) (f : GF K n → ℂ), SmI a → IsLocallyConstantCompactSupport₂ f →
    ∀ φ ∈ C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, ∃ C, ∀ g, ‖∫ x, a x.1 * f x.2 * φ (g * x) ∂μ‖ ≤ C) :
    Smoother (Gam K n c) (AdelicUnipotentRadicals K n) μ D := fun U hU => by
  obtain ⟨V, hV, W, hW, s⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨a, a1, a2, a3, a4⟩ := S.bump V hV
  obtain ⟨J, Jo, Jc, JW⟩ := S.tdF W hW
  have cl : IsClopen (J : Set (GF K n)) := ⟨J.isClosed_of_isOpen Jo, Jo⟩
  let f : GF K n → ℂ := (J : Set (GF K n)).indicator 1
  have fl : IsLocallyConstantCompactSupport₂ f := ⟨(LocallyConstant.charFn ℂ cl).isLocallyConstant,
    HasCompactSupport.intro Jc fun x hx => indicator_of_notMem hx _⟩
  let b : GA K (Fin n) → ℝ := fun x => (a x.1 * f x.2).re
  have b1 : ∀ x, (b x : ℂ) = a x.1 * f x.2 ∧ 0 ≤ b x ∧ (b x ≠ 0 → a x.1 ≠ 0 ∧ x.2 ∈ J) := fun x => by
    by_cases e : x.2 ∈ J
    · simp only [b, f, indicator_of_mem (show x.2 ∈ (J : Set _) from e), Pi.one_apply, mul_one]
      exact ⟨Complex.ext rfl (by simp [(a3 _).2]), (a3 _).1, fun z => ⟨fun y => z (by simp [y]), e⟩⟩
    · simp [b, f, indicator_of_notMem (show x.2 ∉ (J : Set _) from e)]
  have bc : Continuous b := Complex.continuous_re.comp (((S.smoothInverse a a1).1.comp continuous_fst).mul
    (fl.1.continuous.comp continuous_snd))
  have bs : HasCompactSupport b := HasCompactSupport.intro (a1.1.isCompact.prod Jc) fun x hx => by
    by_contra z
    exact hx ⟨subset_tsupport _ ((b1 x).2.2 z).1, ((b1 x).2.2 z).2⟩
  have ip : 0 < ∫ x, b x ∂μ := bc.integral_pos_of_hasCompactSupport_nonneg_nonzero bs (fun x => (b1 x).2.1) (x := 1)
    (by simp [b, f, a4])
  refine ⟨fun x => (∫ x, b x ∂μ)⁻¹ * b x, continuous_const.mul bc, bs.mul_left, fun x hx => ?_,
    fun x => mul_nonneg (inv_nonneg.2 ip.le) (b1 x).2.1, by rw [integral_const_mul, inv_mul_cancel₀ ip.ne'], fun φ p => ?_⟩
  · have := (b1 x).2.2 (right_ne_zero_of_mul hx)
    exact s ⟨a2 this.1, JW this.2⟩
  obtain ⟨C, hC⟩ := h a f a1 fl φ p
  refine ⟨‖(((∫ x, b x ∂μ)⁻¹ : ℝ) : ℂ)‖ * C, fun g => ?_⟩
  simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul, norm_mul]
  simp only [(b1 _).1]
  exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg _)
include S hc in
theorem orth (ca : CompactApproximateIdentity (LC (AdelicUnipotentRadicals K n) hD) μ) {π π' : Cusp K (Fin n)} (h : Triv c π) (h' : Triv c π')
    (no : ¬ fwd (cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD) π.1 ⟂ fwd (cuspidalL2Space_closed_invariant hD) π'.1) : π = π' := by
  have r := of_triv S hc hD h
  have r' := of_triv S hc hD h'
  obtain ⟨U, T, a, b, d, e⟩ := inter hD r r' (S.disc (NeZero.pos n) c hc) ca no
  refine LocalHarmonicAnalysis.multiplicityOne₄ K n π π' ⟨U, T, a, b, d, fun φ p => ⟨(e φ p).1, (e φ p).2.1⟩, fun μ1 D1 _ h1 φ p => ?_⟩
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨s', s1', s2'⟩ := h'
  obtain ⟨k, k0, k1, hk⟩ := nrm' S hc hD h1 s2
  have q := r.1.1 (b p)
  have q' := r'.1.1 (e φ p).1
  have := (e φ p).2.2
  rw [hk s φ s2 (s1 φ (b p)) q.1 q.2.1, hk s' _ s2' (s1' _ (e φ p).1) q'.1 q'.2.1] at this
  exact (ENNReal.mul_right_inj k0 k1).1 this
theorem mem_awayFromFinset_iff_forall {T : Finset (Pl K)} {g : GF K n} : g ∈ FiniteAdelicGLAwayFrom₂ n T ↔ ∀ v ∈ T, cp v g = 1 := by simp [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf]
theorem one_iff {T : Finset (Pl K)} {g : FiniteAdelicGLAwayFrom₂ n T} : one T g = 1 ↔ ∀ w, cp w g.1 ∈ IntegralGLSubgroup w (Fin n) := by simp [one]
theorem localComponent_snd_eq (v : Pl K) (g : GA K (Fin n)) : cp v g.2 = NumberFieldFlath.cA v g := rfl
theorem pk0 {H G1 G2 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2]
    [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} (f : Fl j1 j2) (π : URep H) (μ : Measure H)
    [IsFiniteMeasureOnCompacts μ] (h : CompactApproximateIdentity (ur π) μ) :
    ∃ E ip, JSp E (ur π) j1 j2 ≠ ⊥ ∧ FlathSmoothTensorDecomposition f.toGen2 (ur π) E ip :=
  let ⟨⟨E, a⟩, k⟩ := unitaryFlathProperty_holds _ _ _ _ f π μ h; let ⟨ip, P⟩ := k E (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot a); ⟨E, ip, a, P⟩
theorem pk1 {H G1 G2 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2]
    [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H} (f : Fl j1 j2) (π : URep H) (μ : Measure H)
    [IsFiniteMeasureOnCompacts μ] (h : CompactApproximateIdentity (ur π) μ) (ρ : AutomorphicComparison.Rp G2) (g : ρ.Good) (φ : ρ.Y →ₗ[ℂ] π.E) (a : φ ≠ 0)
    (b : ∀ g y, φ (ρ.π g y) = π.ρ (j2 g) (φ y)) (J : Subgroup G2) (hJ : IsOpen (J : Set G2)) :
    (∀ x ≠ 0, (∀ k ∈ J, π.ρ (j2 k) x = x) → ∃ y ≠ 0, ∀ k ∈ J, ρ.π k y = y) ∧
    ((∃ y ≠ 0, ∀ k ∈ J, ρ.π k y = y) → ∀ X : Submodule ℂ π.E, (∀ h, ∀ x ∈ X, π.ρ (j2 h) x ∈ X) → ∀ x ∈ X,
      (∀ᶠ h in 𝓝 (1 : G2), π.ρ (j2 h) x = x) → x ≠ 0 → ∃ z ∈ X, z ≠ 0 ∧ ∀ k ∈ J, π.ρ (j2 k) z = z) := by
  obtain ⟨E, ip, -, P⟩ := pk0 f π μ h
  obtain ⟨e, he⟩ := P.iso _ _ g.1 g.2 φ a b
  refine ⟨fun x x0 hx => ?_, fun ⟨y, y0, hy⟩ X hX x hx sm x0 => ?_⟩
  · obtain ⟨y, y0, hy⟩ := sph_of P hJ x0 hx
    exact ⟨e.symm y, by simpa using y0, fun k hk => e.injective (by rw [he, e.apply_symm_apply, hy k hk])⟩
  · obtain ⟨z, a, b, d⟩ := of_sph P f.lg X hX hx sm x0 (y := e y) (by simpa using y0)
    exact ⟨z, a, b, fun k hk => d k (by rw [← he, hy k hk])⟩
include S in
theorem sph (E : URep (GA K (Fin n))) (ca : CompactApproximateIdentity (ur E) μ) (ρ : ∀ v : Pl K, AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v))
    (hρ : ∀ v, (ρ v).Good ∧ ∃ φ : (ρ v).Y →ₗ[ℂ] E.E, φ ≠ 0 ∧ ∀ g y, φ ((ρ v).π g y) = E.ρ (finitePlaceEmbeddingGL v g) (φ y))
    (T : Finset (Pl K)) : (∀ v ∉ T, (ρ v).Sph) ↔ ∃ x ≠ 0, ∀ k : FiniteAdelicGLAwayFrom₂ n T, one T k = 1 → E.ρ (1, k.1) x = x := by
  classical
  have pk := fun v => pk1 (NumberFieldFlath.isLocalProductRight_finitePlace v) E μ ca (ρ v) (hρ v).1 _ (hρ v).2.choose_spec.1 (hρ v).2.choose_spec.2
    (IntegralGLSubgroup v (Fin n)) integralGLSubgroup_open
  have jv : ∀ v (g : GL (Fin n) (Fv K v)), finitePlaceEmbeddingGL v g = ((1, (finitePlaceEmbeddingGL v g).2) : GA K (Fin n)) := fun _ _ => rfl
  refine ⟨fun h => ?_, fun ⟨x, x0, hx⟩ v hv => ?_⟩
  swap
  · exact (pk v).1 x x0 fun k hk =>
      hx ⟨(finitePlaceEmbeddingGL v k).2, mem_awayFromFinset_iff_forall.2 fun w hw => NumberFieldFlath.cA_jF_eq_one_of_ne (by rintro rfl; exact hv hw) k⟩
        (one_iff.2 (NumberFieldFlath.mem_adelicCompact_iff_components.1 (NumberFieldFlath.jF_mem_KA_of_integral hk)).2)
  let X : Finset (Pl K) → Submodule ℂ E.E := fun R => OpenFixedVectors (ur E) (MonoidHom.inr (ArchimedeanGL₄ K n) (GF K n)) ⊓
    ⨅ k : FiniteAdelicGLAwayFrom₂ n R, ⨅ _ : one R k = 1, LinearMap.eqLocus (E.ρ (1, k.1)).toLinearEquiv.toLinearMap LinearMap.id
  have mX : ∀ R x, x ∈ X R ↔ x ∈ OpenFixedVectors (ur E) (MonoidHom.inr (ArchimedeanGL₄ K n) (GF K n)) ∧
      ∀ k : FiniteAdelicGLAwayFrom₂ n R, one R k = 1 → E.ρ (1, k.1) x = x := fun R x => by
    simp only [X, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  have ind : ∀ R : Finset (Pl K), (∃ x ∈ X (T ∪ R), x ≠ 0) → ∃ x ∈ X T, x ≠ 0 := fun R => by
    induction R using Finset.induction_on with
    | empty => simp
    | insert v R hv ih =>
      by_cases hT : v ∈ T
      · rwa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hT)]
      rintro ⟨x, hx, x0⟩
      have vm : v ∈ T ∪ insert v R := by simp
      obtain ⟨z, z1, z0, z2⟩ := (pk v).2 (h v hT) (X (T ∪ insert v R)) (fun g x hx => (mX _ _).2
        ⟨(SmoothVectorRep (ur E) _ (finitePlaceEmbeddingGL v g).2 ⟨x, ((mX _ _).1 hx).1⟩).2, fun k hk => by
          rw [← (ur E).mul, show ((1, k.1) : GA K (Fin n)) * finitePlaceEmbeddingGL v g = finitePlaceEmbeddingGL v g * (1, k.1) from
            (NumberFieldFlath.isLocalProductRight_finitePlace v).comm ⟨(1, k.1), mem_awayFromFinset_iff_forall.1 k.2 v vm⟩ g, (ur E).mul, ((mX _ _).1 hx).2 k hk]⟩) x hx
        (((continuous_snd.comp (NumberFieldFlath.isLocalProductRight_finitePlace v).c2).tendsto' 1 1 (by simp)).eventually ((mX _ _).1 hx).1) x0
      refine ih ⟨z, (mX _ _).2 ⟨((mX _ _).1 z1).1, fun k hk => ?_⟩, z0⟩
      have kv := one_iff.1 hk v
      let k' : GA K (Fin n) := (finitePlaceEmbeddingGL v (cp v k.1))⁻¹ * (1, k.1)
      have a : ∀ w, cp w k'.2 = if w = v then 1 else cp w k.1 := fun w => by
        rw [localComponent_snd_eq, map_mul, map_inv]
        split_ifs with e
        · subst e; rw [NumberFieldFlath.cA_jF_eq_self]; exact inv_mul_cancel _
        · rw [NumberFieldFlath.cA_jF_eq_one_of_ne e, inv_one, one_mul]; rfl
      have := ((mX _ _).1 z1).2 ⟨k'.2, mem_awayFromFinset_iff_forall.2 fun w hw => by
        rw [a]; split_ifs with e
        · rfl
        · exact mem_awayFromFinset_iff_forall.1 k.2 w (by simpa [e] using hw)⟩ (one_iff.2 fun w => by
        rw [a]; split_ifs
        · exact one_mem _
        · exact one_iff.1 hk w)
      rw [show ((1, k.1) : GA K (Fin n)) = finitePlaceEmbeddingGL v (cp v k.1) * (1, k'.2) from Prod.ext (mul_one _).symm
        (mul_inv_cancel_left _ _).symm, (ur E).mul, this]
      exact z2 _ kv
  obtain ⟨E1, -, hE, -⟩ := pk0 (NumberFieldFlath.flI NumberFieldFlath.tp) E μ ca
  obtain ⟨j, hj, j0⟩ := (Submodule.ne_bot_iff _).1 hE
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 j0
  obtain ⟨R, V, hV, hR⟩ := S.nhd _ hj.2
  obtain ⟨x, hx, x0⟩ := ind R ⟨j u, (mX _ _).2 ⟨hj.2.mono fun _ e => e u, fun k hk => hR k.1
    (fun v hv => mem_awayFromFinset_iff_forall.1 k.2 v (Finset.mem_union_right _ hv) ▸ mem_of_mem_nhds (hV v)) (fun v _ => one_iff.1 hk v) u⟩, u0⟩
  exact ⟨x, x0, ((mX _ _).1 hx).2⟩
end SimpleTraceFormula.CuspidalSpectrum
namespace SimpleTraceFormula
open CuspidalSpectrum LocalHarmonicAnalysis EisensteinContinuation.N
theorem cuspidalSpectrumComparison_of_adelicGroupProperties (hS : AdelicGroupProperties) (hM : SmoothedCuspFormsBounded₂) : CuspidalModelComparison := fun K _ _ n c _ _ μ _ D hD hn hc => by
  have : NeZero n := ⟨hn.ne'⟩
  have S := hS K n
  have hΓ := S.disc hn c hc
  have hf := (S.fd hn c hc μ inferInstance).2 D hD
  have sm := smoother S (hM K n c μ D hD hn hc)
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := AdelicUnipotentRadicals K n) hD
  have ca := compactApproximateIdentity_of_smoother hσ hD hΓ hf sm
  have r := fun π : Cusp K (Fin n) => of_triv (π := π) S hc hD
  have ir : ∀ Z, (LC (AdelicUnipotentRadicals K n) hD).IrrSub Z ↔ ∃ π : Cusp K (Fin n), Triv c π ∧ Z = fwd hσ π.1 := fun Z =>
    ⟨fun h => let ⟨π, a, b⟩ := to_triv S hc hD (back_cusp hσ hD hΓ h); ⟨π, b, by rw [a, fwd_back hσ hD hΓ h.1]⟩,
      fun ⟨π, a, b⟩ => b ▸ fwd_irr hD (r π a) hΓ⟩
  have lc : ∀ π : Cusp K (Fin n), Triv c π → ∀ v, π.IsLoc v (π.loc v) ∧ ∃ φ : (π.loc v).Y →ₗ[ℂ] (LC (AdelicUnipotentRadicals K n) hD).E,
      φ ≠ 0 ∧ (∀ y, φ y ∈ fwd hσ π.1) ∧ ∀ g y, φ ((π.loc v).π g y) = (LC (AdelicUnipotentRadicals K n) hD).ρ (finitePlaceEmbeddingGL v g) (φ y) := fun π h v => by
    obtain ⟨a, j, j0, j1, j2⟩ := UnitaryConverseTheorem.Spec.isLoc π v
    refine ⟨⟨a, j, j0, j1, j2⟩, jH hσ ∘ₗ j.codRestrict _ fun y => (r π h).1.1 (j1 y), fun e => j0 (LinearMap.ext fun y =>
      congrArg Subtype.val (hilbertEmbedding_injective hσ hD ((DFunLike.congr_fun e y).trans (map_zero _).symm))),
      fun y => (mem_fwd hD (r π h).1 _).2 (j1 y), fun g y => ?_⟩
    exact (congrArg (jH hσ) (Subtype.ext (j2 g y))).trans (π0_j hσ hD _ _).symm
  refine ⟨fun V => ⟨to_triv S hc hD, fun ⟨π, a, b⟩ => a ▸ r π b⟩, fun π ⟨s, a, b⟩ => ⟨s, re0 hc b, a⟩, ir,
    fun π π' h h' e => Subtype.ext ?_, fun Z a b => (exists_cusp hσ hD hΓ hf sm a b).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun Z Z' a b ne => ?_, lc, fun π h T => ?_, fun π σ I h i => ?_⟩
  · rw [← back_fwd hσ (fun _ a => (r π h).1.1 a) (r π h).1, e, back_fwd hσ (fun _ a => (r π' h').1.1 a) (r π' h').1]
  · obtain ⟨π, h, rfl⟩ := (ir _).1 a
    obtain ⟨π', h', rfl⟩ := (ir _).1 b
    by_contra no
    exact ne (by rw [orth S hc hD ca h h' no])
  · have i := fwd_irr hD (r π h) hΓ
    refine (sph S i.irreducibleSubrep (compactApproximateIdentity_sub ca i.1) π.loc (fun v => ?_) T).trans
      ⟨fun ⟨x, a, b⟩ => ⟨x.1, x.2, fun e => a (Subtype.ext e), fun k hk => congrArg Subtype.val (b k hk)⟩,
        fun ⟨x, a, b, d⟩ => ⟨⟨x, a⟩, fun e => b (congrArg Subtype.val e), fun k hk => Subtype.ext (d k hk)⟩⟩
    obtain ⟨a, φ, b, d, e⟩ := lc π h v
    exact ⟨a.1, φ.codRestrict _ d, fun z => b (LinearMap.ext fun y => congrArg Subtype.val (DFunLike.congr_fun z y)),
      fun g y => Subtype.ext (e g y)⟩
  have e := (AutomorphicRepresentationsGL.isConj_iff σ).1 (π.isConj_cusp_conj σ)
  have t : Triv c (π.cj σ) := h.imp fun s a => ⟨by
    rw [e]; rintro _ ⟨φ, b, rfl⟩ t g
    show φ (AutomorphicRepresentationsGL.cjG σ _) = _ * φ (AutomorphicRepresentationsGL.cjG σ g)
    rw [AutomorphicRepresentationsGL.adelicTransport_mul, AutomorphicRepresentationsGL.adelicTransport_adelicScalar, AutomorphicRepresentationsGL.ideleTransport_archIdele, a.1 φ b], a.2⟩
  refine ⟨t, ?_⟩
  have m : ∀ φ ∈ π.1, φ ∘ AutomorphicRepresentationsGL.cjE σ ∈ (π.cj σ).1 := fun φ a => e ▸ ⟨φ, a, rfl⟩
  have k : ((π.cj σ).1.comap (C2S _ μ D _).subtype).map (jH hσ) =
      ((π.1.comap (C2S _ μ D _).subtype).map (jH hσ)).map I.toLinearEquiv.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨ψ, a, rfl⟩
      obtain ⟨φ, b, d⟩ := e.le a
      exact ⟨_, ⟨⟨φ, (r π h).1.1 b⟩, b, rfl⟩, i.fn _ _ d.symm⟩
    · rintro _ ⟨_, ⟨φ, a, rfl⟩, rfl⟩
      exact ⟨⟨_, (r _ t).1.1 (m _ a)⟩, m _ a, (i.fn _ _ rfl).symm⟩
  refine SetLike.coe_injective ?_
  rw [fwd, fwd, k]
  exact (I.toHomeomorph.image_closure (SetLike.coe ((π.1.comap (C2S _ μ D _).subtype).map (jH hσ)))).symm
end SimpleTraceFormula
