import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.EdgeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem exists_constant_family (F : Type) [Field F] [Algebra F X.Ω] [IsGalois F X.Ω] (hk : Z.pr.ker = Z.j.range) (hs : ∀ s : X.Ω ≃ₐ[F] X.Ω, ∃ e, ∀ a, X.c (Z.pr e a) = s (X.c a)) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (j : Y.Q →* E) (π : E →* (X.Ω ≃ₐ[F] X.Ω)) (f : E →* Z.E),
      Continuous j ∧ Function.Injective j ∧ Continuous π ∧ Function.Surjective π ∧ π.ker = j.range ∧ Continuous f ∧ (∀ e, (∀ a, X.c (Z.pr (f e) a) = π e (X.c a)) ∧
        ∀ q, j (Z.κ (f e) q) = e * j q * e⁻¹) ∧ ∀ s, (∀ a, s (X.c a) = X.c a) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e := by
  have : T2Space (X.Ω ≃ₐ[F] X.Ω) := krullTopology_t2
  let E : Subgroup (Z.E × (X.Ω ≃ₐ[F] X.Ω)) :=
    { carrier := {x | ∀ a, X.c (Z.pr x.1 a) = x.2 (X.c a)}
      one_mem' := fun a => by simp
      mul_mem' := fun {x y} hx hy a => by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx, hy]
      inv_mem' := fun {x} hx a => x.2.injective (by
        rw [← hx, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, Prod.fst_inv, Prod.snd_inv, mul_inv_cancel, mul_inv_cancel, map_one]; rfl) }
  have mE : ∀ x, x ∈ E ↔ ∀ a, X.c (Z.pr x.1 a) = x.2 (X.c a) := fun _ => Iff.rfl
  have cl : IsClosed (E : Set (Z.E × (X.Ω ≃ₐ[F] X.Ω))) := by
    have : (E : Set (Z.E × (X.Ω ≃ₐ[F] X.Ω))) = ⋂ a, (fun x => (Z.pr x.1 a, x.2 (X.c a))) ⁻¹' {y | X.c y.1 = y.2} := by
      ext x; simp [mE]
    rw [this]
    refine isClosed_iInter fun a => ⟨?_⟩
    exact (((isLocallyConstant_algEquiv_apply a).comp_continuous (Z.con.2.2.comp continuous_fst)).prodMk ((isLocallyConstant_algEquiv_apply (X.c a)).comp_continuous continuous_snd)) _ᶜ
  have hj : ∀ q, Z.j.prod 1 q ∈ E := fun q a => by simp [(Z.inn 1 q).2]
  refine ⟨E, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 cl.isCompact, inferInstance, (Z.j.prod 1).codRestrict E hj, (MonoidHom.snd _ _).comp E.subtype,
    (MonoidHom.fst _ _).comp E.subtype, (Z.con.1.prodMk continuous_const).subtype_mk _, fun a b h => Z.con.2.1 (congrArg (·.1.1) h), continuous_snd.comp continuous_subtype_val,
    fun s => ?_, ?_, continuous_fst.comp continuous_subtype_val, fun e => ⟨e.2, fun q => ?_⟩, fun s h => ⟨⟨(1, s), fun a => by simp [h]⟩, rfl, fun q => ?_⟩⟩
  · obtain ⟨e, he⟩ := hs s
    exact ⟨⟨(e, s), he⟩, rfl⟩
  · ext ⟨⟨e, s⟩, h⟩
    refine ⟨fun h1 => ?_, fun ⟨q, hq⟩ => hq ▸ rfl⟩
    obtain rfl : s = 1 := h1
    have : e ∈ Z.pr.ker := AlgEquiv.ext fun a => X.c.injective (h a)
    obtain ⟨q, rfl⟩ := hk ▸ this
    exact ⟨q, rfl⟩
  · exact Subtype.ext (Prod.ext (Z.inn _ _).1 (by simp))
  · exact Subtype.ext (Prod.ext (by simp) (by simp))
variable (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K X.Ω] [IsScalarTower ℚ_[p] K X.Ω]
theorem weight_of_constant_family {F : IntermediateField K X.Ω} {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {π : E →* (X.Ω ≃ₐ[F] X.Ω)} {f : E →* Z.E} (j2 : Function.Injective j) (fc : Continuous f)
    (hf : ∀ e, (∀ a, X.c (Z.pr (f e) a) = π e (X.c a)) ∧ ∀ q, j (Z.κ (f e) q) = e * j q * e⁻¹) (H : Z.HasWeightsZeroOne₂ ⊤) (V) : SurfaceActionLimitTower.IsHodgeTateWeightsZeroOne p j π V := by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  refine ⟨(algebraMap (Qb p) ℂ_[p]).comp (constantsRingEquiv X K).symm.toRingHom, fun c => (PadicComplex.norm_extends _ _).trans (spectralNorm_eq_norm_const X K c _ (constantsRingEquiv_symm X K c).symm).symm, fun O φ c => ?_⟩
  obtain ⟨l, hl, e⟩ := exists_zc_one_extend O (fun u => (φ u).toAdd) (continuous_toAdd.comp c) fun u v => by simp
  rw [← funext e]
  refine (Submodule.mem_comap (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → Y.Q)) (x := l)).1 ?_
  refine SetLike.le_def.1 ?_ (H O l hl)
  suffices h : ∀ w ≤ 1, Z.WeightHomSpan₂ ⊤ O w ≤ _ from sup_le (h 0 zero_le_one) (h 1 le_rfl)
  refine fun w hw => Submodule.span_le.2 fun m ⟨hm, U, hU⟩ => Submodule.subset_span ⟨continuousOn_iff_continuous_domRestrict.1 hm.2.1,
    fun u v => by simpa using (hm.2.2.2 u u.2 v v.2).2, w, U.comap f fc, hw, fun x hx _ σ hσ hh u v huv => ?_⟩
  have : ⇑σ = (Z.pr (f x) • ·) := UniformSpace.Completion.ext hσ.continuous (galoisExtendCompletion_continuous _) fun a => by
    have := hh (constantsRingEquiv X K a) (constantsRingEquiv X K (Z.pr (f x) a)) ((hf x).1 a)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] at this
    exact this.symm.trans (padicAbsGalois_smul_coe _ a).symm
  have e : v = Z.κ (f x) u := j2 (huv.trans ((hf x).2 u).symm)
  rw [this, CurvesBelowTowersStatements.chi_eq p X.c (Z.pr (f x)).toRingEquiv (π x).toRingEquiv (hf x).1]
  exact (congrArg m e).trans (hU (f x) trivial hx u u.2).2
theorem constantFamily_core {t : X.Ω} (ht : Transcendental (Qb p) t) (hk : Z.pr.ker = Z.j.range) (hs : ∀ s : X.Ω ≃ₐ[K] X.Ω, ∃ e, ∀ a, X.c (Z.pr e a) = s (X.c a))
    (we : Z.HasWeightsZeroOne₂ ⊤) (h2 : ∀ e, Z.H2 e) (H : SurfaceActionLimitTower.ForAllWeightCriterionSettings fun p' g w n _ _ => p' = p → g = Y.g → w → n) : Z.HasNoStableCyclicClass ⊤ := by
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have ht' : Transcendental K t := fun h => ht (isAlgebraic_Qb_iff_mem_Cs.2 ((isAlgebraic_iff_mem_constants X K).1 h))
  have h0 : Algebra.trdeg ℚ_[p] X.Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := X.Ω), trdeg_eq_zero, zero_add, X.dim]
  have h1 : Algebra.trdeg K X.Ω = 1 := by rwa [← trdeg_add_eq ℚ_[p] K (A := X.Ω), trdeg_eq_zero, zero_add] at h0
  obtain ⟨a1, a2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h1 _ (mem_adjoin_simple_self K t) ht'
  have := isGalois_of_isAlgClosed_of_charZero K⟮t⟯
  obtain ⟨E, _, _, _, _, _, j, π, f, j1, j2, p1, p2, p3, fc, hf, hi⟩ := exists_constant_family X Z K⟮t⟯ hk fun s => hs (s.restrictScalars K)
  obtain ⟨V, hV⟩ := PP_singleton_nonempty ht 0
  have n := H p K X.Ω Y.Q E K⟮t⟯ ∅ Y.g Y.a Y.b j π Y.odd ⟨fg_adjoin_of_finite (by simp), a1, algebraicClosure_adjoin_transcendental_eq_bot ht', a2, Set.finite_empty⟩ Y.sf Y.pro j1 j2 p1 p2 p3
    (fun U hU s h => hi s fun a => by
      obtain ⟨e, rfl⟩ := p2 s
      have u := (pl_iff_pl_padic X K U).1 hU.1
      have := h _ (c_mem_valuationSubring u a)
      rwa [← (hf e).1, ← map_sub, valuation_c_lt_one_iff u, sub_eq_zero, ← X.c.injective.eq_iff, (hf e).1] at this) rfl rfl
    ⟨fun e k hk l m hl hm => by
      rw [show k = Z.κ (f e) from funext fun q => j2 (by rw [hk, (hf e).2]), CurvesBelowTowersStatements.chi_eq p X.c (Z.pr (f e)).toRingEquiv (π e).toRingEquiv (hf e).1]
      exact (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 (f e)) l m hl hm, V, ⟨(pl_iff_pl_padic X K V).2 hV.1, id⟩, weight_of_constant_family X Z K j2 fc hf we V⟩
  rintro x hx ⟨U, hU⟩
  obtain ⟨e, he, h⟩ := n x hx (U.comap f fc)
  obtain ⟨q, hq⟩ := hU (f e) trivial he
  exact h q ⟨_, hq, (hf e).2 x⟩
theorem nodalFibres_mn_holds : SurfaceActionLimitTower.MarkedGraphExamples := by
  intro p r hp h2 hr H
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨Y, Z, rfl, ex, we, hh, ns⟩ := (weightCriterion_me_holds p r h2 hr).2
  obtain ⟨K, _, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (ex.2.mem_nhds (one_mem _))
  refine ns (constantFamily_core X Z K c.tr ex.1 (fun s => ?_) we hh H)
  obtain ⟨e, he⟩ := hK (a := X.res (s.restrictScalars ℚ_[p])) ((mem_fixingSubgroup_iff _ _).2 fun a ha => X.c.injective ((c_res_eq_apply_c _ a).trans (s.commutes ⟨a, ha⟩)))
  exact ⟨e, fun a => he ▸ c_res_eq_apply_c _ a⟩
end ProPGrothendieck.NodalFibres
