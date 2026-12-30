import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FiniteMapPoints

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] (A : Subalgebra ℤ_[p] (PadicAlgCl p)) (V : Type) [Group V] [TopologicalSpace V] {W I : Type} [Group W] [TopologicalSpace W]
def constantsEmbedding₃ : A →+* ℂ_[p] := (algebraMap _ _).comp A.val.toRingHom
def scaledEvaluationHom : A × V →* ContinuousCharacterPoint p V → ℂ_[p] := ⟨⟨fun z Ψ => constantsEmbedding₃ A z.1 * Ψ.1 z.2, by ext; simp⟩, fun _ _ => by ext; simp [mul_mul_mul_comm]⟩
def closedFunctionRing : Subring (ContinuousCharacterPoint p V → ℂ_[p]) := (Subring.closure (Set.range (scaledEvaluationHom A V))).topologicalClosure
theorem isClosed_closedFunctionRing : IsClosed (closedFunctionRing A V : Set (ContinuousCharacterPoint p V → ℂ_[p])) := Subring.isClosed_topologicalClosure _
variable {V}
theorem scaledEvaluationHom_mem_closedFunctionRing (z) : scaledEvaluationHom A V z ∈ closedFunctionRing A V := Subring.le_topologicalClosure _ (Subring.subset_closure ⟨z, rfl⟩)
theorem closedFunctionRing_induction (D : AddSubgroup (ContinuousCharacterPoint p V → ℂ_[p])) (c : IsClosed (D : Set (ContinuousCharacterPoint p V → ℂ_[p]))) (h : ∀ z, scaledEvaluationHom A V z ∈ D) : ∀ f ∈ closedFunctionRing A V, f ∈ D := fun _ m => closure_minimal (fun f m => by
  rw [SetLike.mem_coe, Subring.mem_closure_iff, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at m
  exact (AddSubgroup.closure_le D).2 (Set.range_subset_iff.2 h) m) c m
def evaluationInFunctionRing : V →* closedFunctionRing A V := ⟨⟨fun y => ⟨fun Ψ => Ψ.1 y, by convert scaledEvaluationHom_mem_closedFunctionRing A (1, y) using 1; ext; simp [scaledEvaluationHom]⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩
def pointComap (k : V →* W) (c : Continuous k) (Ψ : ContinuousCharacterPoint p W) : ContinuousCharacterPoint p V := ⟨Ψ.1.comp k, Ψ.2.comp c⟩
theorem continuous_precomp_pointComap (k : V →* W) (c : Continuous k) : Continuous fun (f : ContinuousCharacterPoint p V → ℂ_[p]) (Ψ : ContinuousCharacterPoint p W) => f (pointComap k c Ψ) := continuous_pi fun _ => continuous_apply _
def functionRingMap (k : V →* W) (c : Continuous k) : closedFunctionRing A V →+* closedFunctionRing A W := (RingHom.pi fun Ψ : ContinuousCharacterPoint p W => Pi.evalRingHom (fun _ : ContinuousCharacterPoint p V => ℂ_[p]) (pointComap k c Ψ)).restrict _ _
  (closedFunctionRing_induction A ((closedFunctionRing A W).comap _).toAddSubgroup ((isClosed_closedFunctionRing A W).preimage (continuous_precomp_pointComap k c)) fun z => scaledEvaluationHom_mem_closedFunctionRing A (z.1, k z.2))
theorem continuous_functionRingMap (k : V →* W) (c : Continuous k) : Continuous (functionRingMap A k c) := continuous_induced_rng.2 ((continuous_precomp_pointComap k c).comp continuous_subtype_val)
def isContinuousEvalOverConstants (e : MvPowerSeries I A →+* ℂ_[p]) : Prop := Continuous e ∧ ∀ a, e (C a) = constantsEmbedding₃ A a
abbrev seriesCoeffExtension : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I A := map (algebraMap _ _)
theorem continuous_algebraMap_constants : Continuous (algebraMap ℤ_[p] A) := continuous_induced_rng.2 ((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val)
theorem continuous_seriesCoeffExtension : Continuous (seriesCoeffExtension (I := I) A) := continuous_pi fun d => (continuous_algebraMap_constants A).comp (continuous_apply d)
theorem continuous_constantsEmbedding : Continuous (constantsEmbedding₃ A) := (continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp continuous_subtype_val
theorem constantsEmbedding_algebraMap₂ (z) : constantsEmbedding₃ A (algebraMap _ _ z) = zC p z := (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] z.1).symm
theorem mvPowerSeries_closed_induction {P : MvPowerSeries I A → Prop} (c : IsClosed {f | P f}) (h0 : ∀ a, P (C a)) (h1 : ∀ f g, P f → P g → P (f + g)) (h2 : ∀ f i, P f → P (f * X i)) (f) : P f :=
  WithPiTopology.denseRange_toMvPowerSeries.induction_on f c fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simpa using h0 a
    | add a b s t => simpa using h1 _ _ s t
    | mul_X a i s => simpa using h2 _ i s
variable {A}
theorem continuousEval_ext_X {e e' : MvPowerSeries I A →+* ℂ_[p]} (h : isContinuousEvalOverConstants A e) (h' : isContinuousEvalOverConstants A e') (k : ∀ i, e (X i) = e' (X i)) : e = e' :=
  RingHom.ext (mvPowerSeries_closed_induction A (isClosed_eq h.1 h'.1) (fun a => (h.2 a).trans (h'.2 a).symm) (fun _ _ a b => by simp [a, b]) fun _ _ a => by simp [a, k])
variable (A) [Module.Finite ℤ_[p] A]
theorem exists_finite_spanning_family_constants : ∃ (k : ℕ) (a : Fin k → A), ∀ t, ∃ c : Fin k → ℤ_[p], ∑ i, a i * algebraMap _ _ (c i) = t := by
  obtain ⟨k, a, h⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := A)
  exact ⟨k, a, fun t => ((Submodule.mem_span_range_iff_exists_fun _).1 (h.ge (Submodule.mem_top (x := t)))).imp fun c e => by simpa [Algebra.smul_def, mul_comm] using e⟩
instance ieC : CompactSpace A := by
  obtain ⟨k, a, h⟩ := exists_finite_spanning_family_constants A
  exact Function.Surjective.compactSpace (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_algebraMap_constants A).comp (continuous_apply i))) h
instance ieC' : CompactSpace (MvPowerSeries I A) := Pi.compactSpace
instance ieN : IsNoetherianRing A := isNoetherian_of_tower ℤ_[p] inferInstance
theorem norm_constantsEmbedding_le_one (a : A) : ‖constantsEmbedding₃ A a‖ ≤ 1 := by
  obtain ⟨m, -, b⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_constantsEmbedding A).norm.continuousOn
  by_contra! o
  have : ‖constantsEmbedding₃ A (a * m)‖ ≤ ‖constantsEmbedding₃ A m‖ := b trivial
  rw [map_mul, norm_mul] at this
  exact this.not_gt (lt_mul_of_one_lt_left ((one_pos.trans o).trans_le (b trivial)) o)
theorem exists_series_decomposition_constants : ∃ (k : ℕ) (a : Fin k → A), ∀ F : MvPowerSeries I A, ∃ g : Fin k → _, ∑ i, C (a i) * seriesCoeffExtension A (g i) = F := by
  obtain ⟨k, a, h⟩ := exists_finite_spanning_family_constants A
  refine ⟨k, a, fun F => ?_⟩
  choose c e using fun d => h (coeff d F)
  exact ⟨fun i d => c d i, MvPowerSeries.ext fun d => by simp only [map_sum, coeff_C_mul]; exact e d⟩
variable [Fintype I]
theorem exists_isContinuousEvalOverConstants_extending {v : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous v) : ∃ e, isContinuousEvalOverConstants A e ∧ ∀ g, e (seriesCoeffExtension A g) = v g := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  have cφ : Continuous ((constantsEmbedding₃ A).codRestrict S fun z => mem_closedBall_zero_iff.2 (norm_constantsEmbedding_le_one A z)) := (continuous_constantsEmbedding A).subtype_mk _
  have he : HasEval fun i => (⟨v (X i), mem_closedBall_zero_iff.2 (norm_map_X_lt_one c i).le⟩ : S) := ⟨fun i => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_map_X_lt_one c i), by simp [cofinite_eq_bot]⟩
  have k : Continuous (S.subtype.comp (eval₂Hom cφ he)) := continuous_subtype_val.comp (coe_eval₂Hom cφ he ▸ continuous_eval₂ cφ he)
  refine ⟨_, ⟨k, fun a => ?_⟩, DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := (S.subtype.comp (eval₂Hom cφ he)).comp (seriesCoeffExtension A)) (k.comp (continuous_seriesCoeffExtension A)) c fun i => ?_)⟩
  · rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, coe_eval₂Hom, map_X, eval₂_X]
    rfl
theorem eq_zero_of_forall_continuousEval_eq_zero {F : MvPowerSeries I A} (h : ∀ e, isContinuousEvalOverConstants A e → e F = 0) : F = 0 := by
  obtain ⟨k, a, H⟩ := exists_series_decomposition_constants (I := I) A
  obtain ⟨g, rfl⟩ := H F
  refine MvPowerSeries.ext fun d => (show Function.Injective (constantsEmbedding₃ A) from (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective) ?_
  simpa only [map_sum, coeff_C_mul, map_mul, coeff_map, constantsEmbedding_algebraMap₂, map_zero] using seriesVanishingAtTorsionPoints_holds p I _ g (fun i => constantsEmbedding₃ A (a i)) (fun v c _ => by
    obtain ⟨e, a, b⟩ := exists_isContinuousEvalOverConstants_extending A c
    simpa only [map_sum, map_mul, a.2, b] using h e a) d
def isUniversalCharacter (x : I → V) (χ : V →* MvPowerSeries I ℤ_[p]) : Prop := Continuous χ ∧ (∀ i, χ (x i) = 1 + X i) ∧ ∀ Ψ : ContinuousCharacterPoint p V, ∃ v : _ →+* ℂ_[p], Continuous v ∧ ∀ y, v (χ y) = Ψ.1 y
variable {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]}
theorem exists_mvPowerSeries_equiv_closedFunctionRing (w : isUniversalCharacter x χ) : CompactSpace (closedFunctionRing A V) ∧ ∃ Θ : MvPowerSeries I A ≃+* closedFunctionRing A V, ∀ (Ψ : ContinuousCharacterPoint p V) e, isContinuousEvalOverConstants A e → (∀ i, 1 + e (X i) = Ψ.1 (x i)) → ∀ F, (Θ F).1 Ψ = e F := by
  choose v c h using w.2.2
  choose E a b using fun Ψ => exists_isContinuousEvalOverConstants_extending A (c Ψ)
  have ex : ∀ Ψ i, 1 + E Ψ (X i) = Ψ.1 (x i) := fun Ψ i => by simpa [w.2.1] using (b Ψ _).trans (h Ψ (x i))
  have uq : ∀ (Ψ : ContinuousCharacterPoint p V) e, isContinuousEvalOverConstants A e → (∀ i, 1 + e (X i) = Ψ.1 (x i)) → E Ψ = e := fun Ψ e k l => continuousEval_ext_X (a Ψ) k fun i => add_left_cancel ((ex Ψ i).trans (l i).symm)
  have cE : Continuous (RingHom.pi E) := continuous_pi fun Ψ => (a Ψ).1
  have m : ∀ F, RingHom.pi E F ∈ closedFunctionRing A V := mvPowerSeries_closed_induction A ((isClosed_closedFunctionRing A V).preimage cE) (fun t => by convert scaledEvaluationHom_mem_closedFunctionRing A (t, (1 : V)) using 1; ext Ψ; simp [scaledEvaluationHom, (a Ψ).2]) (fun _ _ s t => by simpa using add_mem s t) fun _ i s => by
    rw [map_mul]
    convert mul_mem s (sub_mem (evaluationInFunctionRing A (x i)).2 (one_mem _)) using 2
    ext Ψ
    exact eq_sub_of_add_eq' (ex Ψ i)
  have s : Function.Surjective ((RingHom.pi E).codRestrict _ m) := fun f => (closedFunctionRing_induction A (RingHom.pi E).range.toAddSubgroup (isCompact_range cE).isClosed
    (fun z => ⟨C z.1 * seriesCoeffExtension A (χ z.2), funext fun Ψ => show E Ψ _ = _ * _ by rw [map_mul, (a Ψ).2, b, h]⟩) f.1 f.2).imp fun _ => Subtype.ext
  refine ⟨s.compactSpace (cE.subtype_mk _), .ofBijective _ ⟨(injective_iff_map_eq_zero _).2 fun F o => eq_zero_of_forall_continuousEval_eq_zero A fun e k => ?_, s⟩, fun Ψ e k l F => DFunLike.congr_fun (uq Ψ e k l) F⟩
  rw [← uq ⟨(e.comp (seriesCoeffExtension A)).toMonoidHom.comp χ, (k.1.comp (continuous_seriesCoeffExtension A)).comp w.1⟩ e k fun i => by simp [w.2.1]]
  exact congrFun (congrArg Subtype.val o) _
variable [IsTopologicalGroup V]
theorem isUniversalCharacter_of_ub (u : IsUniversalCharacterBasis x χ) : isUniversalCharacter x χ := let ⟨E, h⟩ := exists_evaluation_universalCharacter u; ⟨u.2.2.2.1, u.2.2.2.2.1, fun Ψ => ⟨E Ψ.1, h _ Ψ.2⟩⟩
theorem closedFunctionRing_compact_domain_noetherian (h : HasFreeFiniteRankHomology p V) : CompactSpace (closedFunctionRing A V) ∧ IsDomain (closedFunctionRing A V) ∧ IsNoetherianRing (closedFunctionRing A V) ∧ ∀ f ∈ closedFunctionRing A V, f ∈ Br p V := by
  obtain ⟨a1, a2, a3, n, x, χ, a4⟩ := h
  have u : IsUniversalCharacterBasis x χ := ⟨a1, a2, a3, a4⟩
  obtain ⟨c, Θ, h⟩ := exists_mvPowerSeries_equiv_closedFunctionRing A (isUniversalCharacter_of_ub u)
  have : IsDomain (MvPowerSeries (Fin n) A) := NoZeroDivisors.to_isDomain _
  refine ⟨c, Θ.symm.toMulEquiv.isDomain _, isNoetherianRing_of_ringEquiv _ Θ, fun f m => ?_⟩
  obtain ⟨k, a, H⟩ := exists_series_decomposition_constants (I := Fin n) A
  obtain ⟨g, e⟩ := H (Θ.symm ⟨f, m⟩)
  refine Algebra.subset_adjoin ⟨fun ψ => if c : Continuous ψ then f ⟨ψ, c⟩ else 0, (mem_bf_iff_exists_finsupp u _).2 ⟨∑ i, .single (g i) (a i).1, fun v c => ?_⟩, funext fun Ψ => by simp [Ψ.2]⟩
  obtain ⟨E, b, d⟩ := exists_isContinuousEvalOverConstants_extending A c
  have := h ⟨v.toMonoidHom.comp χ, c.comp a4.1⟩ E b (fun i => by simpa [a4.2.1] using d (X i)) (Θ.symm ⟨f, m⟩)
  rw [Θ.apply_symm_apply, ← e] at this
  rw [dif_pos (show Continuous (v.toMonoidHom.comp χ) from c.comp a4.1), ← Finsupp.sum_finsetSum_index (by simp) (by simp [add_smul])]
  simpa [b.2, d, constantsEmbedding₃, Algebra.smul_def] using this
omit [IsTopologicalGroup V] in
theorem ker_functionRingMap_eq_span_X {J : Type} [Fintype J] {x : I ⊕ J → V} {χ : V →* MvPowerSeries (I ⊕ J) ℤ_[p]} (w : isUniversalCharacter x χ) (k : V →* W) (c : Continuous k) (h : ∀ (Ψ : ContinuousCharacterPoint p W) i, Ψ.1 (k (x (.inl i))) = 1)
    (h' : ∀ t : J → ℂ_[p], (∀ j, ‖t j‖ < 1) → ∃ Ψ : ContinuousCharacterPoint p W, ∀ j, 1 + t j = Ψ.1 (k (x (.inr j)))) :
    ∃ Θ : MvPowerSeries (I ⊕ J) A ≃+* closedFunctionRing A V, RingHom.ker (functionRingMap A k c) = Ideal.span (Set.range fun i => Θ (X (.inl i))) := by
  obtain ⟨-, Θ, H⟩ := exists_mvPowerSeries_equiv_closedFunctionRing A w
  refine ⟨Θ, le_antisymm (Θ.surjective.forall.2 fun F m => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Subtype.ext (funext fun Ψ => ?_)))⟩
  · let κ := rescale (Sum.elim 0 1 : I ⊕ J → A)
    have cκ : Continuous κ := continuous_pi fun d => (continuous_const.mul (continuous_apply d)).congr fun f => (coeff_rescale f _ d).symm
    have k0 : ∀ a, κ (C a) = C a := fun a => MvPowerSeries.ext fun d => by rw [coeff_rescale, coeff_C]; split_ifs with o <;> simp [o]
    have k1 : ∀ i, κ (X i) = C (Sum.elim 0 1 i) * X i := fun i => MvPowerSeries.ext fun d => by rw [coeff_rescale, coeff_C_mul, coeff_X]; split_ifs with o <;> simp [o]
    have z : κ F = 0 := eq_zero_of_forall_continuousEval_eq_zero A fun e a => by
      obtain ⟨Ψ, b⟩ := h' (fun j => e (X (.inr j))) fun j => by simpa using norm_map_X_lt_one (e := e.comp (seriesCoeffExtension A)) (a.1.comp (continuous_seriesCoeffExtension A)) (.inr j)
      exact (H ⟨Ψ.1.comp k, Ψ.2.comp c⟩ (e.comp κ) ⟨a.1.comp cκ, fun t => by rw [RingHom.comp_apply, k0, a.2]⟩ (by rintro (i | i) <;> simp [k1, h, b]) F).symm.trans (congrFun (congrArg Subtype.val m) Ψ)
    let P := Ideal.span (Set.range fun i => (X (.inl i) : MvPowerSeries (I ⊕ J) A))
    have cl : IsClosed (P : Set (MvPowerSeries (I ⊕ J) A)) := by
      convert (isCompact_range (f := fun c : I → MvPowerSeries (I ⊕ J) A => ∑ i, c i * X (.inl i)) (by fun_prop)).isClosed using 1
      exact Set.ext fun _ => Ideal.mem_span_range_iff_exists_fun
    have : F - κ F ∈ P := mvPowerSeries_closed_induction A (P := fun F => F - κ F ∈ P) (cl.preimage (continuous_id.sub cκ)) (by simp [k0]) (fun _ _ a b => by convert add_mem a b using 1; rw [map_add]; ring) (by
      rintro f (i | i) a
      · simpa [k1] using P.mul_mem_left f (Ideal.subset_span ⟨i, rfl⟩)
      · simpa [k1, sub_mul] using P.mul_mem_right (X (.inr i)) a) F
    have := Ideal.mem_map_of_mem Θ this
    rwa [z, sub_zero, Ideal.map_span, ← Set.range_comp] at this
  · obtain ⟨v, a, b⟩ := w.2.2 ⟨Ψ.1.comp k, Ψ.2.comp c⟩
    obtain ⟨e, d, f⟩ := exists_isContinuousEvalOverConstants_extending A a
    have : ∀ i, 1 + e (X i) = Ψ.1 (k (x i)) := fun i => by simpa [w.2.1] using (f _).trans (b (x i))
    exact (H (pointComap k c Ψ) e d this _).trans (by simpa [h] using this (.inl i))
end ProPGrothendieck.VirtuallySolubleAction
