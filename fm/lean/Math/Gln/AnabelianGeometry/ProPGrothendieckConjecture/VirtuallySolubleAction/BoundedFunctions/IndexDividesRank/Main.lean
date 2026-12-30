import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.IndexDividesRank.Induction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Module Submodule
open scoped MvPowerSeries.WithPiTopology Classical
theorem finrank_quotient_span_singleton_of_fibre {R C J : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field C] (e : R →+* C) (h : ∀ d, e d = 0 → d = 0) (W : Submodule R (J → R)) [Module.Finite R W] (β : W) (n : β ≠ 0) {r : ℕ}
    (k : finrank C (vs e W) = r + 1) : finrank R (W ⧸ span R {β}) = r := by
  obtain ⟨d, d0, l⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) (f := 0) (by simpa using Ideal.isPrime_bot) W (.inl rfl)
  have q := finrank_quotient_add_finrank (span R {β})
  rwa [← l e fun o => d0 (by rw [h d o]), k, ← (LinearEquiv.toSpanNonzeroSingleton _ _ β n).finrank_eq, finrank_self, add_left_inj] at q
section
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V]
theorem exists_finite_subalgebra_scaled_mem [Fintype I] (φ : I → Pt p V → ℂ_[p]) (h : ∀ j, φ j ∈ BoundedCharacterFunctions p V) : ∃ A : Subalgebra ℤ_[p] (PadicAlgCl p), Module.Finite ℤ_[p] A ∧ ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ j, (fun Ψ : ContinuousCharacterPoint p V => z * φ j Ψ.1) ∈ closedFunctionRing A V := by
  choose c c1 c2 using fun j => mem_span_set.1 (h j)
  have : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[p])).2 inferInstance
  let T := Finset.univ.biUnion fun j => (c j).frange
  obtain ⟨y, y0, k⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ_[p] T
  let A := Algebra.adjoin ℤ_[p] ((y • ·) '' (T : Set (PadicAlgCl p)))
  refine ⟨A, Module.Finite.iff_fg.2 (fg_adjoin_of_finite (T.finite_toSet.image _) (Set.forall_mem_image.2 k)), algebraMap (PadicAlgCl p) _ (algebraMap _ _ y), by simpa using y0, fun j => ?_⟩
  convert sum_mem (S := closedFunctionRing A V) (t := (c j).support) (f := fun f (Ψ : ContinuousCharacterPoint p V) => algebraMap _ _ (y • c j f) * Ψ.1 1 * f Ψ.1) fun f m => ?_ using 1
  · ext Ψ
    simp [← c2, Finsupp.sum, Algebra.smul_def, Finset.mul_sum, mul_assoc]
  obtain ⟨a, t⟩ := c1 j m
  refine mul_mem (scaledEvaluationHom_mem_closedFunctionRing A (⟨_, Algebra.subset_adjoin ⟨_, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_frange.2 ⟨Finsupp.mem_support_iff.1 m, f, rfl⟩⟩, rfl⟩⟩, 1))
    ((isClosed_closedFunctionRing A V).mem_of_tendsto (tendsto_pi_nhds.2 fun Ψ => t Ψ.1 Ψ.2) (.of_forall fun n => SetLike.mem_coe.2 ?_))
  convert sum_mem (S := closedFunctionRing A V) (t := (a n).support) fun v _ => mul_mem (intCast_mem _ (a n v)) (evaluationInFunctionRing A v).2 using 1
  ext Ψ
  simp [Finsupp.sum, evaluationInFunctionRing]
theorem forall_mem_of_isClosed_of_generators_mem [IsTopologicalGroup V] {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ) (s : V → ContinuousCharacterPoint p V → ℂ_[p]) (h : ∀ Ψ, (s · Ψ) ∈ ContinuousTwistedCocycles Ψ.1) (D : AddSubgroup (ContinuousCharacterPoint p V → ℂ_[p]))
    (c : IsClosed (D : Set (ContinuousCharacterPoint p V → ℂ_[p]))) (m : ∀ y, ∀ f ∈ D, (fun Ψ => Ψ.1 y) * f ∈ D) (k : ∀ i, s (x i) ∈ D) : ∀ y, s y ∈ D := by
  have e : ∀ a b, s (a * b) = s a + (fun Ψ => Ψ.1 a) * s b := fun a b => funext fun Ψ => (mem_continuousTwistedCocycles_iff₂.1 (h Ψ)).2 a b
  have o : s 1 = 0 := funext fun Ψ => by simpa using congrFun (e 1 1) Ψ
  exact mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨{y | s y ∈ D}, fun a b => show s _ ∈ D from e _ _ ▸ add_mem a (m _ _ b)⟩, show s _ ∈ D from o ▸ zero_mem _⟩, fun {y} a => show s _ ∈ D by
    have := e y⁻¹ y
    rw [inv_mul_cancel, o, eq_comm, add_eq_zero_iff_eq_neg] at this
    exact this ▸ neg_mem (m _ _ a)⟩ (c.preimage (continuous_pi fun Ψ => (mem_continuousTwistedCocycles_iff₂.1 (h Ψ)).1)) k
theorem dvd_finrank_quotient_span_evaluation_sub_one {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O U : Subgroup Q} [O.Normal] {le : O ≤ U} {A : Subalgebra ℤ_[p] (PadicAlgCl p)} {d : ℕ}
    (H : dvdSemilinearRank (Subgroup.inclusion le) (fun u => functionRingConj A O u) (fun o => evaluationInFunctionRing A o⁻¹) d) {M : Fa p O} (mz : ∀ Ψ : ContinuousCharacterPoint p O, M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1)
    (st : ∀ k : O →* O, ⇑k ∈ rs (U.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ M ψ, c ∘ k ∈ M (ψ.comp k)) (W : Submodule (closedFunctionRing A O) (O → closedFunctionRing A O)) [Module.Finite (closedFunctionRing A O) W]
    (hW : ∀ w, w ∈ W ↔ ∀ Ψ : ContinuousCharacterPoint p O, (fun y => (w y).1 Ψ) ∈ M Ψ.1) (β : W) (hβ : ∀ y, β.1 y = evaluationInFunctionRing A y - 1) : d ∣ finrank (closedFunctionRing A O) (W ⧸ span (closedFunctionRing A O) {β}) := by
  let t : ∀ u : U, (O → closedFunctionRing A O) →ₛₗ[functionRingConj A O u] O → closedFunctionRing A O := fun u => ⟨⟨fun w y => functionRingConj A O u (w (MulAut.conjNormal u.1⁻¹ y)), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_mul ..⟩
  have tw : ∀ u, ∀ w ∈ W, t u w ∈ W := fun u w m => (hW _).2 fun Ψ => by
    have := st (MulAut.conjNormal u.1⁻¹ : MulAut O).toMonoidHom ⟨_, ⟨_, inv_mem u.2, rfl⟩, fun _ => rfl⟩ _ (pointComap _ (continuous_conjNormal₇ O u) Ψ).2 _ ((hW _).1 m _)
    rwa [show (pointComap _ (continuous_conjNormal₇ O u) Ψ).1.comp (MulAut.conjNormal u.1⁻¹ : MulAut O).toMonoidHom = Ψ.1 from MonoidHom.ext fun y => congrArg Ψ.1 (Subtype.ext (by simp [mul_assoc]))] at this
  obtain ⟨T', a, b⟩ := exists_semilinear_action_on_subquotient t (fun u v w => funext fun y => Subtype.ext (funext fun Ψ => congrArg₂ (fun y Ψ => (w y).1 Ψ) (Subtype.ext (by simp [mul_assoc]))
    (Subtype.ext (MonoidHom.ext fun y => congrArg Ψ.1 (Subtype.ext (by simp [mul_assoc])))))) W (span _ {β}) tw fun u w m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
      rw [map_smulₛₗ]
      exact smul_mem _ _ (subset_span (Subtype.ext (funext fun y => by rw [hβ]; exact (congrArg (functionRingConj A O u) (hβ _)).trans ( Subtype.ext (funext fun Ψ => congrArg (Ψ.1 · - 1) (Subtype.ext (by simp)))))))
  refine H _ T' a fun o => b _ _ fun w => mem_span_singleton.2 ⟨-w.1 o⁻¹, Subtype.ext (funext fun y => eq_sub_of_add_eq' (.trans ?_ (functionRingConj_apply_of_mem A O o _).symm))⟩
  show _ + _ * β.1 y = _
  rw [hβ]
  exact Subtype.ext (funext fun Ψ => (twistedCocycle_conj₂ (mz Ψ ((hW _).1 w.2 Ψ)) o⁻¹ y).symm)
end
theorem ranksWithAlgebraicConstants_of_hilbertFunction (bf : BoundedFunctionRingProperties) (hf : RankEqHilbertFunctionDifference) : RanksWithAlgebraicConstants := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U h8 h9 O le op M r cr sa st th
  have cc : ∀ q : Q, Continuous (MulAut.conj q) := fun q => show Continuous fun u => q * u * q⁻¹ by fun_prop
  have : O.Normal := ⟨fun y m q => cr.2 _ (cc q) y m⟩
  have : U.Normal := ⟨fun y m q => h9.2 _ (cc q) y m⟩
  have fv := fun V o => (kf_holds p Q g a b G₀ h1 h2 h3 h4 h5 V V o o).1
  obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 O op
  have u := ub_of_uv h2 uv
  have := u.1
  obtain ⟨-, -, ⟨ψ, gp⟩, -⟩ := bf p O _ x χ u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
  have rk := gp.2.2 _ th
  have := Module.finite_of_finrank_eq_succ rk
  have s0 := congrFun sa ψ
  obtain ⟨T, t1, t2⟩ := (fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 (finiteDimensional_of_le (le_sup_right.trans s0.le)))
  choose s s1 s2 s3 s4 using fun t : T => t1 t.2
  obtain ⟨A, _, z, z0, hz⟩ := exists_finite_subalgebra_scaled_mem (fun j : T × _ => (s j.1 · (x j.2))) fun _ => s1 _ _
  obtain ⟨-, _, _, br⟩ := closedFunctionRing_compact_domain_noetherian A (fv O op)
  let W : Submodule (closedFunctionRing A O) (O → closedFunctionRing A O) := ⟨⟨⟨{w | ∀ Ψ : ContinuousCharacterPoint p O, (fun y => (w y).1 Ψ) ∈ M Ψ.1}, fun a b Ψ => add_mem (a Ψ) (b Ψ)⟩, fun Ψ => zero_mem _⟩, fun t _ a Ψ => (M Ψ.1).smul_mem (t.1 Ψ) (a Ψ)⟩
  have mz : ∀ Ψ : ContinuousCharacterPoint p O, M Ψ.1 ≤ ContinuousTwistedCocycles Ψ.1 := fun Ψ => sa ▸ sup_le (span_mono (by rintro _ rfl; exact ⟨Ψ.2.sub continuous_const, fun a b => by simp only [map_mul]; ring⟩)) (span_le.2 (by rintro _ ⟨_, -, a, -, rfl⟩; exact a _ Ψ.2))
  let β : W := ⟨fun y => evaluationInFunctionRing A y - 1, fun Ψ => (congrFun sa Ψ.1).le (mem_sup_left (subset_span rfl))⟩
  have : Module.Finite _ W := .of_injective (LinearMap.funLeft _ _ x ∘ₗ W.subtype) ((injective_iff_map_eq_zero _).2 fun w o => Subtype.ext (funext fun y => Subtype.ext
    (forall_mem_of_isClosed_of_generators_mem u (fun y => (w.1 y).1) (fun Ψ => mz Ψ (w.2 Ψ)) ⊥ isClosed_singleton (by simp) (fun i => congrArg Subtype.val (congrFun o i)) y)))
  let e : closedFunctionRing A O →+* ℂ_[p] := (Pi.evalRingHom (fun _ => ℂ_[p]) (⟨ψ, gp.2.1⟩ : ContinuousCharacterPoint p O)).comp (Subring.subtype _)
  have ev : vs e W = M ψ := le_antisymm (span_le.2 (by rintro _ ⟨w, m, rfl⟩; exact m ⟨ψ, gp.2.1⟩)) (s0.ge.trans (sup_le (span_le.2 (by rintro _ rfl; exact comp_mem_valueSpan e β.2)) (t2.le.trans (span_le.2 fun t m => by
    have k : ∀ Ψ : ContinuousCharacterPoint p O, z • s ⟨t, m⟩ Ψ.1 ∈ M Ψ.1 := fun Ψ => smul_mem _ _ ((congrFun sa Ψ.1).le (mem_sup_right (subset_span ⟨_, s1 _, s2 _, s3 _, rfl⟩)))
    have := comp_mem_valueSpan e (W := W) (s := fun y => ⟨_, forall_mem_of_isClosed_of_generators_mem u (fun y Ψ => z * s ⟨t, m⟩ Ψ.1 y) (fun Ψ => mz Ψ (k Ψ)) (closedFunctionRing A O).toAddSubgroup (isClosed_closedFunctionRing A O) (fun y _ => (closedFunctionRing A O).mul_mem (evaluationInFunctionRing A y).2) (fun i => hz (_, i)) y⟩) k
    exact (show t = _ from s4 ⟨t, m⟩) ▸ (smul_mem_iff _ z0).1 this))))
  obtain ⟨v, c, f, -⟩ := exists_continuous_eval_hasSum (p := p) (I := Fin h ⊕ Fin h) (fun _ => zC p p) fun _ => by rw [SenTheoryCharts.norm_zC₂]; exact PadicInt.mem_nonunits.1 PadicInt.p_nonunit
  have q := finrank_quotient_span_singleton_of_fibre e (fun d o => by
    have := congrArg Subtype.val ((injective_iff_map_eq_zero _).1 ((Gp_univ_iff_value_injective (Ψ := ⟨ψ, gp.2.1⟩)).1 gp) ⟨_, br _ d.2⟩ o)
    exact Subtype.ext this) W β (fun o => by
    have : (β.1 (x (.inl ⟨0, two_pos.trans_le uv.2.1.1⟩))).1 ⟨v.toMonoidHom.comp χ, c.comp uv.2.2.1⟩ = 0 := by rw [o]; rfl
    replace this : v (χ _) - 1 = 0 := this
    simp [uv.2.2.2, f, (Fact.out : p.Prime).ne_zero] at this) (ev ▸ rk)
  exact q ▸ dvd_finrank_quotient_span_evaluation_sub_one (dvdSemilinearRank_functionRingConj_relIndex A hf h2 fv U _ O le op rfl) mz st W (fun _ => .rfl) β fun _ => rfl
end ProPGrothendieck.VirtuallySolubleAction
