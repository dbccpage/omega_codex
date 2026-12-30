import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {w : AbsoluteValue X.Ω ℝ} (na : IsNonarchimedean w)
include na
theorem on_lt {a b : X.Ω} (h : w a < 1) (k : w b < 1) : w (a + b) < 1 := (na a b).trans_lt (max_lt h k)
theorem on_le {a b : X.Ω} (h : w a ≤ 1) (k : w b ≤ 1) : w (a + b) ≤ 1 := (na a b).trans (max_le h k)
theorem on_rat (hc : ∀ a, w (X.c a) = ‖a‖) {u : X.Ω} (hu : ∀ a, w (u + X.c a) = max 1 ‖a‖) {s : X.Au} (su : s u = u) (h : ∀ c : Qb p, ‖c‖ ≤ 1 → ‖X.res s c - c‖ < 1) :
    ∀ x ∈ (Qb p)⟮u⟯, w x ≤ 1 → w (s x - x) < 1 := by
  have k : ∀ a b, w a ≤ 1 → w (s b) ≤ 1 → w (s a - a) < 1 → w (s b - b) < 1 → w (s (a * b) - a * b) < 1 := fun a b o q r v => by
    rw [show s (a * b) - a * b = (s a - a) * s b + a * (s b - b) by rw [map_mul]; ring]
    exact on_lt na (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (w.nonneg _) r q) (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right o (w.nonneg _) v)
  let S : Submonoid X.Ω :=
    { carrier := {x | ∃ c y, (w y = 1 ∧ w (s y) = 1 ∧ w (s y - y) < 1) ∧ x = X.c c * y}
      mul_mem' := by
        rintro _ _ ⟨c, y, o, rfl⟩ ⟨d, z, q, rfl⟩
        exact ⟨c * d, y * z, ⟨by simp [o.1, q.1], by simp [o.2.1, q.2.1], k y z o.1.le q.2.1.le o.2.2 q.2.2⟩, by rw [map_mul]; ring⟩
      one_mem' := ⟨1, 1, by simp⟩ }
  have inv : ∀ x ∈ S, x⁻¹ ∈ S := by
    rintro _ ⟨c, y, o, rfl⟩
    refine ⟨c⁻¹, y⁻¹, ⟨by simp [o.1], by simp [o.2.1], ?_⟩, by rw [mul_inv, map_inv₀]⟩
    rw [map_inv₀, inv_sub_inv (w.pos_iff.1 (by simp [o.2.1])) (w.pos_iff.1 (by simp [o.1])), map_div₀, map_mul, o.1, o.2.1, w.map_sub]
    simpa using o.2.2
  have u1 : w u = 1 := by simpa using hu 0
  have pol : ∀ q : (Qb p)[X], aeval u q ∈ S := fun q => (Submonoid.closure_le (S := S.comap (aeval u : (Qb p)[X] →ₐ[Qb p] X.Ω))).2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨a, 1, by simp, by simp [c_eq_algebraMap₂]⟩
    have n := norm_padicAbsGaloisGroup_apply (X.res s) a
    rcases le_or_gt ‖a‖ 1 with l | l
    · refine ⟨1, u + X.c a, ?_, by simp [c_eq_algebraMap₂]⟩
      rw [map_add s, su, ← c_res_eq_apply_c, hu, hu, n, add_sub_add_left_eq_sub, ← map_sub, hc]
      exact ⟨max_eq_left l, max_eq_left l, h a l⟩
    · have a0 := (one_pos.trans l).ne'
      have a1 : X.c a ≠ 0 := w.ne_zero_iff.1 (by rwa [hc])
      have a2 : X.c (X.res s a) ≠ 0 := w.ne_zero_iff.1 (by rwa [hc, n])
      refine ⟨a, (u + X.c a) / X.c a, ?_, by rw [mul_div_cancel₀ _ a1]; simp [c_eq_algebraMap₂]⟩
      rw [map_div₀ s, map_add, su, ← c_res_eq_apply_c, map_div₀, map_div₀, hu, hu, hc, hc, n, max_eq_right l.le, div_self a0, add_div, add_div, div_self a1, div_self a2, add_sub_add_right_eq_sub, sub_eq_add_neg]
      exact ⟨rfl, rfl, on_lt na (by rw [map_div₀, u1, hc, n]; exact (div_lt_one (one_pos.trans l)).2 l) (by rw [w.map_neg, map_div₀, u1, hc]; exact (div_lt_one (one_pos.trans l)).2 l)⟩) (IsAlgClosed.splits q)
  intro x m o
  obtain ⟨q, r, e⟩ := (mem_adjoin_simple_iff _ x).1 m
  obtain ⟨c, y, v, rfl⟩ : x ∈ S := by rw [e, div_eq_mul_inv]; exact mul_mem (pol q) (inv _ (pol r))
  rw [map_mul, v.1, mul_one] at o
  exact k _ _ o v.2.1.le (by rw [← c_res_eq_apply_c, ← map_sub, hc]; exact h c (hc c ▸ o)) v.2.2
def onI : Subgroup X.Au where
  carrier := AbsoluteValueInertiaSet X w
  mul_mem' {g h} o q a l := by
    rw [← sub_add_sub_cancel _ (h a)]
    exact on_lt na (o _ (by simpa using on_le na (q a l).le l)) (q a l)
  one_mem' a _ := by simp
  inv_mem' {g} o := g.surjective.forall.2 fun a l => by
    rw [show g⁻¹ (g a) = a from g.symm_apply_apply a, w.map_sub]
    refine o a (not_lt.1 fun n => ?_)
    have r : w a⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ n
    have := on_lt na (o _ r.le) r
    rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (w.pos ((_root_.map_ne_zero g).2 (w.pos_iff.1 (one_pos.trans n))))] at this
    exact this.not_ge l
theorem on_V : ∃ V : X.ValuationRings, ∀ a, (a ∈ V ↔ w a ≤ 1) ∧ (V.valuation a < 1 ↔ w a < 1) := by
  let V : X.ValuationRings :=
    { carrier := {a | w a ≤ 1}
      mul_mem' := fun a b => (map_mul w _ _).trans_le (mul_le_one₀ a (w.nonneg _) b)
      one_mem' := (map_one w).le
      add_mem' := on_le na
      zero_mem' := (map_zero w).trans_le zero_le_one
      neg_mem' := fun a => (w.map_neg _).trans_le a
      mem_or_inv_mem' := fun a => (le_total (w a) 1).imp_right fun h => (map_inv₀ w a).trans_le (inv_le_one_of_one_le₀ h) }
  refine ⟨V, fun a => ⟨Iff.rfl, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.trans ?_⟩⟩
  by_cases a0 : a = 0
  · simp [a0]
  · exact (or_iff_right a0).trans (show ¬ w a⁻¹ ≤ 1 ↔ _ by rw [map_inv₀, not_le, one_lt_inv₀ (w.pos a0)])
omit na
theorem on_holds : RimInertiaCoversOpen := by
  rintro p _ X - t w T ⟨na, hc, z, r, r0, ht⟩ hT
  obtain ⟨u, hu⟩ : ∃ u, ∀ a, w (u + X.c a) = max 1 ‖a‖ := ⟨(t - X.c z) / X.c r, fun a => by
    have n := norm_pos_iff.2 r0
    have : X.c r ≠ 0 := (_root_.map_ne_zero _).2 r0
    rw [show (t - X.c z) / X.c r + X.c a = (t - X.c (z - a * r)) / X.c r by rw [map_sub, map_mul]; field_simp; ring, map_div₀, ht, hc, sub_sub_cancel_left, norm_neg, norm_mul, ← max_div_div_right n.le,
      div_self n.ne', mul_div_cancel_right₀ _ n.ne']⟩
  have tr : Transcendental (Qb p) u := fun o => by
    obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o
    have := hu (-a)
    rw [map_neg, add_neg_cancel, map_zero] at this
    exact (one_pos.trans_le (le_max_left _ _)).ne this
  have := isAlgebraic_adjoin_simple_of_transcendental tr
  have : CharZero ℚ_[p]⟮u⟯ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  have := isGalois_of_isAlgClosed_charZero ℚ_[p]⟮u⟯ X.Ω
  let i : (X.Ω ≃ₐ[ℚ_[p]⟮u⟯] X.Ω) →* X.Au := (X.PointwiseFixingSubgroup _).subtype.comp (galEquivFixingSubgroup ℚ_[p]⟮u⟯).toMonoidHom
  have o : ∀ T : Set X.Ω, T.Finite → IsOpen ((X.PointwiseFixingSubgroup T).comap i : Set (X.Ω ≃ₐ[ℚ_[p]⟮u⟯] X.Ω)) := fun T h => by
    convert isOpen_setOf_fixes_of_finite (F := ℚ_[p]⟮u⟯) h using 1
    exact Set.ext fun s => mem_Fx_iff_forall_apply_eq (s := i s)
  have nb : ∀ U ∈ 𝓝 (1 : padicAbsGaloisGroup p), ∃ A : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ a ∈ A, σ a = a) → σ ∈ U := fun U h => by
    obtain ⟨E, d, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
    obtain ⟨A, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
    exact ⟨A, fun σ k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 k)⟩
  have c : Continuous (X.res.comp i) := continuous_of_continuousAt_one _ fun U h => by
    obtain ⟨A, k⟩ := nb U (by rwa [map_one] at h)
    exact Filter.mem_map.2 <| mem_of_superset ((o _ (A.finite_toSet.image X.c)).mem_nhds (one_mem _)) fun s m => k _ fun a l => X.c.injective ((c_res_eq_apply_c _ a).trans (mem_Fx_iff_forall_apply_eq.1 m _ ⟨a, l, rfl⟩))
  let D := (onI na).comap i
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    let _ : TopologicalSpace X.Ω := ⊥
    have : DiscreteTopology X.Ω := ⟨rfl⟩
    have : ContinuousSMul (X.Ω ≃ₐ[ℚ_[p]⟮u⟯] X.Ω) X.Ω := continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
    rw [show (D : Set (X.Ω ≃ₐ[ℚ_[p]⟮u⟯] X.Ω)) = ⋂ a : X.Ω, (fun g => g • a) ⁻¹' {y | w a ≤ 1 → w (y - a) < 1} from Set.ext fun g => by rw [Set.mem_iInter]; rfl]
    exact isClosed_iInter fun a => (isClosed_discrete _).preimage (continuous_id.smul continuous_const)))
  let φ := (X.res.comp i).comp D.subtype
  obtain ⟨U, u1, u2⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_map_subgroup_of_surjective φ.rangeRestrict ((c.comp continuous_subtype_val).subtype_mk _) φ.rangeRestrict_surjective (((X.PointwiseFixingSubgroup T).comap i).comap D.subtype)
    ((o T hT).preimage continuous_subtype_val)).mem_nhds (one_mem _))
  obtain ⟨A, k⟩ := nb U u1
  refine ⟨A, A.finite_toSet, fun σ m h => ?_⟩
  have : σ ∈ φ.range := by
    obtain ⟨s, a, rfl⟩ := exists_apply_eq_self_and_res_eq tr σ
    obtain ⟨g, e⟩ := (galEquivFixingSubgroup ℚ_[p]⟮u⟯).surjective ⟨s, by rw [Fx_adjoin_eq, mem_Fx_singleton_iff, a]⟩
    obtain rfl : i g = s := congrArg Subtype.val e
    obtain ⟨V, v⟩ := on_V na
    obtain ⟨g', g1, g2⟩ := exists_inertia_lift V (extendScalars (E := ((Qb p)⟮u⟯).restrictScalars ℚ_[p]) (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (Qb p) u))) g
      fun x l q => (v _).2.2 (on_rat na hc hu a h x l ((v x).1.1 q))
    exact ⟨⟨g', fun x l => (v _).2.1 (g1 x ((v x).1.2 l))⟩, AlgEquiv.ext fun b => X.c.injective ((c_res_eq_apply_c (i g') b).trans ((g2 _ (((Qb p)⟮u⟯).algebraMap_mem b)).trans (c_res_eq_apply_c (i g) b).symm))⟩
  obtain ⟨g, g1, g2⟩ := u2 (a := ⟨σ, this⟩) (k σ m)
  exact ⟨i g, ⟨g.2, g1⟩, congrArg Subtype.val g2⟩
end ProPGrothendieck.SO.G
