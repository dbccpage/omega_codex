import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.Unipotence

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR.J2 NormedSpace
open ProPGrothendieck.SO.F hiding additive_character_eq_zero_on_geometric_inertia character_eq_one_on_geometric_inertia exists_openNormalSubgroup_unipotent exists_layer_log_and_long_words_vanish inertiaLongWordsVanish_holds
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped commutatorElement Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D₀ : Subgroup Z.E} {χ₀} (sw : IsCyclotomicWeightSubgroup D₀ χ₀)
include sw
section
variable {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (rp : F.IsVirtuallyOuterModule ρ)
include rp
section
variable (P : OpenNormalSubgroup Z.E) (kp : Z.κ.ker ≤ P.toSubgroup) {f : Z.E → ℂ_[p]} (T : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] T] (t : ∀ e ∈ P, f e ∈ T) (c : ContinuousOn f P)
include kp t c
theorem additive_eq_zero_on_geometric_part (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x + f y) (z : ∀ e ∈ P, ρ e = 1 → f e = 0) : ∀ e ∈ D₀, e ∈ P → f e = 0 := fun e u v => (forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => by
  refine s_inv sw P (f := τ ∘ f) (continuousOn_iff_continuous_domRestrict.2 ((τ ∘ₗ T.subtype).continuous_of_finiteDimensional.comp (f := fun d : ↥(D₀ ⊓ P.toSubgroup) => (⟨f d, t d d.2.2⟩ : T))
    ((c.comp_continuous continuous_subtype_val fun d => d.2.2).subtype_mk _))) (fun d o => ⟨fun d' o' => by simp [a d o.2 d' o'.2], fun g m => congrArg τ (add_right_cancel (b := f g) (by
      rw [← a _ (mul_mem (mul_mem m o.2) (inv_mem m)) g m, inv_mul_cancel_right, a g m d o.2, add_comm])), fun ⟨q, i⟩ => ?_⟩) e ⟨u, v⟩
  obtain ⟨N, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 rp.2.2)
  have := N.isNormal'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have pw : ∀ j : ℕ, f (d ^ j) = j * f d := fun j => by
    induction j with
    | zero => simpa using z 1 (one_mem _)
    | succ j h => rw [pow_succ, a _ (pow_mem o.2 j) _ o.2, h, Nat.cast_succ, add_one_mul]
  have := (pw _).symm.trans (z _ (pow_mem o.2 N.toSubgroup.index) (by
    rw [map_pow, show ρ d = ρ (Z.j q) by rw [← mul_inv_cancel_left d (Z.j q), map_mul, show ρ (d⁻¹ * _) = 1 from rp.2.1 (by simp [k_j, i]), mul_one], ← map_pow, ← map_pow]
    exact (interior_subset (w (N.toSubgroup.pow_index_mem q)) :)))
  simp [(mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)]
theorem character_eq_one_on_geometric_part (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x * f y) (z : ∀ e, ρ e = 1 → f e = 1) (b : ∀ e ∈ P, ‖f e - 1‖ ≤ (p : ℝ)⁻¹) : ∀ e ∈ D₀, e ∈ P → f e = 1 := by
  have E := SenTheoryCharts.ex_holds₂ p ℂ_[p] Y.odd norm_one.le
  choose! v v0 v1 using fun e m => E.2 _ (b e m)
  have ij : ∀ {x y}, ‖x‖ ≤ (p : ℝ)⁻¹ → ‖y‖ ≤ (p : ℝ)⁻¹ → exp x = exp y → x = y := fun s u e => sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E.1 _ _ s u).2.1, e, sub_self, norm_zero]))
  intro e m w
  rw [← v1 e w, additive_eq_zero_on_geometric_part sw rp P kp T (f := v) (fun e m => ?_) (fun x s => ?_) (fun x s y o => ij (v0 _ (mul_mem s o)) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (v0 x s) (v0 y o))) ?_)
    (fun e s o => ij (v0 e s) (by simp) (by rw [v1 e s, z e o, exp_zero])) e m w, exp_zero]
  · have pw : ∀ j : ℕ, f (e ^ j) = f e ^ j := fun j => by
      induction j with
      | zero => simpa using z 1 (map_one _)
      | succ j h => rw [pow_succ, a _ (pow_mem m j) _ m, h, pow_succ]
    refine T.closed_of_finiteDimensional.mem_of_tendsto (CurvesOverTowers.tendsto_exp_difference_quotient Y.odd (v e)) (.of_forall fun j => ?_)
    rw [← Nat.cast_pow, ← nsmul_eq_mul, ← CurvesOverTowers.padicComplex_exp_pow_eq_exp_nsmul Y.odd (v0 e m), v1 e m, ← pw, ← z 1 (map_one _), ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_inv₀, ← Algebra.smul_def]
    exact T.smul_mem _ (sub_mem (t _ (pow_mem m _)) (t _ (one_mem _)))
  · exact tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 (c x s)).congr' (eventually_mem_nhdsWithin.mono fun y o => by rw [← v1 y o, ← v1 x s]; exact (E.1 _ _ (v0 y o) (v0 x s)).2.1))
  · rw [(E.1 _ _ (v0 x s) (v0 y o)).2.2 (.all _ _), v1 _ (mul_mem s o), v1 x s, v1 y o, a x s y o]
end
theorem exists_openNormal_commutator_unipotent (D : ℕ → Subgroup Z.E) (i : (D 0).index ≠ 0) (cm : ∀ j, ⁅D j, D j⁆ ≤ D (j + 1)) {d} (h : D d ≤ ρ.ker) {B : Set (MulAut Y.Q)} (b : Z.κ ⁻¹' B ∈ 𝓝 1) (r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p])) (hr : ∀ e x, r e x = bc (ρ e) *ᵥ x) :
    ∃ P : OpenNormalSubgroup Z.E, Z.κ.ker ≤ P.toSubgroup ∧ (∀ e ∈ P, Z.κ e ∈ B) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup), IsNilpotent (r e - 1) := by
  have : MeasureValuedCocycles.Pf Z.E := {}
  have : (D 0).FiniteIndex := ⟨i⟩
  have := Subgroup.finiteIndex_of_le (D 0).le_topologicalClosure
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (D 0).isClosed_topologicalClosure
  have : CompactSpace (D 0).topologicalClosure := isCompact_iff_compactSpace.1 (D 0).isClosed_topologicalClosure.isCompact
  have co : ∀ e x (τ : Dual ℂ_[p] _), τ (r e x) = ∑ i, ∑ j, ρ e i j • (x j * τ (Pi.single i 1)) := fun e x τ => by
    rw [hr, ← Finset.univ_sum_single (_ *ᵥ x), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one ((_ *ᵥ x) i), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp [mulVec, dotProduct, Finset.sum_mul, Algebra.smul_def, mul_assoc]
  have c : ∀ x (τ : Dual ℂ_[p] _), Continuous fun e => τ (r e x) := fun x τ => by
    simp only [co]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (rp.1.matrix_elem i j).smul continuous_const
  have r1 : ∀ e, ρ e = 1 → r e = 1 := fun e u => LinearMap.ext fun x => by simp [hr, u]
  have ds : ∀ j, ∀ e ∈ derivedSeries (D 0).topologicalClosure j, e.1 ∈ (D j).topologicalClosure := fun j => by
    induction j with
    | zero => exact fun e _ => e.2
    | succ j ih => exact (Subgroup.commutator_le (H₃ := (D (j + 1)).topologicalClosure.subgroupOf _)).2 fun a x b y =>
        map_mem_closure₂ (f := fun a b : Z.E => a * b * a⁻¹ * b⁻¹) (by fun_prop) (ih a x) (ih b y) fun a x b y => cm j (Subgroup.commutator_mem_commutator x y)
  obtain ⟨K, S, f, a, u⟩ := exists_open_triangular_subgroup d n _ _ (r.comp (D 0).topologicalClosure.subtype) (by simp) (fun x τ => (c x τ).comp continuous_subtype_val) fun e m =>
    r1 _ (Subgroup.topologicalClosure_minimal _ h (isClosed_singleton.preimage rp.1) (ds d e (derivedSeries_antitone _ d.le_succ m)))
  obtain ⟨N, w⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one (inter_mem (inter_mem b ((o.isOpenMap_subtype_val _ K.isOpen).mem_nhds ⟨1, one_mem K, rfl⟩)) ((eventually_all_finite f).2 fun z m =>
    ((c z.1 z.2).sub continuous_const).norm.continuousAt.eventually_lt_const (show ‖z.2 (r 1 z.1) - 1‖ < (p : ℝ)⁻¹ by simpa [(a z m).1] using hp.out.pos)))
  have := N.isNormal'
  let P : OpenNormalSubgroup Z.E := ⟨⟨N.toSubgroup ⊔ Z.κ.ker, Subgroup.isOpen_mono le_sup_left N.isOpen⟩, inferInstanceAs (Subgroup.Normal (_ ⊔ _))⟩
  have q : ∀ e ∈ P, ∃ y ∈ K, y.1 ∈ N ∧ Z.κ e = Z.κ y ∧ r e = r y := fun e m => by
    obtain ⟨y, s, k, t, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    obtain ⟨y, v, rfl⟩ := (w s).1.2
    exact ⟨y, v, s, by rw [map_mul, t, mul_one], by rw [map_mul, r1 k (rp.2.1 t), mul_one]⟩
  have mu : ∀ z ∈ S, ∀ x ∈ P, ∀ y ∈ P, z.2 (r (x * y) z.1) = z.2 (r x z.1) * z.2 (r y z.1) := fun z m x s y t => by
    obtain ⟨x', s, -, -, e⟩ := q x s
    obtain ⟨y', t, -, -, e'⟩ := q y t
    rw [map_mul, e, e', ← map_mul]
    exact (a z m).2 _ s _ t
  have kp : Z.κ.ker ≤ P.toSubgroup := le_sup_right
  clear_value P
  have g : ∀ z ∈ S, ∀ e ∈ D₀, e ∈ P → z.2 (r e z.1) = 1 := fun z l => by
    have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))
    refine character_eq_one_on_geometric_part sw rp P kp (f := fun e => z.2 (r e z.1)) (.span ℚ_[p] (Set.range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))) (fun e _ => ?_) (c _ _).continuousOn (mu z l)
      (fun e o => by simpa [r1 e o] using (a z l).1) fun e m => ?_
    · simp only [co]
      exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · obtain ⟨y, -, s, -, e⟩ := q e m
      rw [e]; exact ((w s).2 z l).le
  obtain ⟨χ, hχ⟩ : ∃ χ : S → P.toSubgroup →* ℂ_[p], ∀ z e, χ z e = z.1.2 (r e z.1.1) := ⟨fun z => ⟨⟨fun e => z.1.2 (r e z.1.1), by simpa using (a z z.2).1⟩, fun x y => mu z z.2 x x.2 y y.2⟩, fun _ _ => rfl⟩
  have le : ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup) ≤ (⨅ z, (χ z).ker).map P.toSubgroup.subtype := by
    refine sup_le (Subgroup.commutator_le.2 fun x s y t => ⟨⁅(⟨x, s⟩ : P.toSubgroup), (⟨y, t⟩ : P.toSubgroup)⁆, Subgroup.mem_iInf.2 fun z => ?_, rfl⟩) ?_
    · exact congrArg Units.val (Abelianization.commutator_subset_ker (χ z).toHomUnits (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    · exact fun e ⟨k, m⟩ => ⟨⟨e, m⟩, Subgroup.mem_iInf.2 fun z => (hχ z _).trans (g z z.2 e k m), rfl⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at u
  refine ⟨P, kp, fun e m => ?_, fun e m => ?_⟩
  · obtain ⟨y, -, s, t, -⟩ := q e m
    rw [t]; exact (w s).1.1
  obtain ⟨x, m, o⟩ := Subgroup.mem_map.1 (le m)
  obtain ⟨y, s, -, -, t⟩ := q x x.2
  rw [← o, Subgroup.coe_subtype, t]
  refine u y s fun z k => ?_
  rw [← t, ← hχ ⟨z, k⟩ x]
  exact Subgroup.mem_iInf.1 m ⟨z, k⟩
end
theorem exists_flag_and_logarithms_nilpotent (so : IsVirtuallySolubleOnLayers Z.κ.range) {U} (cu : IsOpenCharacteristicSubgroup U) : ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p U (Z.κ e)) ∧ (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ (D₀ ⊓ P.toSubgroup), ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧ (∀ s, ∃ n ≠ 0, ∃ (r : ℕ) (W : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p])), W 0 = ⊥ ∧ (∀ l, l ∈ W r ↔ IsZeroExtendedHom U l) ∧ ∀ i, W i ≤ W (i + 1) ∧ ∀ l ∈ W (i + 1),
    pb (Z.κ s ^ (n : ℕ)) l ∈ W (i + 1) ∧ (∀ k ∈ In Y, pb k l ∈ W (i + 1)) ∧ ∀ g ∈ D₀.map Z.κ, pb (g * Z.κ s ^ n * g⁻¹) l - pb (Z.κ s ^ n) l ∈ W i) ∧
    ∃ r, ∀ w : List (Z.κ '' D₀), w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → w.foldr (lg ·.1) l = 0 := by
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) cu
  obtain ⟨H, d, i, h⟩ := so U cu
  obtain ⟨_, _, _, pc⟩ := exists_p2c_of_isOpen cu.1
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨N, sm⟩ := HyperbolicCurves.exists_openSubgroup_trivialOnFrattini pc cu.1 fun k c u => ⟨fun m => by simpa using cu.2 k.symm (c.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)) _ m, cu.2 k c u⟩
  obtain ⟨r, hr⟩ : ∃ r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p]), ∀ e, r e = toLin' (bc (ρ e)) := ⟨(toLinAlgEquiv'.toMonoidHom.comp (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom).comp ρ, fun _ => rfl⟩
  obtain ⟨P, kp, b, u⟩ := exists_openNormal_commutator_unipotent sw rp (fun j => ((derivedSeries H j).map H.subtype).comap Z.κ.rangeRestrict)
    (by rwa [Subgroup.index_comap_of_surjective _ Z.κ.rangeRestrict_surjective, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    (fun j => Subgroup.commutator_le.2 fun x u y v => by rw [Subgroup.mem_comap, map_commutatorElement]; exact (Subgroup.map_commutator _ _ H.subtype).ge (Subgroup.commutator_mem_commutator u v)) (d := d)
    (fun e m => by
      obtain ⟨y, s, t⟩ := inv_mem m
      refine map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (toLin'.injective (LinearMap.ext fun x => sub_eq_zero.1 (eq_zero_of_scalarCombination_eq_zero φ li ?_)))
      have := (ac e⁻¹ x).1
      rw [inv_inv, ← show y.1.1 = Z.κ e⁻¹ from congrArg Subtype.val t] at this
      simp only [map_sub, toLin'_apply, Matrix.map_one _ (map_zero (algebraMap ℚ_[p] ℂ_[p])) (map_one _), one_mulVec, sub_eq_zero]
      exact this.trans (h y s _ ((ho _).2 ⟨x, rfl⟩)))
    (B := {k | ∀ u ∈ Set.univ, u⁻¹ * k u ∈ N}) (isCompact_univ.eventually_forall_of_forall_eventually (P := fun e u => u⁻¹ * Z.κ e u ∈ N) fun y _ =>
      (continuous_snd.inv.mul (k_con Z)).continuousAt.eventually_mem (N.isOpen.mem_nhds (by simp))) r fun e x => by rw [hr, toLin'_apply]
  refine ⟨P, fun e m => sm _ (ck e) fun y => b e m y trivial, fun e m => (u _ (inv_mem m)).elim fun j z => ⟨_, j, fun l o => ?_, rfl⟩, fun s => ?_, n, fun w e l o => ?_⟩
  · obtain ⟨x, rfl⟩ := (ho l).1 o
    rw [End.pow_apply, ← Function.Semiconj.iterate_right (f := lgF φ) (ga := (r e⁻¹ - 1 : End _ _)) (fun x => by rw [LinearMap.sub_apply, map_sub, hr, toLin'_apply, (ac e x).1]; rfl), ← End.pow_apply, z]
    simp
  · have := P.isNormal'
    have nD := sw.2.1
    have n2 : (D₀ ⊓ P.toSubgroup).Normal := inferInstance
    have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
    let N : ℕ → Submodule ℂ_[p] (Fin n → ℂ_[p]) := fun i => (fun T => ⨅ k : ↥(D₀ ⊓ P.toSubgroup), T.comap (r k - 1))^[i] ⊥
    have m : ∀ i x, x ∈ N (i + 1) ↔ ∀ k ∈ D₀ ⊓ P.toSubgroup, r k x - x ∈ N i := fun i x => by simp only [N, Function.iterate_succ_apply']; simp
    have st : ∀ i e, ∀ x ∈ N i, r e x ∈ N i := fun i => by
      induction i with
      | zero => exact fun e x (o : x = 0) => show _ = 0 by rw [o, map_zero]
      | succ i a => exact fun e x o => (m _ _).2 fun k c => by simpa [← End.mul_apply, ← map_mul, mul_assoc] using a e _ ((m _ _).1 o _ (n2.1 k c e⁻¹))
    have tp : ∀ i x, (∀ l : List ↥(D₀ ⊓ P.toSubgroup), l.length = i → l.foldr (fun (k : ↥(D₀ ⊓ P.toSubgroup)) b => r k b - b) x = 0) → x ∈ N i := fun i => by
      induction i with
      | zero => exact fun x o => o [] rfl
      | succ i a => exact fun x o => (m _ _).2 fun k c => a _ fun l e => by have := o (l ++ [⟨k, c⟩]) (by simp [e]); rwa [List.foldr_append] at this
    have f1 : ∀ e x, pb (Z.κ e) (lgF φ x) = lgF φ (r e⁻¹ x) := fun e x => by rw [hr]; exact (ac e x).1.symm
    have ik : ∀ i e, ∀ l ∈ (N i).map (lgF φ), pb (Z.κ e) l ∈ (N i).map (lgF φ) := by rintro i e _ ⟨x, o, rfl⟩; exact ⟨_, st i _ x o, (f1 e x).symm⟩
    refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, n, fun i => (N i).map (lgF φ), Submodule.map_bot _, fun l => ⟨fun ⟨x, _, e⟩ => (ho l).2 ⟨x, e⟩, fun o => ((ho l).1 o).imp fun x e => ⟨tp n x fun l a =>
      SO.P.foldr_sub_eq_zero_of_unipotent l _ (r.comp (D₀ ⊓ P.toSubgroup).subtype) (fun k => u _ (Subgroup.mem_sup_right k.2)) (by simp [a]) x, e⟩⟩, fun i => ⟨Submodule.map_mono fun x o => (m _ _).2 fun k _ => sub_mem (st i k x o) o,
      fun l o => ⟨map_pow Z.κ s _ ▸ ik _ _ l o, by rintro _ ⟨q, rfl⟩; exact k_j Z q ▸ ik _ _ l o, ?_⟩⟩⟩
    rintro _ ⟨g, a, rfl⟩
    obtain ⟨x, o, rfl⟩ := o
    have b := P.toSubgroup.pow_index_mem s
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, f1, f1, ← map_sub]
    generalize s ^ _ = t at b
    exact ⟨_, (m _ _).1 (st _ t⁻¹ x o) (g * t⁻¹ * g⁻¹ * t) ⟨by simpa [mul_assoc] using mul_mem a (nD.1 _ (inv_mem a) t⁻¹), mul_mem (P.isNormal'.1 _ (inv_mem b) g) b⟩, by simp [← End.mul_apply, ← map_mul, mul_assoc]⟩
  obtain ⟨x, rfl⟩ := (ho l).1 o
  have z := span_sub_one_pow_finrank_eq_bot (r.comp (D₀ ⊓ P.toSubgroup).subtype) fun k => u _ (Subgroup.mem_sup_right k.2)
  generalize hJ : Submodule.span ℂ_[p] (Set.range fun k => (r.comp (D₀ ⊓ P.toSubgroup).subtype) k - 1) = J at z
  suffices ∃ A ∈ J ^ w.length, ∀ x, w.foldr (lg ·.1) (lgF φ x) = lgF φ (A x) by
    obtain ⟨A, s, t⟩ := this
    rw [finrank_fin_fun] at z
    rw [e, z] at s
    rw [t, s]; simp
  clear e
  induction w with
  | nil => exact ⟨1, Submodule.one_le.1 (pow_zero J).ge, fun _ => rfl⟩
  | cons k w ih =>
    obtain ⟨A, s, t⟩ := ih
    obtain ⟨_, e, m, rfl⟩ := k
    have v := (sw.2.2.2.2.2.1 e⁻¹).1
    refine ⟨toLin' (lm p (bc (ρ e⁻¹))) * A, (pow_succ' J _).ge (Submodule.mul_mem_mul ?_ s), fun x => (congrArg _ (t x)).trans ((ac e _).2 v).symm⟩
    obtain ⟨_, -, a, c⟩ := k_lm rp.1 rp.2.1 v
    refine (J.comap toLin'.toLinearMap).closed_of_finiteDimensional.mem_of_frequently_of_tendsto ((frequently_pow_prime_pow_mem P kp v).mono fun j o => Submodule.smul_mem _ _ (hJ.le (Submodule.subset_span
      ⟨⟨e⁻¹ ^ p ^ j, pow_mem (inv_mem m) _, o⟩, ?_⟩))) (a ▸ c)
    show r (e⁻¹ ^ p ^ j) - 1 = toLin' (bc (ρ e⁻¹) ^ p ^ j - 1)
    rw [map_pow, map_sub, toLin'_one, toLin'_pow, hr]; rfl
omit sw in
theorem commutatorFlagStatement_holds : CommutatorFlagStatement := by
  intro p _ Y Z D χ sw so _
  refine ⟨fun O c => (exists_flag_and_logarithms_nilpotent sw so c).elim fun _ h => h.2.2.2, fun s O c => (exists_flag_and_logarithms_nilpotent sw so c).elim fun _ h => h.2.2.1 s, fun U c => (exists_flag_and_logarithms_nilpotent sw so c).imp fun P ⟨a, b, _⟩ => ⟨fun e m => b e (Subgroup.mem_sup_left m), fun s => ?_⟩⟩
  have := P.isNormal'
  have := sw.2.1
  refine ⟨⟨le_sup_right, ↥(Z.j.range ⊔ D ⊓ P.toSubgroup), inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 (Subgroup.mul_normal Z.j.range (D ⊓ P.toSubgroup) ▸ (isCompact_range Z.con.1).mul (sw.1.inter P.isClosed).isCompact),
    Z.κ.comp (Subgroup.subtype _), (k_con Z).comp (continuous_subtype_val.prodMap continuous_id), ?_⟩, Subgroup.le_normalizer_map _ ⟨s, (Subgroup.normalizer_eq_top _).ge trivial, rfl⟩, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup, sup_comm, ← MonoidHom.range_comp, show Z.κ.comp Z.j = MulAut.conj from MonoidHom.ext (k_j Z)]
  · rintro _ ⟨e, m, rfl⟩
    have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
    exact ⟨_, Subgroup.index_ne_zero_of_finite, _, ⟨pow_mem m _, P.toSubgroup.pow_index_mem e⟩, map_pow ..⟩
  · rintro _ ⟨e, m, rfl⟩
    exact ⟨a e m.2, b e (Subgroup.mem_sup_right m)⟩
  · rintro _ ⟨e, m, rfl⟩ N
    exact ⟨_, Subgroup.subset_closure ⟨⟨e, m.1, rfl⟩, e, m, rfl⟩, by simp⟩
end ProPGrothendieck.SO.S
