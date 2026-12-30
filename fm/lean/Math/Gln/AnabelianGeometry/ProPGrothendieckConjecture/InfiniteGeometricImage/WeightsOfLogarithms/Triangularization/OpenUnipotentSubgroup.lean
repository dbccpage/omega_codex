import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.OpenTriangularSubgroup

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR.J2 NormedSpace
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc IsNaturalTensorDerivation)
open scoped commutatorElement Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem isNilpotent_operator_of_mul_sub_one_eq_zero {Γ : Type} [Monoid Γ] [TopologicalSpace Γ] {χ : Γ → ℤ_[p]ˣ} {w Θ} (h : IsNaturalTensorDerivation χ w Θ) {n} {r : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]} (c : Continuous r) {S} (s : S ∈ 𝓝 1)
    (u : ∀ x ∈ S, ∀ y ∈ S, (r x - 1) * (r y - 1) = 0) : IsNilpotent (Θ _ r) := by
  have z : Θ (Fin n) 1 = 0 := Matrix.ext fun i j => by
    have := (h.2 Unit (Fin n) 1 1 continuous_const continuous_const).1 (of fun k _ => if k = j then 1 else 0) (.of_forall fun e => by simp)
    simpa [SurfaceGroupOuterActions.C.nu_unit_one_eq_zero h, mul_apply] using (congrFun (congrFun this i) ()).symm
  let M := Submodule.span ℚ_[p] {v | ∃ y ∈ S, ∃ t, v = (r y - 1) *ᵥ t}
  obtain ⟨g, e⟩ := LinearMap.exists_extend (LinearMap.id : M →ₗ[ℚ_[p]] M)
  let π := LinearMap.toMatrix' (M.subtype ∘ₗ g)
  have q : ∀ v, π *ᵥ v = g v := fun v => LinearMap.toMatrix'_mulVec ..
  have a := (h.2 (Fin n) _ 1 r continuous_const c).1 π (eventually_of_mem s fun x m => ext_of_mulVec_single fun i => by
    have := (Submodule.span_le (p := LinearMap.ker (toLin' (r x - 1)))).2 (by rintro _ ⟨y, k, t, rfl⟩; simp [-map_sub, u x m y k]) (g (Pi.single i 1)).2
    rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, sub_eq_zero, one_mulVec] at this
    rw [MonoidHom.one_apply, Matrix.mul_one, ← mulVec_mulVec, q, this])
  have b := (h.2 _ (Fin n) r 1 c continuous_const).1 (1 - π) (eventually_of_mem s fun x m => by
    rw [MonoidHom.one_apply, Matrix.one_mul, ← sub_eq_zero, ← mul_sub_one]
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, sub_mulVec, q, one_mulVec, zero_mulVec, sub_eq_zero]
    exact (congrArg Subtype.val (DFunLike.congr_fun e ⟨_, Submodule.subset_span ⟨x, m, _, rfl⟩⟩)).symm)
  rw [z, Matrix.mul_zero] at a
  rw [z, Matrix.zero_mul, show bc (1 - π) = 1 - bc π from (map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix ..).trans (by rw [map_one]; rfl), sub_mul, one_mul, sub_eq_zero] at b
  exact ⟨2, by rw [pow_two]; nth_rw 2 [b]; rw [← mul_assoc, ← a, zero_mul]⟩
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E} (sw : IsInertiaFamily 𝓦 Θ) {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (rp : IsVirtuallyOuterModule ρ)
include sw rp
section
variable (P : OpenNormalSubgroup Z.E) (kp : Z.κ.ker ≤ P.toSubgroup) {f : Z.E → ℂ_[p]} (T : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] T] (t : ∀ e ∈ P, f e ∈ T) (c : ContinuousOn f P)
include kp t c
theorem additive_character_eq_zero_on_geometric_inertia (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x + f y) (z : ∀ e ∈ P, ρ e = 1 → f e = 0) : ∀ I ∈ 𝓦, ∀ e ∈ I, Z.pr e = 1 → e ∈ P → f e = 0 := by
  have : MeasureValuedCocycles.Pf Z.E := {}
  obtain ⟨F, hF⟩ : ∃ F, F = (P.1 : Set Z.E).indicator f := ⟨_, rfl⟩
  have F1 : ∀ y ∈ P, F y = f y := fun y o => hF ▸ Set.indicator_of_mem o _
  have F0 : ∀ y ∉ P, F y = 0 := fun y o => hF ▸ Set.indicator_of_notMem o _
  have cj : ∀ x ∈ P, ∀ g, g⁻¹ * x * g ∈ P := P.isNormal'.conj_mem'
  have k : ∀ x ∈ P, ∀ y g, F (y * x * g) = F (y * g) + if y * g ∈ P then f (g⁻¹ * x * g) else 0 := fun x m y g => by
    rw [show y * x * g = y * g * (g⁻¹ * x * g) by group]
    split_ifs with l
    · rw [F1 _ l, F1 _ (mul_mem l (cj x m g)), a _ l _ (cj x m g)]
    · rw [F0 _ l, F0 _ (mt (mul_mem_cancel_right (cj x m g)).1 l), add_zero]
  have := k1_fd (V := P.1) (S := Submodule.span ℚ_[p] {f} ⊔ T.map (LinearMap.pi fun _ => LinearMap.id)) (fun u m => ⟨_, Submodule.add_mem_sup (Submodule.mem_span_singleton_self f) ⟨_, t u m, rfl⟩, fun y o => a y o u m⟩) F1 F0
  generalize hS : Submodule.span ℚ_[p] (Set.range fun g y => F (y * g)) = S at this
  have s : ∀ W : Submodule ℚ_[p] (Z.E → ℂ_[p]), (∀ g, (fun y => F (y * g)) ∈ W) ↔ S ≤ W := fun W => by rw [← hS, Submodule.span_le, Set.range_subset_iff]; rfl
  obtain ⟨m, β, τ, r, cr, hr⟩ := k1_rep S ((s (continuousSubmodule ..)).1 fun g => (hF ▸ k1_ind P.1 c : Continuous F).comp (continuous_mul_const g))
    fun x => (s (S.comap (LinearMap.funLeft _ _ (· * x)))).1 fun g => show (fun y => F (y * x * g)) ∈ S by simpa only [mul_assoc] using (s S).2 le_rfl (x * g)
  have hr1 : ∀ x, r x = LinearMap.toMatrixAlgEquiv β (τ x) := fun x => (hr x).1
  have tr : ∀ e ∈ P, ρ e = 1 → r e = 1 := fun e u v => by
    rw [hr1, map_eq_one_iff _ (AlgEquiv.injective _)]
    refine LinearMap.ext fun G => Subtype.ext (funext fun y => ((hr e).2 G y).trans ((s (LinearMap.eqLocus (LinearMap.proj (y * e) : (Z.E → ℂ_[p]) →ₗ[ℚ_[p]] ℂ_[p]) (LinearMap.proj y))).1 (fun g => (k e u y g).trans ?_) G.2))
    rw [z _ (cj e u g) (by rw [map_mul, map_mul, v, mul_one, ← map_mul, inv_mul_cancel, map_one]), ite_self, add_zero]; rfl
  intro I i e m u v
  let pj : Z.E → (Z.E → ℂ_[p]) →ₗ[ℚ_[p]] ℂ_[p] := LinearMap.proj
  obtain ⟨N, w⟩ := exists_openNormalSubgroup_subset_of_mem_nhds_one ((sw.2.2.2 _ r ⟨cr, fun e o => tr e (kp o) (rp.2.1 o), (rp.2.2.and ((Z.con.1.tendsto' 1 1 (map_one _)).eventually P.1.mem_nhds_one)).mono fun q o => tr _ o.2 o.1⟩).2.2
    (isNilpotent_operator_of_mul_sub_one_eq_zero sw.2.1 cr P.1.mem_nhds_one fun x u y v => by
      rw [hr1, hr1, ← map_one (LinearMap.toMatrixAlgEquiv β), ← map_sub, ← map_sub, ← map_mul, map_eq_zero_iff _ (AlgEquiv.injective _)]
      refine LinearMap.ext fun G => Subtype.ext (funext fun q => .trans ?_ ((s (LinearMap.ker (pj (q * x * y) - pj (q * x) - (pj (q * y) - pj q)))).1 (fun g => ?_) G.2))
      · simp [(hr _).2, pj]
      · show F (q * x * y * g) - F (q * x * g) - (F (q * y * g) - F (q * g)) = 0
        rw [k y v, k y v, show q * x * g = q * g * (g⁻¹ * x * g) by group, mul_mem_cancel_right (cj x u g)]; ring) I i)
  have := N.isNormal'
  have o := w (N.toSubgroup.pow_index_mem e) (pow_mem m _) (by rw [map_pow, u, one_pow])
  have pw : ∀ j : ℕ, f (e ^ j) = j * f e := fun j => by
    induction j with
    | zero => simpa using z 1 (one_mem _)
    | succ j h => rw [pow_succ, a _ (pow_mem v j) _ v, h, Nat.cast_succ, add_one_mul]
  have := (hr (e ^ N.toSubgroup.index)).2 ⟨_, (s S).2 le_rfl 1⟩ 1
  rw [(map_eq_one_iff _ (AlgEquiv.injective _)).1 ((hr1 _).symm.trans o)] at this
  have _ := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  simpa [F1 _ (pow_mem v _), F1 1 (one_mem _), pw, z 1 (one_mem _), Subgroup.index_ne_zero_of_finite] using this
theorem character_eq_one_on_geometric_inertia (a : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x * f y) (z : ∀ e, ρ e = 1 → f e = 1) (b : ∀ e ∈ P, ‖f e - 1‖ ≤ (p : ℝ)⁻¹) : ∀ I ∈ 𝓦, ∀ e ∈ I, Z.pr e = 1 → e ∈ P → f e = 1 := by
  have E := SenTheoryCharts.ex_holds₂ p ℂ_[p] Y.odd norm_one.le
  choose! v v0 v1 using fun e m => E.2 _ (b e m)
  have ij : ∀ {x y}, ‖x‖ ≤ (p : ℝ)⁻¹ → ‖y‖ ≤ (p : ℝ)⁻¹ → exp x = exp y → x = y := fun s u e => sub_eq_zero.1 (norm_eq_zero.1 (by rw [← (E.1 _ _ s u).2.1, e, sub_self, norm_zero]))
  intro I i e m u w
  rw [← v1 e w, additive_character_eq_zero_on_geometric_inertia sw rp P kp T (f := v) (fun e m => ?_) (fun x s => ?_) (fun x s y o => ij (v0 _ (mul_mem s o)) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (v0 x s) (v0 y o))) ?_)
    (fun e s o => ij (v0 e s) (by simp) (by rw [v1 e s, z e o, exp_zero])) I i e m u w, exp_zero]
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
theorem exists_openNormalSubgroup_unipotent (D : ℕ → Subgroup Z.E) (i : (D 0).index ≠ 0) (cm : ∀ j, ⁅D j, D j⁆ ≤ D (j + 1)) {d} (h : D d ≤ ρ.ker) {B : Set (MulAut Y.Q)} (b : Z.κ ⁻¹' B ∈ 𝓝 1) (r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p])) (hr : ∀ e x, r e x = bc (ρ e) *ᵥ x) :
    ∃ P : OpenNormalSubgroup Z.E, Z.κ.ker ≤ P.toSubgroup ∧ (∀ e ∈ P, Z.κ e ∈ B) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ GeometricInertiaClosure 𝓦 P, IsNilpotent (r e - 1) := by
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
  have g : ∀ z ∈ S, ∀ I ∈ 𝓦, ∀ e ∈ I, Z.pr e = 1 → e ∈ P → z.2 (r e z.1) = 1 := fun z l => by
    have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))
    refine character_eq_one_on_geometric_inertia sw rp P kp (f := fun e => z.2 (r e z.1)) (.span ℚ_[p] (Set.range fun k : Fin n × Fin n => z.1 k.2 * z.2 (Pi.single k.1 1))) (fun e _ => ?_) (c _ _).continuousOn (mu z l)
      (fun e o => by simpa [r1 e o] using (a z l).1) fun e m => ?_
    · simp only [co]
      exact sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    · obtain ⟨y, -, s, -, e⟩ := q e m
      rw [e]; exact ((w s).2 z l).le
  obtain ⟨χ, hχ⟩ : ∃ χ : S → P.toSubgroup →* ℂ_[p], ∀ z e, χ z e = z.1.2 (r e z.1.1) := ⟨fun z => ⟨⟨fun e => z.1.2 (r e z.1.1), by simpa using (a z z.2).1⟩, fun x y => mu z z.2 x x.2 y y.2⟩, fun _ _ => rfl⟩
  have le : ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ GeometricInertiaClosure 𝓦 P ≤ (⨅ z, (χ z).ker).map P.toSubgroup.subtype := by
    refine sup_le (Subgroup.commutator_le.2 fun x s y t => ⟨⁅(⟨x, s⟩ : P.toSubgroup), (⟨y, t⟩ : P.toSubgroup)⁆, Subgroup.mem_iInf.2 fun z => ?_, rfl⟩) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (P.isClosed.isClosedMap_subtype_val _ ?_))
    · exact congrArg Units.val (Abelianization.commutator_subset_ker (χ z).toHomUnits (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
    · exact fun e ⟨m, s, I, t, k⟩ => ⟨⟨e, m⟩, Subgroup.mem_iInf.2 fun z => (hχ z _).trans (g z z.2 I t e k s m), rfl⟩
    · rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun z => isClosed_singleton.preimage (f := χ z) (((c _ _).comp continuous_subtype_val).congr fun e => (hχ z e).symm)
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
end ProPGrothendieck.SO.F
