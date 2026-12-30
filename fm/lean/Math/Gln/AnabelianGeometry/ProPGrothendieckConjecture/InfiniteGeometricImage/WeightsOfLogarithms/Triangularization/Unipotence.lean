import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.OpenUnipotentSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical Pointwise
theorem span_sub_one_pow_finrank_eq_bot {C Γ V : Type} [Field C] [IsAlgClosed C] [CharZero C] [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : Γ →* End C V) (h : ∀ k, IsNilpotent (ρ k - 1)) :
    Submodule.span C (Set.range fun k => ρ k - 1) ^ finrank C V = ⊥ := by
  rw [Submodule.span_pow, Submodule.span_eq_bot]
  intro a m
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  choose k e using fun i => (f i).2
  have : ∀ (l : List Γ) v, (l.map fun k => ρ k - 1).prod v = l.foldr (fun k b => ρ k b - b) v := fun l v => by
    induction l with
    | nil => rfl
    | cons k l i => rw [List.map_cons, List.prod_cons, End.mul_apply, i]; rfl
  refine LinearMap.ext fun v => .trans ?_ ((this _ v).trans (P.foldr_sub_eq_zero_of_unipotent (List.ofFn k) V ρ h (by simp) v))
  simp only [List.map_ofFn, Function.comp_def, e]
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E}
open ProPGrothendieck.PadicSimpsonCocycles in
theorem exists_zc_extending_cocycle {O : Subgroup Y.Q} {ζ : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ 0) {c : O → ℂ_[p]} (a : Continuous c) (b : ∀ u v, c (u * v) = c u + ζ u * c v) : ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair O ζ c' ∧ ∀ u : O, c' u = c u := by
  classical
  have e : ∀ u : O, (if h : u.1 ∈ O then c ⟨u, h⟩ else 0) = c u := fun u => dif_pos u.2
  refine ⟨fun u => if h : u ∈ O then c ⟨u, h⟩ else 0, ⟨z.1, continuousOn_iff_continuous_domRestrict.2 (a.congr fun u => (e u).symm), z.2.2.1, fun u m v n => ⟨(z.2.2.2 u m v n).1, ?_⟩⟩, e⟩
  simp only [dif_pos m, dif_pos n, dif_pos (mul_mem m n)]
  exact b ⟨u, m⟩ ⟨v, n⟩
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles in
theorem exists_p2c_of_isOpen {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) : ∃ (d : ℕ) (y : Fin d → Y.Q) (l : Fin d → Y.Q → ℂ_[p]), HyperbolicCurves.P2c O y l := by
  obtain ⟨n, x, hx⟩ := (systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, -, -, a3⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 n x hx
  obtain ⟨-, z, e, s⟩ := hx
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose t zt ht using fun i => exists_zc_extending_cocycle (ζ := 1) (c := fun u => zC p (l i u).toAdd) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (continuous_zC.comp (continuous_toAdd.comp (cl i))) (by simp)
  have σ := (Fintype.equivFin (Fin n ⊕ Fin n)).symm
  refine ⟨_, x ∘ σ, t ∘ σ, fun i => ⟨show x _ ∈ O from e _ ▸ (z _).2, zt _, fun u hu => ?_, fun j => ?_⟩, fun u hu => ?_⟩
  · rw [Function.comp, ht _ ⟨u, hu⟩, HyperbolicCurves.norm_padicInt_cast_padicComplex]; exact PadicInt.norm_le_one _
  · simp [e, ht, hl, Matrix.one_apply, apply_ite]
  · obtain ⟨n, e⟩ := a3 u hu
    exact ⟨n ∘ σ, fun m z => (e m z).trans (σ.sum_comp fun i => zC p (n i) * m (x i)).symm⟩
theorem frequently_pow_prime_pow_mem (P : OpenNormalSubgroup Z.E) (k : Z.κ.ker ≤ P.toSubgroup) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : ∃ᶠ i in atTop, e ^ p ^ i ∈ P := by
  obtain ⟨x, t⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := fun i : ℕ => e ^ p ^ i) (by simp)
  refine t.2.frequently (P.isOpen.mem_nhds (k (MulEquiv.ext fun y => ?_)))
  exact eq_of_nhds_neBot ((t.2.continuousAt_comp ((k_con Z).comp (.prodMk_left y)).continuousAt).clusterPt.mono ((tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y).congr fun i => by simp))
theorem exists_layer_log_and_long_words_vanish (sw : IsInertiaFamily 𝓦 Θ) (so : IsVirtuallySolubleOnLayers Z.κ.range) {U} (cu : IsOpenCharacteristicSubgroup U) : ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p U (Z.κ e)) ∧ (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ GeometricInertiaClosure 𝓦 P, ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧
    ∃ r, ∀ w : List (GeometricInertiaUnion 𝓦), w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → w.foldr (lg ·.1) l = 0 := by
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) cu
  obtain ⟨H, d, i, h⟩ := so U cu
  obtain ⟨_, _, _, pc⟩ := exists_p2c_of_isOpen cu.1
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨N, sm⟩ := HyperbolicCurves.exists_openSubgroup_trivialOnFrattini pc cu.1 fun k c u => ⟨fun m => by simpa using cu.2 k.symm (c.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)) _ m, cu.2 k c u⟩
  obtain ⟨r, hr⟩ : ∃ r : Z.E →* End ℂ_[p] (Fin n → ℂ_[p]), ∀ e, r e = toLin' (bc (ρ e)) := ⟨(toLinAlgEquiv'.toMonoidHom.comp (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom).comp ρ, fun _ => rfl⟩
  obtain ⟨P, kp, b, u⟩ := exists_openNormalSubgroup_unipotent sw rp (fun j => ((derivedSeries H j).map H.subtype).comap Z.κ.rangeRestrict)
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
  refine ⟨P, fun e m => sm _ (ck e) fun y => b e m y trivial, fun e m => (u _ (inv_mem m)).elim fun j z => ⟨_, j, fun l o => ?_, rfl⟩, n, fun w e l o => ?_⟩
  · obtain ⟨x, rfl⟩ := (ho l).1 o
    rw [End.pow_apply, ← Function.Semiconj.iterate_right (f := lgF φ) (ga := (r e⁻¹ - 1 : End _ _)) (fun x => by rw [LinearMap.sub_apply, map_sub, hr, toLin'_apply, (ac e x).1]; rfl), ← End.pow_apply, z]
    simp
  obtain ⟨x, rfl⟩ := (ho l).1 o
  have z := span_sub_one_pow_finrank_eq_bot (r.comp (GeometricInertiaClosure 𝓦 P).subtype) fun k => u _ (Subgroup.mem_sup_right k.2)
  generalize hJ : Submodule.span ℂ_[p] (Set.range fun k => (r.comp (GeometricInertiaClosure 𝓦 P).subtype) k - 1) = J at z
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
    obtain ⟨_, I, i, e, m, q, rfl⟩ := k
    have v := ((sw.2.2.1 I i).2.2.2.1 _ (inv_mem m)).1
    refine ⟨toLin' (lm p (bc (ρ e⁻¹))) * A, (pow_succ' J _).ge (Submodule.mul_mem_mul ?_ s), fun x => (congrArg _ (t x)).trans ((ac e _).2 v).symm⟩
    obtain ⟨_, -, a, c⟩ := k_lm rp.1 rp.2.1 v
    refine (J.comap toLin'.toLinearMap).closed_of_finiteDimensional.mem_of_frequently_of_tendsto ((frequently_pow_prime_pow_mem P kp v).mono fun j o => Submodule.smul_mem _ _ (hJ.le (Submodule.subset_span
      ⟨⟨e⁻¹ ^ p ^ j, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨o, by simp [q], I, i, pow_mem (inv_mem m) _⟩)⟩, ?_⟩))) (a ▸ c)
    show r (e⁻¹ ^ p ^ j) - 1 = toLin' (bc (ρ e⁻¹) ^ p ^ j - 1)
    rw [map_pow, map_sub, toLin'_one, toLin'_pow, hr]; rfl
theorem inertiaLongWordsVanish_holds : InertiaLongWordsVanish := by
  intro p _ Y Z 𝓦 Θ _ sw so
  refine ⟨fun O c => (exists_layer_log_and_long_words_vanish sw so c).elim fun _ h => h.2.2, fun U c => (exists_layer_log_and_long_words_vanish sw so c).imp fun P ⟨a, b, _⟩ => ⟨fun e m => b e (Subgroup.mem_sup_left m), fun s => ?_⟩⟩
  have := P.isNormal'
  have : (Subgroup.closure {e | e ∈ P.toSubgroup ∧ Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}).Normal := ⟨fun n m g => (Subgroup.closure_le (Subgroup.comap (MulAut.conj g).toMonoidHom (Subgroup.closure {e | e ∈ P.toSubgroup ∧ Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}))).2
    (by exact fun e ⟨u, v, I, i, w⟩ => Subgroup.subset_closure ⟨this.conj_mem e u g, by simp [v], _, (sw.2.2.1 I i).2.2.1 g, e, w, rfl⟩) m⟩
  have no : (GeometricInertiaClosure 𝓦 P).Normal := Subgroup.is_normal_topologicalClosure _
  have cl : IsClosed (GeometricInertiaClosure 𝓦 P : Set Z.E) := isClosed_closure
  have ge : ∀ {I e}, I ∈ 𝓦 → e ∈ I → Z.pr e = 1 → e ∈ P → e ∈ GeometricInertiaClosure 𝓦 P := fun i m q o => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨o, q, _, i, m⟩)
  refine ⟨⟨le_sup_right, ↥(Z.j.range ⊔ GeometricInertiaClosure 𝓦 P), inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 (Subgroup.mul_normal Z.j.range (GeometricInertiaClosure 𝓦 P) ▸ (isCompact_range Z.con.1).mul cl.isCompact),
    Z.κ.comp (Subgroup.subtype _), (k_con Z).comp (continuous_subtype_val.prodMap continuous_id), ?_⟩, Subgroup.le_normalizer_map _ ⟨s, (Subgroup.normalizer_eq_top _).ge trivial, rfl⟩, ?_, ?_, ?_⟩
  · rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup, sup_comm, ← MonoidHom.range_comp, show Z.κ.comp Z.j = MulAut.conj from MonoidHom.ext (k_j Z)]
  · rintro _ ⟨I, i, e, m, q, rfl⟩
    have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
    exact ⟨_, Subgroup.index_ne_zero_of_finite, _, ge i (pow_mem m _) (by simp [q]) (P.toSubgroup.pow_index_mem e), map_pow ..⟩
  · rintro _ ⟨e, m, rfl⟩
    exact ⟨a e (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun _ => And.left) P.isClosed m), b e (Subgroup.mem_sup_right m)⟩
  · rintro _ ⟨e, m, rfl⟩ N
    obtain ⟨x, u, v⟩ := mem_closure_iff_nhds.1 m _ (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := e) (P := fun x y => (Z.κ e y)⁻¹ * Z.κ x y ∈ N) fun y _ =>
      (((k_con Z).comp (continuous_const.prodMk continuous_snd)).inv.mul (k_con Z)).continuousAt.eventually_mem (N.isOpen.mem_nhds (by simp)))
    exact ⟨Z.κ x, (Subgroup.closure_le (Subgroup.comap Z.κ (Subgroup.closure (GeometricInertiaUnion 𝓦 ∩ (GeometricInertiaClosure 𝓦 P).map Z.κ)))).2 (by exact fun e ⟨u, v, I, i, w⟩ => Subgroup.subset_closure ⟨⟨I, i, e, w, v, rfl⟩, e, ge i w v u, rfl⟩) v, fun y => u y trivial⟩
theorem vu_of_lg : VirtuallySolubleAction.LogarithmsOnPolynomialFunctions → InertiaLongWordsVanish := fun _ => inertiaLongWordsVanish_holds
end ProPGrothendieck.SO.F
