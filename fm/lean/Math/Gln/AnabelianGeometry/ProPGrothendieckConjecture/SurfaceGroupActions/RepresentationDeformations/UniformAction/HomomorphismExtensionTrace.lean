import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Lefschetz

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
section
variable {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [AddCommGroup A] [TopologicalSpace A] {O : Subgroup Q}
open Classical in
theorem isZeroExtendedHom_dite (o : IsOpen (O : Set Q)) {h : O → A} (c : Continuous h) (m : ∀ u v, h (u * v) = h u + h v) :
    IsZeroExtendedHom O fun q => if t : q ∈ O then h ⟨q, t⟩ else 0 := by
  refine ⟨continuousOn_univ.1 (Set.union_compl_self (O : Set Q) ▸ ContinuousOn.union_of_isOpen
    (continuousOn_iff_continuous_domRestrict.2 (c.congr fun v => ?_)) (continuousOn_const.congr fun x n => dif_neg n) o
      (O.isClosed_of_isOpen o).isOpen_compl), fun x n => dif_neg n, fun x a y b => ?_⟩
  · have t : (v : Q) ∈ O := v.2
    simp only [Set.domRestrict, dif_pos t]
  · beta_reduce
    rw [dif_pos a, dif_pos b, dif_pos (O.mul_mem a b), ← m]; rfl
omit [IsTopologicalGroup Q] in
theorem extendedHom_map_one {f : Q → A} (h : IsZeroExtendedHom O f) : f 1 = 0 := by simpa using h.2.2 1 O.one_mem 1 O.one_mem
omit [IsTopologicalGroup Q] in
theorem isZeroExtendedHom_pow {f : Q → A} (h : IsZeroExtendedHom O f) {y : Q} (hy : y ∈ O) (n : ℕ) : f (y ^ n) = n • f y := by
  induction n with
  | zero => simpa using extendedHom_map_one h
  | succ n e => rw [pow_succ, h.2.2 _ (O.pow_mem hy n) _ hy, e, succ_nsmul]
omit [IsTopologicalGroup Q] in
theorem ho_conj_eq_of_mem {f : Q → A} (h : IsZeroExtendedHom O f) {y : Q} (hy : y ∈ O) (x : Q) : f (y * x * y⁻¹) = f x := by
  by_cases t : x ∈ O
  · have e := h.2.2 _ hy _ (O.inv_mem hy)
    rw [mul_inv_cancel, extendedHom_map_one h] at e
    rw [h.2.2 _ (O.mul_mem hy t) _ (O.inv_mem hy), h.2.2 _ hy _ t, add_right_comm, ← e, zero_add]
  · rw [h.2.1 x t, h.2.1 _ fun u => t ((O.mul_mem_cancel_left hy).1 ((O.mul_mem_cancel_right (O.inv_mem hy)).1 u))]
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q}
theorem surf_top_of_frattiniTrivialAction (X : Fr p) : Surf p (⊤ : Subgroup X.Q) := ⟨_, _, _, surfaceSystem_top_of_isProPSurfaceGroup X.sf⟩
theorem exists_dual_basis_zeroExtendedHom (o : IsOpen (O : Set X.Q)) : ∃ (g : ℕ) (z : Fin g ⊕ Fin g → X.Q) (π : Fin g ⊕ Fin g → X.Q → ℚ_[p]), 0 < g ∧
    (∀ j, IsZeroExtendedHom O (π j) ∧ z j ∈ O ∧ π j (z j) = 1) ∧ (∀ f : X.F, IsZeroExtendedHom O f → f = cb π (f ∘ z)) ∧
    ∀ f : X.Q → ℚ_[p], IsZeroExtendedHom O f → f = ∑ j, f (z j) • π j := by
  classical
  obtain ⟨g, a, b, s⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p X.Q X.pro (surf_top_of_frattiniTrivialAction X) O o
  obtain ⟨π, h1, h2⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p s
  have k : ∀ f : X.F, IsZeroExtendedHom O f → f = cb (fun j q => if t : q ∈ O then (fun u : O => (π j u : ℚ_[p])) ⟨q, t⟩ else 0)
      (f ∘ fun j => (Sum.elim a b j : O)) := fun f h => funext fun q => by
    by_cases t : q ∈ O
    · have e := ProcyclicUniformWeights.UniformWeights₂.u0_h2_span p o s h1 h2 (φ := fun u : O => f u)
        ⟨h.1.comp continuous_subtype_val, fun u v => h.2.2 _ u.2 _ v.2⟩ ⟨q, t⟩
      refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
      simp only [dif_pos t, Algebra.smul_def]
      exact mul_comm _ _
    · simp [cb, t, h.2.1 q t]
  refine ⟨g, _, _, by have := s.1; omega, fun j => ⟨isZeroExtendedHom_dite o (h := fun u : O => (π j u : ℚ_[p])) (continuous_subtype_val.comp (h1 j).1.domRestrict) fun u v => ?_,
    (Sum.elim a b j).2, ?_⟩, k, fun f h => funext fun q => (algebraMap ℚ_[p] ℂ_[p]).injective ?_⟩
  · exact (congrArg Subtype.val ((h1 j).2 _ u.2 _ v.2)).trans (PadicInt.coe_add _ _)
  · simp [h2]
  · have e := congrFun (k (fun y => algebraMap _ _ (f y)) ⟨(continuous_algebraMap _ _).comp h.1, fun x n => by simp [h.2.1 x n],
      fun x a y b => by simp [h.2.2 x a y b]⟩) q
    refine e.trans ?_
    simp only [cb, Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, Function.comp]
    exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
theorem continuous_action_automorphism (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem action_inclusion_eq_conj (y x : X.Q) : X.κ (X.j y) x = y * x * y⁻¹ := by rw [(X.inn 1 y).2.1, MulAut.conj_apply]
theorem normal_of_stable (s : IsOpenActionStableSubgroup O) : O.Normal := ⟨fun n a y => action_inclusion_eq_conj y n ▸ s.2 _ n a⟩
theorem exists_stable_le_of_isOpen (V : Subgroup X.Q) (o : IsOpen (V : Set X.Q)) : ∃ O ≤ V, IsOpenActionStableSubgroup O := by
  have hP : ∀ e ∈ (Set.univ : Set X.E), ∀ᶠ z : X.Q × X.E in nhds ((1 : X.Q), e), X.κ z.2 z.1 ∈ (V : Set X.Q) :=
    fun e _ => ((X.con.2.2.comp continuous_swap).continuousAt (x := ((1 : X.Q), e))).eventually_mem (o.mem_nhds (by simp))
  have hev := isCompact_univ.eventually_forall_of_forall_eventually (P := fun q e => X.κ e q ∈ (V : Set X.Q)) hP
  have m : ∀ q, q ∈ (⨅ e : X.E, V.comap (X.κ e).toMonoidHom) ↔ ∀ e, X.κ e q ∈ V := fun q => by simp
  refine ⟨_, fun q a => by simpa using (m q).1 a 1, Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (Filter.mem_of_superset hev fun q a => (m q).2 fun e => a e trivial), fun e q a => (m _).2 fun e' => ?_⟩
  simpa using (m q).1 a (e' * e)
def zeroExtendedHomsPadic (O : Subgroup X.Q) : Submodule ℚ_[p] (X.Q → ℚ_[p]) where
  carrier := {f | IsZeroExtendedHom O f}
  add_mem' a b := ⟨a.1.add b.1, fun x n => by simp [a.2.1 x n, b.2.1 x n], fun x u y v => by
    simp only [Pi.add_apply, a.2.2 x u y v, b.2.2 x u y v]; ring⟩
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, by simp⟩
  smul_mem' c f a := ⟨a.1.const_smul c, fun x n => by simp [a.2.1 x n], fun x u y v => by simp [a.2.2 x u y v, mul_add]⟩
theorem exists_transformsBy_homBasis (pb : BasisDualToPoints) (s : IsOpenActionStableSubgroup O) : ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ IsHomBasisExtendedByZero O φ := by
  obtain ⟨g, z, π, -, h1, -, h2⟩ := exists_dual_basis_zeroExtendedHom s.1
  have fd : FiniteDimensional ℚ_[p] (zeroExtendedHomsPadic O) := by
    have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range π)
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ_[p] (Set.range π)) fun f a =>
      (h2 f a).symm ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨d, ρ, φ, x, t, sp, du, -⟩ := pb p X (zeroExtendedHomsPadic O) fd fun f a => ⟨a.1, fun e => ⟨a.1.comp (continuous_action_automorphism e),
    fun x n => a.2.1 _ fun u => n (by simpa using s.2 e⁻¹ _ u), fun x u y v => by
      simpa using a.2.2 _ (s.2 e x u) _ (s.2 e y v)⟩⟩
  refine ⟨d, ρ, φ, t, s.1, Fintype.linearIndependent_iff.2 fun c e i => ?_, fun f => sp ▸ Iff.rfl⟩
  simpa [du] using congrFun e (x i)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]}
omit [Fintype ι] [DecidableEq ι] in
theorem isZeroExtendedHom_of_homBasis (m : IsHomBasisExtendedByZero O φ) (i : ι) : IsZeroExtendedHom O (φ i) := (m.2.2 _).1 (Submodule.subset_span ⟨i, rfl⟩)
theorem stable_of_transformsBy_homBasis (t : TransformsBy ρ φ) (m : IsHomBasisExtendedByZero O φ) : IsOpenActionStableSubgroup O := by
  refine ⟨m.1, fun e q a => by_contra fun n => ?_⟩
  obtain ⟨g, z, π, g0, h1, -⟩ := exists_dual_basis_zeroExtendedHom m.1
  obtain ⟨h, y, u⟩ := h1 (.inl ⟨0, g0⟩)
  generalize π _ = f at h u
  generalize z _ = x at y u
  have k : IsZeroExtendedHom O (f ∘ X.κ e) := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((m.2.2 f).2 h)
    have : (∑ i, c i • φ i) ∘ X.κ e = ∑ i, c i • ∑ k, ρ e⁻¹ k i • φ k := funext fun q => by
      have := fun i => (t.2 i).2 e⁻¹ q
      simp only [inv_inv] at this
      simp [this]
    rw [this]
    exact (zeroExtendedHomsPadic O).sum_mem fun i _ => (zeroExtendedHomsPadic O).smul_mem _ ((zeroExtendedHomsPadic O).sum_mem fun k _ => (zeroExtendedHomsPadic O).smul_mem _ (isZeroExtendedHom_of_homBasis m k))
  have o : IsOpen (O.comap (X.κ e⁻¹).toMonoidHom : Set X.Q) := m.1.preimage (continuous_action_automorphism e⁻¹)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨r, r0, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O.comap (X.κ e⁻¹).toMonoidHom) Subgroup.index_ne_zero_of_finite x
  have e1 := k.2.2 q a _ b
  have e2 : X.κ e ((X.κ e⁻¹).toMonoidHom (x ^ r)) = x ^ r := by simp
  simp only [Function.comp, map_mul, e2] at e1
  rw [h.2.1 _ n, h.2.1 _ fun w => n ((O.mul_mem_cancel_right (O.pow_mem y r)).1 w), isZeroExtendedHom_pow h y, u] at e1
  rw [zero_add, nsmul_one, eq_comm, Nat.cast_eq_zero] at e1
  omega
theorem rep_eq_one_of_fixes_linearIndependent (t : TransformsBy ρ φ) (l : LinearIndependent ℚ_[p] φ) {e : X.E} (h : ∀ i q, φ i (X.κ e⁻¹ q) = φ i q) : ρ e = 1 := by
  ext k i
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 l (fun k => ρ e k i - (1 : Matrix ι ι ℚ_[p]) k i) (funext fun q => ?_) k)
  simp [sub_mul, ((t.2 i).2 e q).symm.trans (h i q), one_apply]
theorem rep_inner_eq_one_of_mem (t : TransformsBy ρ φ) (m : IsHomBasisExtendedByZero O φ) (q : X.Q) (a : q ∈ O) : ρ (X.j q) = 1 :=
  rep_eq_one_of_fixes_linearIndependent t m.2.1 fun i x => by rw [← map_inv, action_inclusion_eq_conj, ho_conj_eq_of_mem (isZeroExtendedHom_of_homBasis m i) (O.inv_mem a)]
omit [DecidableEq ι] in
theorem eq_zero_of_combination_eq_zero (l : LinearIndependent ℚ_[p] φ) {c : ι → ℂ_[p]} (h : cb φ c = 0) : c = 0 := funext fun i =>
  (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun L => Fintype.linearIndependent_iff.1 l (fun k => L (c k)) (funext fun q => by
    simpa [cb, mul_comm] using congrArg L (congrFun h q)) i
def combinationLinearMap (φ : ι → X.Q → ℚ_[p]) : (ι → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := funext fun q => by simp [cb, Finset.sum_add_distrib]
  map_smul' a b := funext fun q => by simp [cb, Finset.mul_sum]
omit [DecidableEq ι] in
theorem exists_cb_iff_isZeroExtendedHom (m : IsHomBasisExtendedByZero O φ) (f : X.F) : (∃ c, f = cb φ c) ↔ IsZeroExtendedHom O f := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨continuous_finsetSum _ fun i _ => (isZeroExtendedHom_of_homBasis m i).1.smul continuous_const, fun x n => by simp [cb, (isZeroExtendedHom_of_homBasis m _).2.1 x n],
      fun x u y v => by simp [cb, (isZeroExtendedHom_of_homBasis m _).2.2 x u y v, add_smul, Finset.sum_add_distrib]⟩
  · intro h
    obtain ⟨g, z, π, -, h1, h2, -⟩ := exists_dual_basis_zeroExtendedHom m.1
    choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 ((m.2.2 _).2 (h1 j).1)
    refine ⟨fun i => ∑ j, a j i • f (z j), (h2 f h).trans (funext fun q => ?_)⟩
    simp only [cb, ← ha, Finset.sum_apply, Finset.sum_smul, Finset.smul_sum, Pi.smul_apply, smul_smul, smul_eq_mul, Function.comp]
    rw [Finset.sum_comm]
    simp only [mul_comm]
omit [DecidableEq ι] in
theorem exists_linearEquiv_homBasis (m : IsHomBasisExtendedByZero O φ) : ∃ E : (ι → ℂ_[p]) ≃ₗ[ℂ_[p]] SenOperatorFreeProP.ContinuousPadicComplexHoms p O, ∀ c (x : O), (E c).1 x = cb φ c x := by
  have k := fun c => (exists_cb_iff_isZeroExtendedHom m _).1 ⟨c, rfl⟩
  let L : (ι → ℂ_[p]) →ₗ[ℂ_[p]] SenOperatorFreeProP.ContinuousPadicComplexHoms p O := (LinearMap.funLeft _ _ Subtype.val ∘ₗ combinationLinearMap φ).codRestrict _ fun c =>
    ⟨(k c).1.comp continuous_subtype_val, fun u v => (k c).2.2 _ u.2 _ v.2⟩
  refine ⟨.ofBijective L ⟨(injective_iff_map_eq_zero L).2 fun c h => eq_zero_of_combination_eq_zero m.2.1 (funext fun q => ?_), fun h => ?_⟩, fun _ _ => rfl⟩
  · by_cases t : q ∈ O
    · exact congrFun (congrArg Subtype.val h) ⟨q, t⟩
    · exact (k c).2.1 q t
  · obtain ⟨c, e⟩ := (exists_cb_iff_isZeroExtendedHom m _).2 (isZeroExtendedHom_dite m.1 h.2.1 h.2.2)
    exact ⟨c, Subtype.ext (funext fun x => (congrFun e x).symm.trans (dif_pos x.2))⟩
theorem cb_mulVec_eq_cb_action_inv (t : TransformsBy ρ φ) (e : X.E) (c : ι → ℂ_[p]) (x : X.Q) : cb φ (bc (ρ e) *ᵥ c) x = cb φ c (X.κ e⁻¹ x) := by
  simp only [cb, (t.2 _).2 e x, mulVec, dotProduct, map_apply, Finset.sum_smul, Finset.smul_sum, ← Algebra.smul_def, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem trace_rep_inner_eq_two_of_not_mem (t : TransformsBy ρ φ) (m : IsHomBasisExtendedByZero O φ) (q : X.Q) (n : q ∉ O) : (ρ (X.j q)).trace = 2 := by
  obtain ⟨E, hE⟩ := exists_linearEquiv_homBasis m
  have k := ProcyclicUniformWeights.UniformWeights₂.lefschetzTraceEqTwo_holds₂ p X.Q X.pro (surf_top_of_frattiniTrivialAction X) O (normal_of_stable (stable_of_transformsBy_homBasis t m)) m.1 q⁻¹ (E.conj (toLin' (bc (ρ (X.j q)))))
    (fun a => n (O.inv_mem_iff.1 a)) fun f x y e => by
      obtain ⟨c, rfl⟩ := E.surjective f
      rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, hE, hE, toLin'_apply, cb_mulVec_eq_cb_action_inv t, ← map_inv, action_inclusion_eq_conj, e]
  rw [LinearMap.trace_conj', trace_toLin'_eq] at k
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [map_ofNat, ← k]
  simp [trace]
theorem layerCohomology_of_basisDualToPoints : BasisDualToPoints → LayerCohomology := by
  refine fun pb => ⟨fun p _ X V => ⟨fun o => ?_, fun s => ⟨normal_of_stable s, exists_transformsBy_homBasis pb s⟩⟩, fun p _ X ι _ _ ρ φ O t m =>
    ⟨stable_of_transformsBy_homBasis t m, ⟨t.1, fun e h => rep_eq_one_of_fixes_linearIndependent t m.2.1 fun i q => ?_, Filter.mem_of_superset (m.1.mem_nhds O.one_mem) (rep_inner_eq_one_of_mem t m)⟩, rep_inner_eq_one_of_mem t m, ?_, trace_rep_inner_eq_two_of_not_mem t m,
      (injective_iff_map_eq_zero (combinationLinearMap φ)).2 fun c => eq_zero_of_combination_eq_zero m.2.1, exists_cb_iff_isZeroExtendedHom m, fun w Θ nt q => (nt.2 ι ι ρ ρ t.1 t.1).1 _ ?_⟩⟩
  · obtain ⟨N, -, a, b⟩ := ProcyclicUniformWeights.UniformWeights₂.existsProperOpenNormal_holds p X.Q X.pro (surf_top_of_frattiniTrivialAction X)
    obtain ⟨O, c, s⟩ := exists_stable_le_of_isOpen (V ⊓ N) (o.inter a)
    refine ⟨O, c.trans inf_le_left, s, fun e => ?_⟩
    rw [top_le_iff.1 (e ▸ c.trans inf_le_right : ⊤ ≤ N), Subgroup.index_top] at b
    omega
  · rw [map_inv, MonoidHom.mem_ker.1 h]; rfl
  · obtain ⟨E, -⟩ := exists_linearEquiv_homBasis m
    have k := ProcyclicUniformWeights.UniformWeights₂.riemannHurwitzSurfaceGroup_holds p X.Q X.pro (surf_top_of_frattiniTrivialAction X) O (normal_of_stable (stable_of_transformsBy_homBasis t m)) m.1
    rwa [ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ (by simp) _ _ (surfaceSystem_top_of_isProPSurfaceGroup X.sf), ← E.finrank_eq, Module.finrank_fintype_fun_eq_card] at k
  · have c : Continuous fun e : X.E => q⁻¹ * X.κ e q := continuous_const.mul (X.con.2.2.comp (Continuous.prodMk_left q))
    filter_upwards [c.continuousAt.eventually_mem (m.1.mem_nhds (x := q⁻¹ * X.κ 1 q) (by simp))] with e a
    have k := rep_inner_eq_one_of_mem t m _ a
    have u : e * X.j q = X.j q * X.j (q⁻¹ * X.κ e q) * e := by rw [← map_mul, mul_inv_cancel_left, (X.inn e q).1, inv_mul_cancel_right]
    rw [← map_mul ρ e, u, map_mul, map_mul, k, mul_one]
end ProPGrothendieck.SurfaceGroupOuterActions.C
