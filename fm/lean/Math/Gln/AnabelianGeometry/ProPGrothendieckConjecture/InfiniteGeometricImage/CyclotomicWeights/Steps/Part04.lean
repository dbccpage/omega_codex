import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part16

noncomputable section
namespace ProPGrothendieck.SO.G
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac UnramifiedBaseExtension)
open scoped Pointwise
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {T : Set X.Ω} {n : ℕ}
theorem exists_finset_fixing_mem_openSubgroup_padic (U : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ A : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ a ∈ A, σ a = a) → σ ∈ U := by
  obtain ⟨E, d, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (U.isOpen.mem_nhds (one_mem U))
  obtain ⟨A, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 d))
  exact ⟨A, fun σ k => h ((mem_fixingSubgroup_adjoin_iff _ _).2 k)⟩
theorem eventually_stabilizer_fixes_finite_stable_set (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (fT : T.Finite) (st : ∀ s ∈ X.PointwiseFixingSubgroup {t}, ∀ x ∈ T, s x ∈ T) :
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup T := by
  have k : ∀ f : X.Ω, ∀ᶠ z in cofinite, f ≠ 0 → ∀ V ∈ X.PP t {z}, V.valuation f = 1 := fun f => eventually_imp_distrib_left.2 (((ev_holds₂ p X hp).2 t ht).2.2 f)
  filter_upwards [(fT.eventually_all).2 fun x _ => (k x).and ((fT.eventually_all).2 fun y _ => k (y - x))] with z h V v s m e
  refine mem_Fx_iff_forall_apply_eq.2 fun x o => by_contra fun N => ?_
  have q : ∀ x ∈ T, x ∈ V := fun x o => (em (x = 0)).elim (· ▸ zero_mem V) fun a => (V.valuation_le_one_iff x).1 ((h x o).1 a V v).le
  have y := st s (mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 m).1) x o
  refine ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 ((h x o).2 _ y (sub_ne_zero.2 N) V v)).2 ?_
  rw [place_ev_sub v.1 (q _ y) (q x o), ← ev_smul_apply_of_fixes_c v.1 (mem_Fx_insert_Cs_iff.1 m).2 (q x o), e, sub_self]
theorem sn_smul_conj_of_mem_Fx {σ : _ → Matrix (Fin n) (Fin n) ℤ_[p]} (r : X.IsFixingGroupRep T σ) {V Θ} (h : X.IsSenOperatorAt σ V Θ) {g} (m : g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) : X.IsSenOperatorAt σ (g • V) (cx X σ g * Θ * cx X σ g⁻¹) := by
  obtain ⟨P, S, fS, h⟩ := h
  have gT := Fx_le_Fx_of_subset Set.subset_union_left m
  have mu : ∀ {a b}, a ∈ X.PointwiseFixingSubgroup T → b ∈ X.PointwiseFixingSubgroup T → cx X σ a * cx X σ b = cx X σ (a * b) := fun a b => by rw [cx, cx, cx, r.2.2.1 _ a _ b, Matrix.map_mul]
  have o : cx X σ 1 = 1 := by rw [cx, r.2.1]; exact Matrix.map_one _ (map_zero _) (map_one _)
  let u : GL (Fin n) ℂ_[p] := ⟨cx X σ g, cx X σ g⁻¹, by rw [mu gT (inv_mem gT), mul_inv_cancel, o], by rw [mu (inv_mem gT) gT, inv_mul_cancel, o]⟩
  refine ⟨u * P, g '' S ∪ T, (fS.image _).union r.1, fun y a k l l1 l2 => ?_⟩
  have yT := Fx_le_Fx_of_subset Set.subset_union_right a
  have r1 : X.res (g⁻¹ * y * g) = X.res y := by simp [res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset Set.subset_union_right m)]
  have := h (g⁻¹ * y * g) (conj_mem_fixer_of_maps_to a fun x o => .inl ⟨x, o, rfl⟩) (by rw [mul_smul, mul_smul, k, inv_smul_smul]) l l1 (by rw [l2, ClosedCurveField.χ, MonoidHom.comp_apply, MonoidHom.comp_apply, r1])
  have f := SurfaceGroupOuterActions.C.exp_conj_mul_eq_mul_exp u (zC p l • Θ)
  rw [mul_smul_comm, smul_mul_assoc] at f
  rw [r1] at this
  have q : (u.1 * P.1).map (X.res y • ·) = u.1 * P.1.map (X.res y • ·) := (Matrix.map_mul (f := MulSemiringAction.toRingHom _ _ (X.res y))).trans (congrArg (· * _) (Matrix.ext fun i j => padicAbsGalois_smul_algebraMap _ _))
  change cx X σ _ * _ = _ at this
  change cx X σ y * (u.1 * P.1).map (X.res y • ·) = NormedSpace.exp (zC p l • (u.1 * Θ * u⁻¹.1)) * (u.1 * P.1)
  rw [q, ← mul_assoc _ u.1 P.1, f]
  rw [mul_assoc, ← this, ← mul_assoc, ← mul_assoc]
  congr 1
  exact (mu yT gT).trans ((congrArg _ (by group)).trans (mu gT (mul_mem (mul_mem (inv_mem gT) yT) gT)).symm)
theorem sub_one_mul_mul_mulVec_eq_zero (hp : p ≠ 2) (tr : Transcendental (Qb p) t) (fB : B.Finite) (tT : t ∈ T) {σ : _ → Matrix (Fin n) (Fin n) ℤ_[p]} (r : X.IsFixingGroupRep T σ) (u : X.IsUnramifiedAtPlaces T σ t (X.PP t Bᶜ)) (E : Matrix (Fin n) (Fin n) ℂ_[p])
    (e : ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), E * 1 = cx X σ g * E ∧ (1 - E) * cx X σ g = 1 * (1 - E)) {V Θ y g} (v : V ∈ X.PP t Bᶜ) (s1 : X.IsSenOperatorAt σ V Θ) (y0 : Θ *ᵥ y = 0) (m : g ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) : ((Θ - 1) * Θ * cx X σ g) *ᵥ y = 0 := by
  have pa := senTheory_first_statement_holds p X hp t B T n σ tr fB tT r u
  have rc := g_rc tr fB r u
  have r1 : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) fun _ => (1 : Matrix (Fin n) (Fin n) ℂ_[p]) := ⟨tr, fB, rc.2.2.1, rfl, by simp, fun ε o => ⟨T, r.1, fun s a => ⟨a, by simp [o.le]⟩⟩, fun V v s a b => ⟨(rc.2.2.2.2.2.2 V v s a b).1, rfl⟩⟩
  have z := fun V v => (fieldNaturality_holds p X hp t B _ n _ r1 V v).2.2 0 0 ⟨tr, fB, rc.2.2.1, by simp [← one_fin_two], by simp, fun ε o => ⟨T, r.1, fun s a => ⟨a, by simp [← one_fin_two, o.le]⟩⟩,
    fun V v s a b => ⟨(rc.2.2.2.2.2.2 V v s a b).1, by simp [← one_fin_two]⟩⟩ ⟨T, r.1, by simp⟩
  have k1 := fun V v => ((fieldNaturality_holds p X hp t B _ n _ r1 V v).1 _ n _ E rc ⟨T, r.1, fun g m => (e g m).1⟩).symm.trans (show _ = 0 by rw [z V v, smul_zero, mul_zero])
  have k2 := fun V v => ((fieldNaturality_holds p X hp t B _ n _ rc V v).1 _ n _ (1 - E) r1 ⟨T, r.1, fun g m => (e g m).2⟩).trans (show _ = 0 by rw [z V v, smul_zero, zero_mul])
  have k3 : ∀ V ∈ X.PP t Bᶜ, ∀ x, (1 - E) *ᵥ x = 0 → th X t (cx X σ) V *ᵥ x = 0 := fun V v x k => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at k
    rw [k, mulVec_mulVec, k1 V v, zero_mulVec]
  have k4 : ∀ V ∈ X.PP t Bᶜ, (1 - E) *ᵥ th X t (cx X σ) V *ᵥ y = 0 := fun V v => by rw [mulVec_mulVec, k2 V v, zero_mulVec]
  have k5 : ∀ V' ∈ X.PP t Bᶜ, ∀ T, X.IsSenOperatorAt σ V' T → (1 - E) *ᵥ T *ᵥ y = 0 := fun V' v' T k => by
    simpa only [zero_smul, zero_add, y0, mulVec_zero] using sen_quadratic_mulVec_eq_of_points hp tr fB tT r u 0 ((1 - E)) y (fun V v T β _ _ e => by
      rw [e, zero_smul, zero_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, k4 V v, smul_zero, add_zero]) v' v k s1
  have := sen_quadratic_mulVec_eq_of_points hp tr fB tT r u 1 (-1) y (fun V v T β _ k e => by
    have := congrArg (· *ᵥ y) (pa V v T k)
    simp only [add_mulVec, ← mulVec_mulVec, k3 V v _ (k5 V v T k), zero_add] at this
    simp only [e, one_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, neg_mulVec, one_mulVec, this, k3 V v _ (k5 V v T k), k3 V v _ (k4 V v), smul_zero, add_zero, smul_neg]
    abel) (smul_mem_PP_of_mem_Fx_insert_Cs (Fx_le_Fx_of_subset (Set.insert_subset (.inl tT) Set.subset_union_right) (inv_mem m)) v) v (sn_smul_conj_of_mem_Fx r s1 (inv_mem m)) s1
  have i : ∀ x, cx X σ g *ᵥ cx X σ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← rc.2.2.2.2.1 _ m _ (inv_mem m), mul_inv_cancel, rc.2.2.2.1, one_mulVec]
  have := congrArg (cx X σ g *ᵥ ·) this
  simpa only [← mulVec_mulVec, inv_inv, one_smul, y0, mulVec_zero, add_zero, mulVec_add, neg_mulVec, one_mulVec, mulVec_neg, i, sub_eq_add_neg, add_mulVec] using this
def haB {R : Type} [CommRing R] (a : R) (c : Fin n → R) (μ : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R := of (Fin.cons (Fin.cons a 0) fun i => Fin.cons (c i) (μ i))
theorem blockMatrix_mul {R : Type} [CommRing R] (a a' : R) (c c' : Fin n → R) (μ μ') : haB a c μ * haB a' c' μ' = haB (a * a') (a' • c + μ *ᵥ c') (μ * μ') := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [haB, mul_apply, Fin.sum_univ_succ, mulVec, dotProduct, mul_comm]
theorem blockMatrix_one {R : Type} [CommRing R] : haB (n := n) (1 : R) 0 1 = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [haB, one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
theorem blockMatrix_sub {R : Type} [CommRing R] (a a' : R) (c c' : Fin n → R) (μ μ') : haB a c μ - haB a' c' μ' = haB (a - a') (c - c') (μ - μ') := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [haB]
theorem blockMatrix_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) (c : Fin n → R) (μ) : (haB a c μ).map φ = haB (φ a) (φ ∘ c) (μ.map φ) := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [haB]
theorem homology_quotient_weights_zero_one (hp : p ≠ 2) (tr : Transcendental (Qb p) t) (fB : B.Finite) (tT : t ∈ T) {μ : _ → Matrix (Fin n) (Fin n) ℤ_[p]} (r : X.IsFixingGroupRep T μ) (f : X.Au → Fin n → ℤ_[p])
    (f1 : ∀ d ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), μ d = 1 ∧ (∀ d' ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), f (d * d') = f d + f d') ∧ ∀ g ∈ X.PointwiseFixingSubgroup T, f (g * d * g⁻¹) = μ g *ᵥ f d) (f2 : ∀ ε > 0, AutomorphismCondition X fun s => ∀ i, ‖f s i‖ ≤ ε)
    (u : ∀ V ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = V → s ∈ X.PointwiseFixingSubgroup T ∧ f s = 0) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (ν : H →* Matrix (Fin n) (Fin n) ℚ_[p]) (Θ : _), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous ν ∧ SurfaceGroupOuterActions.IsSenOperator ν Θ ∧
      (∀ d ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃), (Θ * Θ - Θ) *ᵥ (zC p ∘ f d) = 0) ∧ ∀ h : H, ∃ s ∈ X.PointwiseFixingSubgroup T, X.res s = h ∧ ν h = (μ s).map (↑) := by
  obtain ⟨z, hz⟩ := fB.infinite_compl.nonempty
  obtain ⟨V, v⟩ := PP_singleton_nonempty tr z
  replace v : V ∈ X.PP t Bᶜ := PP_mono (Set.singleton_subset_iff.2 hz) v
  have ev := fun S f => ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  have ge : ∀ {R g δ}, g ∈ X.PointwiseFixingSubgroup R → δ ∈ X.PointwiseFixingSubgroup R → X.res δ = X.res g → g * δ⁻¹ ∈ X.PointwiseFixingSubgroup (R ∪ X.ConstantField₃) := fun a b e => (Fx_union_eq_inf _ _).ge ⟨(X.PointwiseFixingSubgroup _).mul_mem a ((X.PointwiseFixingSubgroup _).inv_mem b), res_eq_one_iff_fixes_Cs.1 (by simp [e])⟩
  have dec : ∀ R : Set X.Ω, R.Finite → ∃ A ⊆ X.ConstantField₃, A.Finite ∧ ∀ g ∈ X.PointwiseFixingSubgroup A, ∃ δ ∈ X.PointwiseFixingSubgroup R, δ • V = V ∧ X.res δ = X.res g := fun R o => by
    obtain ⟨U, hU⟩ := ev R o
    obtain ⟨A, hA⟩ := exists_finset_fixing_mem_openSubgroup_padic U
    exact ⟨X.c '' A, Set.image_subset_range _ _, A.finite_toSet.image _, fun g m => hU _ (hA _ fun a k => X.c.injective ((c_res_eq_apply_c g a).trans (mem_Fx_iff_forall_apply_eq.1 m _ ⟨a, k, rfl⟩)))⟩
  obtain ⟨A, A1, A2, h⟩ := dec T r.1
  choose! δ d1 d2 d3 using h
  have l1 : X.PointwiseFixingSubgroup (T ∪ A) ≤ X.PointwiseFixingSubgroup T := Fx_le_Fx_of_subset Set.subset_union_left
  have l2 : X.PointwiseFixingSubgroup (T ∪ A) ≤ X.PointwiseFixingSubgroup A := Fx_le_Fx_of_subset Set.subset_union_right
  have eq : T ∪ A ∪ X.ConstantField₃ = T ∪ X.ConstantField₃ := by rw [Set.union_assoc, Set.union_eq_self_of_subset_left A1]
  have w : ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ A), ∀ x ∈ X.PointwiseFixingSubgroup T, x • V = V → X.res x = X.res g → f (g * (δ g)⁻¹) = f (g * x⁻¹) := fun g m x a b c => by
    have k := ge a (d1 g (l2 m)) ((d3 g (l2 m)).trans c.symm)
    rw [show g * (δ g)⁻¹ = g * x⁻¹ * (x * (δ g)⁻¹) by group, (f1 _ (ge (l1 m) a c)).2.1 _ k, (u V v _ (Fx_le_Fx_of_subset (Set.insert_subset (.inl tT) Set.subset_union_right) k)
      (by rw [mul_smul, inv_smul_eq_iff.2 (d2 g (l2 m)).symm, b])).2, add_zero]
  have f0 : f 1 = 0 := (u V v 1 (one_mem _) (one_smul _ _)).2
  let σ := fun g => haB 1 (f (g * (δ g)⁻¹)) (μ g)
  have s1 : ∀ g ∈ X.PointwiseFixingSubgroup (T ∪ A ∪ X.ConstantField₃), σ g = haB 1 (f g) 1 := fun g m => by
    simp only [σ, w g (Fx_le_Fx_of_subset Set.subset_union_left m) 1 (one_mem _) (one_smul _ _) (by rw [res_eq_one_iff_fixes_Cs.2 (Fx_le_Fx_of_subset Set.subset_union_right m), map_one]), (f1 g (eq ▸ m)).1, inv_one, mul_one]
  have r' : X.IsFixingGroupRep (T ∪ A) σ := ⟨r.1.union A2, by rw [s1 1 (one_mem _), f0, blockMatrix_one], fun g m g' m' => by
    have a := d1 g (l2 m)
    have k := ge (l1 m) a (d3 g (l2 m))
    have k' := ge (l1 m') (d1 g' (l2 m')) (d3 g' (l2 m'))
    have : μ g = μ (δ g) := by rw [← inv_mul_cancel_right g (δ g), r.2.2.1 _ (mul_mem (l1 m) (inv_mem a)) _ a, (f1 _ k).1, one_mul, inv_mul_cancel_right]
    simp only [σ, blockMatrix_mul, mul_one, one_smul, r.2.2.1 _ (l1 m) _ (l1 m')]
    rw [w _ (mul_mem m m') _ (mul_mem a (d1 g' (l2 m'))) (by rw [mul_smul, d2 g' (l2 m'), d2 g (l2 m)]) (by rw [map_mul, map_mul, d3 g (l2 m), d3 g' (l2 m')]),
      show g * g' * (δ g * δ g')⁻¹ = g * (δ g)⁻¹ * (δ g * (g' * (δ g')⁻¹) * (δ g)⁻¹) by group, (f1 _ k).2.1 _ (ge (mul_mem a (Fx_le_Fx_of_subset Set.subset_union_left k')) a (by simp [d3 g' (l2 m')])), (f1 _ k').2.2 _ a, ← this], fun ε o => by
    obtain ⟨R, R1, R2⟩ := r.2.2.2 ε o
    obtain ⟨S, S1, S2⟩ := f2 ε o
    obtain ⟨C, -, C2, C3⟩ := dec _ (r.1.union S1)
    refine ⟨T ∪ A ∪ R ∪ (S ∪ C), ((r.1.union A2).union R1).union (S1.union C2), fun g m i j => ?_⟩
    simp only [Fx_union_eq_inf (T ∪ A), Fx_union_eq_inf _ (S ∪ C), Fx_union_eq_inf S] at m
    obtain ⟨x, a, b, c⟩ := C3 g m.2.2
    rw [← blockMatrix_one, blockMatrix_sub, w g m.1.1 x (Fx_le_Fx_of_subset Set.subset_union_left a) b c]
    cases i using Fin.cases <;> cases j using Fin.cases
    exacts [by simp [haB, o.le], by simp [haB, o.le], by simpa [haB] using S2 _ (ge m.2.1 (Fx_le_Fx_of_subset Set.subset_union_right a) c) _, R2 g m.1.2 _ _]⟩
  have un : ∀ W ∈ X.PP t Bᶜ, ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) := fun W a s b c => (Fx_union_eq_inf _ _).ge ⟨(u W a s b c).1, Fx_le_Fx_of_subset (Set.subset_insert _ _) b⟩
  have u' : X.IsUnramifiedAtPlaces (T ∪ A) σ t (X.PP t Bᶜ) := fun W a s b c => ⟨Fx_le_Fx_of_subset Set.subset_union_left (eq ▸ un W a s b c), by rw [s1 s (eq ▸ un W a s b c), (u W a s b c).2, blockMatrix_one]⟩
  have u0 : X.IsUnramifiedAtPlaces T μ t (X.PP t Bᶜ) := fun W a s b c => ⟨(u W a s b c).1, (f1 s (un W a s b c)).1⟩
  obtain ⟨Θ, x, -⟩ := (wi_holds₂ p X hp n T μ t B r tr fB u0 V v).1
  obtain ⟨Ξ, sn, -⟩ := (wi_holds₂ p X hp _ _ σ t B r' tr fB u' V v).1
  obtain ⟨U, hU⟩ := ev _ r'.1
  have o : IsOpen (U.toSubgroup.comap (padicInertiaSubgroup p).subtype : Set (padicInertiaSubgroup p)) := U.isOpen.preimage continuous_subtype_val
  obtain ⟨ν, n1, n2, n3⟩ := exists_inertia_rep_at_point (H := U.toSubgroup.comap (padicInertiaSubgroup p).subtype) hp tT r u0 v x fun s m => (hU s m).imp fun _ k => ⟨l1 k.1, k.2⟩
  obtain ⟨τ, t1, t2, t3⟩ := exists_inertia_rep_at_point (H := U.toSubgroup.comap (padicInertiaSubgroup p).subtype) hp (.inl tT) r' u' v sn fun s m => hU s m
  refine ⟨_, ν, Θ, o, n1, n2, fun d m => ?_, fun h => (hU _ h.2).imp fun s k => ⟨l1 k.1, k.2.2, n3 h s (l1 k.1) k.2.1 k.2.2⟩⟩
  have e : ∀ h, τ h = haB 1 0 (ν h) := fun h => by
    obtain ⟨s, a, b, c⟩ := hU _ h.2
    rw [t3 h s a b c, n3 h s (l1 a) b c, RingHom.mapMatrix_apply, blockMatrix_map, w s a s (l1 a) b rfl, mul_inv_cancel, f0]; rfl
  have y0 := SurfaceGroupOuterActions.C.senEigenvectors_of_senTheoryOnInertia SurfaceGroupOuterActions.se_holds₂ p _ _ τ _ 0 (fun i => algebraMap _ _ ((Pi.single 0 1 : _ → ℚ_[p]) i)) hp o t1 t2 (.of_forall fun h => by
    simp only [show ∀ x, h.1 • algebraMap ℚ_[p] ℂ_[p] x = algebraMap ℚ_[p] ℂ_[p] x from padicAbsGalois_smul_algebraMap h.1.1, ← algebraMap_mulVec_eq_baseChange_mulVec₂, e, zpow_zero, map_one, one_smul]
    exact funext fun i => by cases i using Fin.cases <;> simp [haB])
  obtain ⟨N, nt, se⟩ := SurfaceGroupOuterActions.se_holds₂ p _ hp o
  let J : Matrix (Fin n) (Fin (n + 1)) ℚ_[p] := of fun i => Fin.cons 0 ((1 : Matrix _ _ ℚ_[p]) i)
  have k := (nt.2 _ _ τ ν t1 n1).1 J (by first | (intro h; rw [e]; ext i j; cases j using Fin.cases <;> simp [J, haB, mul_apply, Fin.sum_univ_succ, one_apply]) | (refine .of_forall fun h => ?_; rw [e]; ext i j; cases j using Fin.cases <;> simp [J, haB, mul_apply, Fin.sum_univ_succ, one_apply]))
  rw [← ((se _ τ t1).1 _).1 t2, ← ((se _ ν n1).1 _).1 n2] at k
  have := congrArg (bc J *ᵥ ·) (sub_one_mul_mul_mulVec_eq_zero hp tr fB (.inl tT) r' u' (haB 0 0 1) (fun g k => by rw [cx, s1 g k, blockMatrix_map, ← blockMatrix_one, blockMatrix_sub]; simp [blockMatrix_mul]) v sn (by simpa only [Int.cast_zero, zero_smul] using y0) (eq ▸ m))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_sub, k, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc Θ (bc J) Ξ, mulVec_zero] at this
  rw [← Matrix.sub_mul, ← Matrix.sub_mul, ← mulVec_mulVec, ← mulVec_mulVec] at this
  refine Eq.trans (congrArg _ (funext fun i => ?_)) this
  rw [cx, s1 d (eq ▸ m), blockMatrix_map]
  simp [J, bc, haB, mulVec, dotProduct, Fin.sum_univ_succ, one_apply, apply_ite]
end ProPGrothendieck.SO.G
