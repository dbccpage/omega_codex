import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Traces.Invariance

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module Polynomial
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply kernelConj_j_eq_conj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped TensorProduct Kronecker Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (O : OpenSubgroup X.F) (M : Subgroup X.E)
def cfF (S : Submodule ℚ_[p] (X.F → ℚ_[p])) : Prop := IsStableFunctionSpace₂ O S ∧ ∀ e ∈ M, ∀ y ∈ O, ∀ f ∈ S, f (KernelConj X.M e y) = f y
def cfG : Set (X.F → ℂ_[p]) := {f | ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ_[p] B) (_ : Module.Finite ℂ_[p] B) (m : ℕ) (ρ : X.F → Matrix (Fin m) (Fin m) B) (l : Dual ℂ_[p] B) (S : _),
  IsAdmissibleRepresentation₂ O ρ ∧ cfF O M S ∧ HasCoordinatesInSpan O S ρ ∧ f = (l ∘ₗ traceLinearMap _ _ _) ∘ ρ}
variable {O M}
theorem cfF_mul {S S'} (a : cfF O M S) (b : cfF O M S') : cfF O M (S * S') := ⟨stableFunctionSpace_mul a.1 b.1, fun e u y v _ m => Submodule.mul_induction_on (C := fun f => f (KernelConj X.M e y) = f y) m
  (fun f c h d => by rw [Pi.mul_apply, Pi.mul_apply, a.2 e u y v f c, b.2 e u y v h d]) fun _ _ c d => by rw [Pi.add_apply, Pi.add_apply, c, d]⟩
theorem openSubgroup_isOpenSubgroupRepresentation : cfG O M * cfG O M ⊆ cfG O M := by
  rintro _ ⟨_, ⟨B, _, _, _, m, ρ, l, S, r, s, i, rfl⟩, _, ⟨B', _, _, _, m', ρ', l', S', r', s', i', rfl⟩, rfl⟩
  have j := In_linearMap_comp (openSubgroup_im i i' (kroneckerTMulBilinear ℂ_[p] ℂ_[p])) (reindexAlgEquiv ℂ_[p] _ finProdFinEquiv).toLinearMap
  refine ⟨B ⊗[ℂ_[p]] B', _, _, inferInstance, _, _, LinearMap.mul' _ _ ∘ₗ TensorProduct.map l l', _, ⟨⟨inferInstance, _, (cfF_mul s s').1, j⟩, ?_, fun x u y v => ?_⟩, cfF_mul s s', j, funext fun y => ?_⟩
  · simp only [Function.comp_apply, kroneckerTMulBilinear_apply, r.2.1, r'.2.1, one_kroneckerTMul_one]
    exact map_one (reindexAlgEquiv ℂ_[p] _ finProdFinEquiv)
  · simp only [Function.comp_apply, kroneckerTMulBilinear_apply, r.2.2 x u y v, r'.2.2 x u y v, mul_kroneckerTMul_mul]
    exact map_mul (reindexAlgEquiv ℂ_[p] _ finProdFinEquiv) _ _
  · have : trace (reindexAlgEquiv ℂ_[p] _ finProdFinEquiv (ρ y ⊗ₖₜ[ℂ_[p]] ρ' y)) = trace (ρ y) ⊗ₜ trace (ρ' y) := (finProdFinEquiv.symm.sum_comp fun k => (ρ y ⊗ₖₜ[ℂ_[p]] ρ' y) k k).trans (trace_kroneckerTMul ..)
    exact (congrArg (LinearMap.mul' _ _ ∘ₗ TensorProduct.map l l') this).symm
theorem openSubgroup_profinite : Pf O.toSubgroup := haveI : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact; {}
theorem exists_functions_separating_characters (th : AdmissibleSpaceThickening) (o : p ≠ 2) : ∃ S, IsStableFunctionSpace₂ O S ∧ ∀ ψ : O.toSubgroup →* ℂ_[p], IsLocallyConstant ψ → (∃ N, ∀ x, ψ x ^ p ^ N = 1) ∧ ∀ x y : O.toSubgroup, (∀ f ∈ S, f x = f y) → ψ x = ψ y := by
  classical
  have := openSubgroup_profinite (O := O)
  obtain ⟨_, _, ⟨T⟩, -⟩ := openSubgroupIsSurfaceGroup_holds₃ p g n X O o
  obtain ⟨S, a, b, -⟩ := th p g n X O o _ (rationalParts_spec_of_isLocallyConstant (ψ := 1) (.const 1)).1
  refine ⟨S, a, fun ψ lc => (locallyConstant_character_factors_padic_homs (G := O.toSubgroup) T ψ lc).imp_right fun h x y k => h x y fun l => ?_⟩
  let f : X.F → ℚ_[p] := fun y => if h : y ∈ O then (l ⟨y, h⟩).toAdd else 0
  have f1 : ∀ y : O.toSubgroup, f y = (l y).toAdd := fun y => dif_pos y.2
  refine toAdd.injective (Subtype.ext ((f1 x).symm.trans ((k f ((b f).2 ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y h => dif_neg h, fun u v w => ?_⟩)).trans (f1 y))))
  · by_cases h : y ∈ O
    · exact ((continuousOn_iff_continuous_domRestrict (f := f) (s := (O : Set X.F))).2 ((continuous_subtype_val.comp (continuous_toAdd.comp l.continuous)).congr fun y => (f1 y).symm)).continuousAt (O.isOpen.mem_nhds h)
    · exact (continuousAt_const (y := 0)).congr ((O.isClosed.isOpen_compl.eventually_mem h).mono fun z e => (show f z = 0 from dif_neg e).symm)
  obtain ⟨μ, e⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  obtain ⟨w1, w2⟩ := w _ (mem_rationalParts_iff_exists_dual.2 ⟨μ, rfl⟩)
  have i1 : ∀ y : O, cfE O (1 : O.toSubgroup →* ℂ_[p]) y = 1 := fun y => extendByZero_apply_of_mem _ y.2
  have l1 : ∀ x y : O, f (x * y) = f x + f y := fun x y => (f1 (x * y)).trans (by rw [f1 x, f1 y, ← PadicInt.coe_add, ← toAdd_mul, ← map_mul])
  simp only [Function.comp_apply, i1, e, mul_one, Finsupp.sum] at w1 w2
  simp only [Finsupp.sum, l1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, w2, mul_zero, zero_mul, zero_add]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, w1, zero_mul]
variable (k3 : K3) (k4 : K4) (o : p ≠ 2) (z : IsSemisimplePoint ζ)
include k4 o z
theorem openSubgroup_gt {f} (h : f ∈ cfG O M) : IsAdmissibleFunction O f ∧ cfT ζ _ f ∈ cfG O M := by
  obtain ⟨B, _, _, _, m, ρ, l, S, r, s, i, rfl⟩ := h
  exact ⟨Am_linearMap_comp r.1 _, B, _, _, ‹_›, m, _, l, S, Rh_cfT k4 o z r, s, cfI_le_comap_cfT k4 o z s.1 i, cfT_linearMap_comp ..⟩
include k3
theorem openSubgroup_key (kc : CommutesWithCommutatorsOnCohomology) (mz : NoInvariantMeasure) {D} (gm : X.IsGeometricSubgroup D) (iv : CommutesModuloSubgroup ζ D X.M.j.toMonoidHom.range) (le : M ≤ D) (sb : ∀ e y, KernelConj X.M e y ∈ O ↔ y ∈ O)
    (fx : ∀ ψ : O.toSubgroup →* ℂ_[p], IsLocallyConstant ψ → (∃ N, ∀ x, ψ x ^ p ^ N = 1) ∧ ∀ e ∈ M, ∀ y ∈ O, cfE O ψ (KernelConj X.M e y) = cfE O ψ y) {x} (hx : x ∈ O) {l : X.F → ℤ_[p]} (ho : IsZeroExtendedHom O.toSubgroup l) (lx : l x = 1)
    {u} (hu : u ∈ ⁅M, M⁆) {R : (X.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (r1 : ∀ f b, IsAdmissibleFunction O f → (∀ y ∈ O, ‖f y‖ ≤ b) → ‖R f‖ ≤ b) (r2 : ∀ (B : Type) [CommRing B] [Algebra ℂ_[p] B] m (ρ : X.F → Matrix (Fin m) (Fin m) B), IsAdmissibleRepresentation₂ O ρ →
      IsUnit (ρ x - 1) → (∀ y ∈ O, ρ (KernelConj X.M u y) = ρ y) → ∃ t, IsTraceOnCohomology O ρ (KernelConj X.M u) t ∧ ∀ l : Dual ℂ_[p] B, R (l ∘ trace ∘ ρ) = l t) {f} (h : f ∈ cfG O M) :
    ∀ ψ : O.toSubgroup →* ℂ_[p], IsLocallyConstant ψ → R ((cfT ζ _ f - f) * cfE O ψ) = 0 := by
  have := openSubgroup_profinite (O := O)
  have am : IsAdmissibleFunction O (cfT ζ _ f - f) := (cfA O ℂ_[p] k3 o).sub_mem (Am_cfT k4 o z (openSubgroup_gt k4 o z h).1) (openSubgroup_gt k4 o z h).1
  obtain ⟨b, hb⟩ := O.isClosed.isCompact.exists_bound_of_continuousOn (((k3 p g n X O o _ ℂ_[p] ℂ_[p] _ 0).2 am).2.2.2.1 .id)
  obtain ⟨B, _, _, _, m, ρ, μ, S, r, s, i, rfl⟩ := h
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_eq_zero_of_constant_mem_mul_cfL s.1 ⟨x, hx⟩).and ((eventually_isUnit_rootOfUnity_smul_sub_one (K := ℂ_[p]) p (ρ x)).and (eventually_isUnit_rootOfUnity_smul_sub_one (K := ℂ_[p]) p (cfT ζ _ ρ x))))
  have uM : u ∈ M := Subgroup.commutator_le.2 (fun _ a _ b => mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)) hu
  refine mz p O.toSubgroup ⟨x, hx⟩ (.mk' (fun y => ofAdd (l y)) fun x y => ho.2.2 _ x.2 _ y.2) a b (R ∘ₗ .mulLeft _ _ ∘ₗ cfE O) (continuous_ofAdd.comp (ho.1.comp continuous_subtype_val)) (congrArg ofAdd lx)
    (fun w lc h => r1 _ _ (isAdmissibleFunction_bilinear k3 o am (isAdmissibleFunction_of_isLocallyConstant k3 o ((cfE_isLocallyConstant_and_eventually_invariant lc).1.comp_continuous continuous_subtype_val)) (.mul _ _)) fun y k => (norm_mul ..).trans_le
      ((mul_le_of_le_one_right (norm_nonneg _) (extendByZero_apply_of_mem w k ▸ h _)).trans (hb y k))) fun ψ lc h => ?_
  obtain ⟨⟨N, hN⟩, f1⟩ := fx ψ lc
  obtain ⟨k, k1, k2, k0⟩ : ∃ k, a ≤ k ∧ ψ ⟨x, hx⟩ ^ p ^ (k + 1) = 1 ∧ ψ ⟨x, hx⟩ ^ p ^ k ≠ 1 := by
    by_contra! c
    refine h (Nat.decreasingInduction' (P := fun k => ψ ⟨x, hx⟩ ^ p ^ k = 1) (fun k _ => c k) (Nat.le_add_left a N) ?_)
    rw [pow_add, pow_mul, hN, one_pow]
  obtain ⟨h1, h2, h3⟩ := ha k k1
  have s' : cfF O M (S * cfL ψ) := cfF_mul s ⟨(rationalParts_spec_of_isLocallyConstant lc).1, fun e v y w f m => (mem_rationalParts_iff_exists_dual.1 m).elim fun l k => k ▸ congrArg l (f1 e v y w)⟩
  have i' : HasCoordinatesInSpan O (S * cfL ψ) fun y => cfE O ψ y • ρ y := openSubgroup_im i (rationalParts_spec_of_isLocallyConstant lc).2 (LinearMap.lsmul _ _).flip
  have r' : IsAdmissibleRepresentation₂ O fun y => cfE O ψ y • ρ y := ⟨⟨inferInstance, _, s'.1, i'⟩, by beta_reduce; rw [extendByZero_apply_of_mem _ O.toSubgroup.one_mem, r.2.1]; exact (congrArg (· • _) (map_one ψ)).trans (one_smul ..),
    fun x v y w => by beta_reduce; rw [show cfE O ψ (x * y) = _ from (extendByZero_character_mul ψ ⟨x, v⟩ y).1, r.2.2 x v y w, extendByZero_apply_of_mem _ v, smul_mul_smul_comm]⟩
  have t : cfT ζ _ (fun y => cfE O ψ y • ρ y) = fun y => cfE O ψ y • cfT ζ _ ρ y := _root_.funext fun y => by
    rw [vectorTransform_apply, vectorTransform_apply, ← map_smul]; exact cfZ_congr_eventuallyEq z ((cfE_isLocallyConstant_and_eventually_invariant lc).2.mono fun e k => congrArg (· • ρ (KernelConj X.M e y)) (k y))
  have j := fun y w => eq_of_forall_function_eq_on (cfI_le_comap_cfT k4 o z s'.1 i') ((sb u y).2 w) w (s'.2 u uM y w)
  obtain ⟨t₁, a1, a2⟩ := r2 B m _ r' (by rw [extendByZero_apply_of_mem ψ hx]; exact h2 _ k2 k0) fun y w => eq_of_forall_function_eq_on i' ((sb u y).2 w) w (s'.2 u uM y w)
  obtain ⟨t₂, b1, b2⟩ := r2 B m _ (Rh_cfT k4 o z r') (by rw [t]; beta_reduce; rw [extendByZero_apply_of_mem ψ hx]; exact h3 _ k2 k0) j
  obtain rfl := traceOnCohomology_eq_of_vectorTransform k3 k4 o z r'.1 (sb u) j (fun c hc => kc p g n X O o ζ _ z D M _ _ _ c _ _ gm iv le s'.1 (fun e v y w => ⟨(sb e y).2 w, s'.2 e v y w⟩)
    ⟨Am_linearMap_comp r'.1 (cfM p B m), (congrArg (cfM p B m) r'.2.1).trans (LinearMap.ext fun _ => by simp [cfM]), fun x v y w => (congrArg (cfM p B m) (r'.2.2 x v y w)).trans (LinearMap.ext fun _ => by simp [cfM, smul_mulVec])⟩ (In_linearMap_comp i' (cfM p B m))
    (fun l y _ => (congrArg l (congrFun (cfT_linearMap_comp ζ (cfM p B m) _) y).symm).trans (dual_apply_vectorFunctional ..)) (h1 ψ lc k2 k0) hc (isTransform_vectorTransform ζ c) u hu (isTransform_vectorTransform ζ _)) a1 b1
  refine Eq.trans (congrArg R (funext fun y => ?_)) ((map_sub ..).trans (sub_eq_zero.2 ((b2 μ).trans (a2 μ).symm)))
  rw [t, cfT_linearMap_comp]
  simp [sub_mul, mul_comm]
omit k3 k4 o z
set_option maxHeartbeats 800000 in
theorem tracesFixedStatement_of_steps (k3 : K3) (k4 : K4) (th : AdmissibleSpaceThickening) (tm : TM) (kc : CommutesWithCommutatorsOnCohomology) (mz : NoInvariantMeasure) (sm : PolynomialMomentStatement) (za : AdmissibleFirstOrderConstant) : TracesFixedStatement := by
  intro p hp g n X _ o ζ _ _ _ z D gm gc iv O₀ B _ _ m ρ r
  rcases m with _ | m
  · exact ⟨O₀, le_rfl, fun l y _ => by rw [show l ∘ trace ∘ ρ = 0 from funext fun _ => by simp]; simp⟩
  obtain ⟨fd, S₀, s₀, i₀⟩ := r.1
  have : Module.Finite ℂ_[p] B := .of_surjective (entryLinearMap ℂ_[p] B (0 : Fin (m + 1)) (0 : Fin (m + 1))) fun b => ⟨of fun _ _ => b, rfl⟩
  obtain ⟨V, v, za⟩ := za p g n X O₀ o S₀ s₀
  obtain ⟨O₁, le, ⟨op, sb⟩, ip⟩ := gc V
  obtain ⟨O, rfl⟩ : ∃ O : OpenSubgroup X.F, O.toSubgroup = O₁ := ⟨⟨O₁, op⟩, rfl⟩
  replace sb : ∀ e y, KernelConj X.M e y ∈ O ↔ y ∈ O := fun e y => ⟨fun h => by simpa using sb e⁻¹ _ h, sb e y⟩
  have lo : O ≤ O₀ := le.trans v
  have := openSubgroup_profinite (O := O)
  refine ⟨O, lo, fun μ y hy => by_contra fun ne => ?_⟩
  obtain ⟨-, S, s, i⟩ := ((k3 p g n X O₀ o _ ℂ_[p] ℂ_[p] _ 0).2 r.1).1 O lo
  obtain ⟨S', s', fx⟩ := exists_functions_separating_characters (O := O) th o
  have := s.1
  have := s'.1
  obtain ⟨d, U, τ, t1, t2⟩ := exists_continuous_matrix_rep_ker_fixes (KernelConj X.M) (fun _ => continuous_kernelConj_apply _ continuous_id continuous_const) (S ⊔ S') (fun f h => by
    obtain ⟨a, b, c, e, rfl⟩ := Submodule.mem_sup.1 h
    exact (s.2.1 a b).1.add (s'.2.1 c e).1) ((s.2.2.and s'.2.2).mono fun x k f h => by
      obtain ⟨a, b, c, e, rfl⟩ := Submodule.mem_sup.1 h
      exact Submodule.add_mem_sup (k.1 a b) (k.2 c e))
  obtain ⟨M, hM⟩ : ∃ M, M = D ⊓ τ.ker.map U.toSubgroup.subtype := ⟨_, rfl⟩
  replace t2 : ∀ e ∈ M, ∀ f ∈ S ⊔ S', ∀ x, f (KernelConj X.M e x) = f x := by
    rw [hM]
    rintro _ ⟨-, e, h, rfl⟩
    exact t2 e h
  have f0 : _ ∈ cfG O M := ⟨B, _, _, ‹_›, _, ρ, μ, S, ⟨⟨fd, S, s, i⟩, r.2.1, fun x a y b => r.2.2 x (lo a) y (lo b)⟩, ⟨s, fun e a y _ f b => t2 e a f (Submodule.mem_sup_left b) y⟩, i, rfl⟩
  obtain ⟨P, p1, -, p2⟩ := exists_separable_aeval_cfT_mem_cfN k4 o z (openSubgroup_gt k4 o z f0).1
  obtain ⟨β, b1, f, ⟨f1, f2⟩, f3, f4⟩ := exists_eigenvector_mod_ne_one _ (A := Submodule.span _ (cfG O M) ⊓ cfI O₀ _ S₀) (cfN_le_comap_cfT z) (fun f h => ⟨(Submodule.span_le (p := (Submodule.span _ (cfG O M)).comap (cfT ζ _))).2
    (fun f h => Submodule.mem_comap.2 (Submodule.subset_span (openSubgroup_gt k4 o z h).2)) h.1, cfI_le_comap_cfT k4 o z s₀ h.2⟩)
    p1 ⟨Submodule.subset_span f0, In_linearMap_comp i₀ _⟩ p2 fun h => ne ((sub_eq_zero.1 (h y hy)).symm.trans (dual_apply_vectorFunctional ζ .id _))
  have am : Submodule.span _ (cfG O M) ≤ cfA O ℂ_[p] k3 o := Submodule.span_le.2 fun f h => (openSubgroup_gt k4 o z h).1
  have pw : ∀ j, f ^ (j + 1) ∈ Submodule.span ℂ_[p] (cfG O M) ∧ ∀ y ∈ O, cfT ζ _ (f ^ (j + 1)) y = β ^ (j + 1) * f y ^ (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨by rwa [zero_add, pow_one], fun y h => by simpa [sub_eq_zero] using f4 y h⟩
    | succ j ih =>
      rw [pow_succ f]
      refine ⟨((Submodule.span_mul_span ..).trans_le (Submodule.span_mono openSubgroup_isOpenSubgroupRepresentation)) (Submodule.mul_mem_mul ih.1 f1), fun y h => (vectorFunctional_bilinear_eq_vectorTransform k4 o z (am ih.1) (am f1) (.mul _ _) h h).trans ?_⟩
      rw [ih.2 y h, show cfT ζ _ f y = β * f y from sub_eq_zero.1 (f4 y h), LinearMap.mul_apply']
      ring
  obtain ⟨q, q1, k, q2, q3⟩ := za O le ⟨fun y h x => by simpa [kernelConj_j_eq_conj] using (sb (X.M.j x) y).2 h⟩ f f2 (by_contra fun c => f3 fun y h => by_contra fun e => c ⟨y, h, e⟩)
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_character_combination_vanishing_on (p := p) k (⟨q, q1⟩ : O.toSubgroup) (K := ((fun y => f y / f q) ⁻¹' Metric.closedBall 1 (p : ℝ)⁻¹)ᶜ) (((IsUltrametricDist.isOpen_closedBall _
    (inv_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero))).preimage ((((k3 p g n X O o _ ℂ_[p] ℂ_[p] _ 0).2 (am f1)).2.2.2.1 .id).domRestrict.div_const _)).isClosed_compl) fun y h => by
      obtain ⟨l, h⟩ := not_forall.1 (mt (q3 y y.2) (mt mem_closedBall_iff_norm.2 h))
      obtain ⟨l1, l2⟩ := Classical.not_imp.1 h
      obtain ⟨φ, φ1, φ2⟩ := exists_injective_zmod_character_range_roots_of_unity (p := p) k
      exact ⟨φ.comp (.mk' (fun y => ofAdd (l y)) fun x y => l1.2.2 _ x.2 _ y.2), ⟨(((IsLocallyConstant.iff_continuous _).2 l1.1).comp_continuous continuous_subtype_val).comp fun t => φ (ofAdd t),
        MonoidHom.ext fun y => (φ2 _).2 ⟨_, rfl⟩⟩, fun e => l2 (φ1 e).symm⟩
  obtain ⟨I, i1, c, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 w1
  obtain ⟨u, hu, v, χ, l, A, v1, c1, c2, c3, c4⟩ := ip d U τ I (↑) c k M t1 hM Subtype.val_injective (fun j => (i1 j.2).imp_left (·.continuous)) (by rintro rfl; simp at w2)
  have lc : IsLocallyConstant χ := fun t => by
    obtain ⟨φ, -, φ2⟩ := exists_injective_zmod_character_range_roots_of_unity (p := p) l
    have : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    convert (((Set.finite_range φ).sdiff (t := t)).isClosed.preimage c1).isOpen_compl using 1
    ext y; simp [-Set.mem_range, (φ2 (χ y)).1 (DFunLike.congr_fun c2 y)]
  have lc' : ∀ j : I, IsLocallyConstant (χ * j.1) := fun j => lc.mul (i1 j.2).1
  obtain ⟨x, hx, ⟨ν, n1, n2⟩, tm⟩ := tm p g n X O o
  obtain ⟨R, r1, r2, r3⟩ := tm u (sb u)
  have key := fun f => openSubgroup_key (f := f) k3 k4 o z kc mz gm iv (hM ▸ inf_le_left) sb (fun ψ a => (fx ψ a).imp_right fun h e b y c => by
    rw [extendByZero_apply_of_mem _ c, extendByZero_apply_of_mem _ ((sb e y).2 c)]; exact h _ _ fun f k => t2 e b f (Submodule.mem_sup_right k) y) hx n1 n2 hu r1 r2
  have ap : ∀ P : ℂ_[p][X], IsAdmissibleFunction O (aeval ((f q)⁻¹ • f) P) := fun P => (Algebra.adjoin_le (S := (cfA O ℂ_[p] k3 o).toSubalgebra (isAdmissibleFunction_of_isLocallyConstant k3 o (.const 1)) fun _ _ a b => isAdmissibleFunction_bilinear k3 o a b (.mul _ _))
    (Set.singleton_subset_iff.2 ((cfA O ℂ_[p] k3 o).smul_mem _ (am f1)))) (aeval_mem_adjoin_singleton _ _)
  have sw : ∀ h : X.F → ℂ_[p], R (h * cfE O (⇑χ * ∑ j : I, c j • ⇑j.1)) = ∑ j, c j * R (h * cfE O ⇑(χ * j.1)) := fun h => by
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]; rfl
  have := sm p {y : O.toSubgroup // ‖f y / f q - 1‖ ≤ (p : ℝ)⁻¹} (fun y => f y / f q) β (R ∘ₗ .mulRight _ (cfE O (⇑χ * ∑ j : I, c j • ⇑j.1)) ∘ₗ (aeval ((f q)⁻¹ • f)).toLinearMap) o b1 (·.2)
    (fun P b b0 h => r1 _ _ (isAdmissibleFunction_bilinear k3 o (ap P) (d := cfE O _) (by
      rw [Finset.mul_sum, map_sum]
      exact (cfA O ℂ_[p] k3 o).sum_mem fun j _ => by
        rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ _ (isAdmissibleFunction_of_isLocallyConstant k3 o ((cfE_isLocallyConstant_and_eventually_invariant (lc' j)).1.comp_continuous continuous_subtype_val))) (.mul _ _)) fun y k => (norm_mul ..).trans_le (by
      rw [extendByZero_apply_of_mem _ k, Pi.mul_apply, norm_mul, norm_eq_one_of_pow_eq_one₄ c2, one_mul]
      by_cases e : ‖f y / f q - 1‖ ≤ (p : ℝ)⁻¹
      · refine (mul_le_of_le_one_right (norm_nonneg _) (w3 _)).trans (le_of_eq_of_le (congrArg _ ?_) (h ⟨⟨y, k⟩, e⟩))
        exact (aeval_algHom_apply (Pi.evalAlgHom ℂ_[p] _ y) ..).symm.trans (by simp [div_eq_inv_mul])
      · rwa [w4 ⟨y, k⟩ (mt mem_closedBall_iff_norm.1 e), norm_zero, mul_zero])) fun j h => by
      rcases j with _ | j
      · simp at h
      refine (sw _).trans (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
      have := (Submodule.span_le (p := LinearMap.ker (R ∘ₗ .mulRight _ (cfE O ⇑(χ * a.1)) ∘ₗ (cfT ζ ℂ_[p] - 1 : End ℂ_[p] _)))).2 (fun f k => by
        simpa only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sub_apply, End.one_apply] using key f k _ (lc' a)) (pw j).1
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sub_apply, End.one_apply] at this
      replace this : R ((β ^ (j + 1) - 1) • (f ^ (j + 1) * cfE O ⇑(χ * a.1))) = 0 := Eq.trans (congrArg R (funext fun y => by
        by_cases e : y ∈ O
        · simp [(pw j).2 y e]; ring
        · simp [extendByZero_apply_of_not_mem _ e])) this
      rw [AlgHom.toLinearMap_apply, map_pow, aeval_X, _root_.smul_pow, smul_mul_assoc, map_smul, (smul_eq_zero_iff_right (sub_ne_zero.2 h)).1 ((map_smul ..).symm.trans this), smul_zero]
  refine c4 (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((sw _).symm.trans this))
  rw [AlgHom.toLinearMap_apply, map_one, one_mul, r3 _ _ v (A j) (lc' j) (c3 j).1 (fun y => ⟨extendByZero_apply_of_mem _ y.2, (v1 y).2 _ (lc' j).continuous, (v1 y).1⟩) (c3 j).2]
end ProPGrothendieck.IR.J2
