import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.OperatorMatrixPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.TriangularForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.Part01

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime]
theorem sa_one {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (l c : K →* ℂ_[p]) (cl : Continuous l) (cc : Continuous c) (h : ∀ t, ∃ (n : ℕ) (m : ℤ), l t ^ n = c t ^ m ∧ m ≠ 0) (s : K)
    (hs : ∀ (n : ℕ) (m : ℤ), l s ^ n = c s ^ m → m = n) : ∀ᶠ t in 𝓝 1, l t = c t := by
  have c0 : ∀ t, c t ≠ 0 := fun t => ((Group.isUnit t).map c).ne_zero
  let A := fun z : ℕ × {m : ℤ // m ≠ 0} => ((powMonoidHom z.1).comp l).eqLocus ⟨⟨(c · ^ z.2.1), by simp⟩, fun _ _ => by simp [mul_zpow]⟩
  obtain ⟨⟨n, m, m0⟩, t, o⟩ := nonempty_interior_of_iUnion_of_closed (f := fun z => (A z : Set K)) (fun z => isClosed_eq (cl.pow _) (cc.zpow₀ _ fun t => .inl (c0 t))) (Set.eq_univ_of_forall fun t =>
    let ⟨n, m, a, b⟩ := h t; Set.mem_iUnion.2 ⟨(n, ⟨m, b⟩), a⟩)
  replace o := (A _).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 o)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨N, N0, -, a⟩ := (A (n, ⟨m, m0⟩)).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite s
  obtain rfl : m = n := mul_left_cancel₀ (Nat.cast_ne_zero.2 N0.ne') ((hs (N * n) (N * m) (by rw [pow_mul, _root_.zpow_mul, zpow_natCast, ← map_pow l s, ← map_pow c s]; exact a)).trans (Nat.cast_mul ..))
  filter_upwards [o.mem_nhds (one_mem _), (show Continuous fun t => ∑ i ∈ Finset.range n, l t ^ i * c t ^ (n - 1 - i) by fun_prop).continuousAt.eventually_ne (x := 1) (y := 0) (by simpa using m0)] with t a b
  exact sub_eq_zero.1 ((mul_eq_zero.1 (((Commute.all _ _).geom_sum₂_mul n).trans (sub_eq_zero.2 (Eq.trans a (zpow_natCast ..))))).resolve_left b)
theorem sa_chi {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D χ} (sw : IsCyclotomicWeightSubgroup (Z := Z) D χ) (e) : hasPrimePowerDerivative p (zC p (χ e) ^ p ^ ·) 1 (lm p (zC p (χ e))) := by
  let ρ : Z.E →* Matrix (Fin 1) (Fin 1) ℚ_[p] := ((scalar (Fin 1)).comp PadicInt.Coe.ringHom).toMonoidHom.comp ((Units.coeHom _).comp χ)
  have := (hasPrimePowerDerivative_padicComplexMatrixRep_pow (ρ := ρ) (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp sw.2.2.2.2.1))) (fun e m => by
    have : ((χ e : ℤ_[p]ˣ) : ℤ_[p]) = 1 := multiplier_unique_of_form_scaling (sw.2.2.2.2.2.1 e).2 fun l l' _ _ => by rw [show Z.κ e = 1 from m, one_mul]; rfl
    exact (congrArg ((scalar (Fin 1)).comp PadicInt.Coe.ringHom) this).trans (map_one _)) (sw.2.2.2.2.2.1 e).1).lin (entryLinearMap ℂ_[p] _ 0 0) (LinearMap.continuous_of_finiteDimensional _)
  have t : hasPrimePowerDerivative p (zC p (χ e) ^ p ^ ·) 1 _ := this.congr fun j => by
    simp only [← map_pow, ← Units.val_pow_eq_pow_val]; rfl
  exact t.lm ▸ t
theorem sa_th {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D χ} (sw : IsCyclotomicWeightSubgroup (Z := Z) D χ) {m} {μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]} (am : IsOuterHomologyQuotient D μ) (k0 : Z.κ.ker ≤ μ.ker) (P : OpenNormalSubgroup Z.E) {c : Z.E →* ℂ_[p]} (hc : ∀ e, c e = zC p (χ e))
    (nz : ∀ t α, (padicComplexMatrixRep μ t).charpoly.IsRoot α → ∃ (n : ℕ) (m : ℤ), α ^ n = c t ^ m ∧ m ≠ 0) (cu : ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (padicComplexMatrixRep μ e - 1)) : ∀ᶠ e in 𝓝 1, IsNilpotent (μ e - ((χ e : ℤ_[p]) : ℚ_[p]) • 1) := by
  have := P.isNormal'
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have N0 := P.toSubgroup.index_ne_zero_of_finite
  have sm := fun e => (sw.2.2.2.2.2.1 e).1
  obtain ⟨s, ψ, ψ1, hψ⟩ := sw.2.2.2.2.2.2.2 (fun _ => m) (fun _ => μ) P.toOpenSubgroup fun _ => ⟨am, fun e u => isNilpotent_bc_sub_one_iff.1 (cu e u)⟩
  obtain ⟨g, tr⟩ := exists_conj_blockTriangular_of_commutator ((padicComplexMatrixRep μ).comp P.toSubgroup.subtype) fun e u => cu _ ((Subgroup.map_subtype_commutator _).le ⟨e, u, rfl⟩)
  have : CompactSpace P.toSubgroup := isCompact_iff_compactSpace.1 P.isClosed.isCompact
  obtain ⟨Φ, rt, tr⟩ : ∃ Φ : Matrix (Fin m) (Fin m) ℂ_[p] →ₐ[ℂ_[p]] Matrix (Fin m) (Fin m) ℂ_[p], (∀ A, (Φ A).BlockTriangular id → A.charpoly = ∏ j, (.X - .C (Φ A j j))) ∧ ∀ e ∈ P, (Φ (padicComplexMatrixRep μ e)).BlockTriangular id :=
    ⟨.ofLinearMap (LinearMap.mulRight _ g.1 ∘ₗ LinearMap.mulLeft _ g⁻¹.1) (by simp) fun a b => show g⁻¹.1 * (a * b) * g.1 = g⁻¹.1 * a * g.1 * (g⁻¹.1 * b * g.1) by simp only [mul_assoc, Units.mul_inv_cancel_left],
      fun A a => Eq.trans (by rw [← charpoly_units_conj g⁻¹ A, ← coe_units_inv, inv_inv]; rfl) (charpoly_of_upperTriangular _ a), fun e u => tr ⟨e, u⟩⟩
  have r1 : ∀ A, (Φ A).BlockTriangular id → ∀ j, A.charpoly.IsRoot (Φ A j j) := fun A a j => by rw [rt A a, Polynomial.isRoot_prod]; exact ⟨j, Finset.mem_univ _, by simp⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin m → P.toSubgroup →* ℂ_[p], ∀ j t, l j t = Φ (padicComplexMatrixRep μ t) j j := ⟨fun j => ⟨⟨fun t => Φ (padicComplexMatrixRep μ t) j j, by simp⟩, fun x y => by
    simp only [Subgroup.coe_mul, map_mul, mul_apply]
    exact Finset.sum_eq_single j (fun k _ e => e.lt_or_gt.elim (fun e => mul_eq_zero_of_left (tr x x.2 e) _) fun e => mul_eq_zero_of_right _ (tr y y.2 e)) (by simp)⟩, fun _ _ => rfl⟩
  have cr : Continuous (padicComplexMatrixRep μ) := am.1.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])
  have s0 := P.toSubgroup.pow_index_mem s
  generalize P.toSubgroup.index = N at N0 s0
  have x : ∀ j k, hasPrimePowerDerivative p (fun t => Φ (padicComplexMatrixRep μ ((s ^ N) ^ p ^ t)) j k) ((1 : Matrix _ _ ℂ_[p]) j k) (N • Φ (lm p (padicComplexMatrixRep μ s)) j k) := fun j k => by
    simpa using ((hasPrimePowerDerivative_padicComplexMatrixRep_pow am.1 k0 (sm s)).pw N).lin (entryLinearMap ℂ_[p] _ j k ∘ₗ Φ.toLinearMap) (LinearMap.continuous_of_finiteDimensional _)
  rw [baseChange_eq_padicComplexMatrixRep] at hψ
  generalize lm p (padicComplexMatrixRep μ s) = L at x hψ
  have y : (Φ L).BlockTriangular id := fun j k e => (smul_eq_zero_iff_right N0).1 ((x j k).mem ⊥ isClosed_singleton fun t => sub_eq_zero.2 ((tr _ (pow_mem s0 _) e).trans (one_apply_ne' e.ne).symm))
  have z := eventually_all.2 fun j => sa_one (l j) (c.comp (Subgroup.subtype _)) (((Φ.toLinearMap.continuous_of_finiteDimensional.comp (cr.comp continuous_subtype_val)).matrix_elem j j).congr fun t => (hl j t).symm)
    (((SurfaceActionWeightCriterion.continuous_zC.comp ((Units.continuous_val (M := ℤ_[p])).comp sw.2.2.2.2.1)).congr fun e => (hc e).symm).comp continuous_subtype_val) (fun t => nz _ _ (hl j t ▸ r1 _ (tr t t.2) j)) ⟨_, s0⟩ (by
    have w : ∀ (n : ℕ) (m : ℤ), l j ⟨_, s0⟩ ^ n = c (s ^ N) ^ m → n * ψ (Φ L j j) = m := fun n m e => by
      rw [map_pow, hc] at e
      have := congrArg ψ (smul_eq_zsmul_of_pow_eq_zpow ((x j j).congr fun t => by beta_reduce; rw [← map_pow (l j), hl, one_apply_eq]; rfl) ((sa_chi sw s).pw N) (pow_ne_zero _ ((χ s).isUnit.map _).ne_zero) e)
      rw [map_nsmul, map_zsmul, Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul, ψ1, smul_comm, smul_comm m] at this
      simpa [N0] using this
    obtain ⟨n, m, a, b⟩ := nz _ _ (r1 _ (tr _ s0) j)
    have := (hψ 0 _ ((Polynomial.mem_roots (charpoly_monic _).ne_zero).2 (r1 _ y j))).resolve_left fun z => b (by have := w n m (by rwa [hl]); rw [z, mul_zero] at this; exact_mod_cast this.symm)
    exact fun n m a => by have v := w n m a; rw [this, mul_one] at v; exact_mod_cast v.symm)
  refine mem_of_superset (P.isOpen.isOpenMap_subtype_val.image_mem_nhds z) ?_
  rintro _ ⟨t, a, rfl⟩
  refine ⟨m, map_injective (algebraMap _ ℂ_[p]).injective (show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix _ = (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix 0 from ?_)⟩
  have := aeval_self_charpoly (padicComplexMatrixRep μ t)
  rw [rt _ (tr t t.2), Finset.prod_congr rfl fun j _ => congrArg (.X - Polynomial.C ·) ((hl j t).symm.trans ((a j).trans (hc t))), Finset.prod_const, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Finset.card_fin, Algebra.algebraMap_eq_smul_one] at this
  rw [map_pow, map_sub, map_smul, map_one, map_zero, ← algebraMap_smul ℂ_[p]]
  exact this
theorem firstWeightCondition_of (vu : CommutatorFlagStatement) (bw : UnipotentSubgroupWeights) : FirstWeightCondition := by
  intro p _ Y Z D₀ χ sw so mo s O o k hk
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
  obtain ⟨-, fl, vu⟩ := vu p Y Z D₀ χ sw so mo
  obtain ⟨P, cP, uP⟩ := vu O o
  have := sw.2.1
  have := P.isNormal'
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have N0 := P.toSubgroup.index_ne_zero_of_finite
  obtain ⟨D, hD⟩ : ∃ D, D = D₀ ⊓ P.toSubgroup := ⟨_, rfl⟩
  have nD : D.Normal := hD ▸ inferInstance
  rw [← hD] at uP
  have i : ∀ x : _ → ℂ_[p], lgF φ x = 0 → x = 0 := fun x => eq_zero_of_scalarCombination_eq_zero φ li
  have ac' : ∀ e, (pb (Z.κ e), padicComplexMatrixRep ρ e⁻¹) ∈ operatorMatrixPairs (lgF φ) := fun e x => (ac e x).1.symm
  have lD : ∀ d ∈ D, ∃ N, IsUnipotentLogarithm O (Z.κ d⁻¹) N := fun d m => ((uP 1).2.2.2.1 _ ⟨_, inv_mem m, rfl⟩).2
  have u0 : ∀ d ∈ D, (padicComplexMatrixRep ρ d - 1) ^ n = 0 := fun d m => matrix_pow_size_eq_zero_of_isNilpotent (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (lD d m).choose_spec).1
  have un : ∀ d ∈ D, (padicComplexMatrixRep ρ d - 1) ^ (n + 1) = 0 := fun d m => by rw [pow_succ, u0 d m, zero_mul]
  have sm := fun e => (sw.2.2.2.2.2.1 e).1
  obtain ⟨m, μ, π', am, k0, -, sπ, eq, -, ker⟩ := s_gm sw P rp.1 rp.2.1 hD fun e u => isNilpotent_bc_sub_one_iff.1 ⟨_, un e u⟩
  obtain ⟨π, rfl⟩ := π'.exists_extend
  replace sπ : ∀ v, ∃ A ∈ ul ρ D, π A = v := fun v => (sπ v).elim fun A a => ⟨A, A.2, a⟩
  have cj : ∀ e, ∀ A ∈ ul ρ D, padicComplexMatrixRep ρ e * A * padicComplexMatrixRep ρ e⁻¹ ∈ ul ρ D ∧ π (padicComplexMatrixRep ρ e * A * padicComplexMatrixRep ρ e⁻¹) = padicComplexMatrixRep μ e *ᵥ π A := fun e A a =>
    have := padicComplexMatrixRep_conj_mem_log_span un (fun d u => nD.1 d u e) a
    ⟨this, eq e ⟨A, a⟩ ⟨_, this⟩ (by simp only [baseChange_eq_padicComplexMatrixRep]; rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one])⟩
  obtain ⟨c, hc⟩ : ∃ c : Z.E →* ℂ_[p], ∀ e, c e = zC p (χ e) := ⟨(zC p).toMonoidHom.comp ((Units.coeHom _).comp χ), fun _ => rfl⟩
  have nz : ∀ t α, (padicComplexMatrixRep μ t).charpoly.IsRoot α → ∃ (n : ℕ) (m : ℤ), α ^ n = c t ^ m ∧ m ≠ 0 := fun t α r => (em (IsOfFinOrder (χ t))).elim (fun z => (isOfFinOrder_iff_pow_eq_one.1 z).elim fun M z =>
      ⟨0, M, by rw [pow_zero, zpow_natCast, ← map_pow, hc, map_pow, z.2, Units.val_one, map_one], Nat.cast_ne_zero.2 z.1.ne'⟩) fun q => by
    obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 ((eval_charpoly ..).symm.trans r)
    obtain ⟨w, v1⟩ := not_forall.1 (mt dotProduct_eq_zero_iff.1 v0)
    obtain ⟨B, b, rfl⟩ := sπ w
    obtain ⟨A, m, A0, hA⟩ := exists_eigenvector_mem_of_eigenfunctional (LinearMap.mulRight ℂ_[p] (padicComplexMatrixRep ρ t⁻¹) ∘ₗ LinearMap.mulLeft ℂ_[p] (padicComplexMatrixRep ρ t)) (ul ρ D) (dotProductBilin ℂ_[p] ℂ_[p] v ∘ₗ π) α (fun A a => ⟨(cj t A a).1, (congrArg (v ⬝ᵥ ·) (cj t A a).2).trans (by
      rw [dotProduct_mulVec, ← sub_eq_zero.1 ((vecMul_sub ..).symm.trans hv), ← dotProduct_mulVec]; simp)⟩) b v1
    obtain ⟨N, u, v⟩ : ∃ N ∈ uu O (D₀.map Z.κ), (N, A) ∈ operatorMatrixPairs (lgF φ) := by
      clear hA A0
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨d, u, rfl⟩ := m
        obtain ⟨N, l⟩ := lD d u
        exact ⟨N, Submodule.subset_span ⟨_, ⟨_, inv_mem (hD.le u).1, rfl⟩, l⟩, (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' l).2⟩
      | zero => exact ⟨0, zero_mem _, zero_mem _⟩
      | add A B _ _ x y => obtain ⟨N, x, x'⟩ := x; obtain ⟨M, y, y'⟩ := y; exact ⟨_, add_mem x y, add_mem x' y'⟩
      | smul r A _ x => obtain ⟨N, x, x'⟩ := x; exact ⟨_, Submodule.smul_mem _ r x, (operatorMatrixPairs (lgF φ)).smul_mem x' r⟩
    obtain ⟨w, w0, M, M0, e⟩ := (bw p Y _ _ (Z.κ t) _ mo mo.1 le_rfl (by
        rintro _ ⟨d, m, rfl⟩ U u
        obtain ⟨R, -, g⟩ := vu U u
        exact ((g 1).2.2.1 _ ⟨d, m, rfl⟩).imp fun M a => ⟨a.1, ((g 1).2.2.2.1 _ a.2).2⟩) (sw.2.2.2.2.2.1 t).2 q (Subgroup.le_normalizer_map Z.κ ⟨t, (Subgroup.normalizer_eq_top _).ge trivial, rfl⟩) (fl t) O o N u α
      ((eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho (mul_mem v (ac' t)) ((operatorMatrixPairs _).smul_mem (mul_mem (ac' t) v) α)).2 (show A * padicComplexMatrixRep ρ t⁻¹ = α • (padicComplexMatrixRep ρ t⁻¹ * A) by
        rw [← mul_smul_comm, ← show padicComplexMatrixRep ρ t * A * padicComplexMatrixRep ρ t⁻¹ = α • A from hA, mul_assoc, ← mul_assoc (padicComplexMatrixRep ρ t⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul])) fun z => A0 ((eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho v (zero_mem _)).1 z)).1
    exact ⟨_, _, hc t ▸ e, by simp [M0, w0]⟩
  have cu : ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (padicComplexMatrixRep μ e - 1) := fun e u => isNilpotent_adjoint_subquotient_sub_one (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (cP _ (inv_mem u)).choose_spec).1 (isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho ac' (cP _ (inv_mem (inv_mem u))).choose_spec).1 _ π sπ (cj e)
  have th := (sw.2.2.2.2.2.2.1 m μ am).2 (sa_th sw am k0 P hc nz cu)
  have : ∀ k : Z.κ '' D₀, ∃ R : Matrix _ _ ℂ_[p], ∀ x, lgF φ (R *ᵥ x) = lg k.1 (lgF φ x) := fun ⟨_, e, _, c⟩ => ⟨_, fun x => c ▸ (ac e x).2 (sm _)⟩
  choose R hR using this
  let W := fun i => Submodule.span ℂ_[p] ((fun w : List (Z.κ '' D₀) => (w.map R).prod) '' {w | i ≤ w.length})
  have w1 : ul ρ D ≤ W 1 := Submodule.span_mono (by
    rintro _ ⟨e, u, rfl⟩
    exact ⟨[⟨_, e⁻¹, inv_mem (hD.le u).1, rfl⟩], Nat.le_refl 1, (List.prod_singleton ..).trans (matrix_eq_of_apply_mulVec_eq i fun x => (hR ..).trans (by simpa only [inv_inv] using ((ac e⁻¹ x).2 (sm _)).symm))⟩)
  obtain ⟨e, eJ, rfl⟩ := hk
  have hA : lm p (padicComplexMatrixRep ρ e⁻¹) ∈ ul ρ D := by
    obtain ⟨M, M0, w⟩ : ∃ M ≠ 0, e⁻¹ ^ (M : ℕ) ∈ D := ⟨_, N0, hD.ge ⟨pow_mem (inv_mem eJ) _, P.toSubgroup.pow_index_mem _⟩⟩
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 M0 : (M : ℂ_[p]) ≠ 0), ← ((hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm _)).pw M).lm, ← map_pow]
    exact Submodule.subset_span ⟨_, w, rfl⟩
  have ae := fun x => (ac e x).2 (sm _)
  have as := fun x => (ac s x).2 (sm _)
  have x1 := hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm s)
  have x2 := hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm s⁻¹)
  have x3 := hasPrimePowerDerivative_padicComplexMatrixRep_pow am.1 k0 (sm s)
  obtain ⟨M, M0, a⟩ := exists_pow_mem_nhds_one th s
  rw [show lm p (padicComplexMatrixRep μ s) = lm p (zC p (χ s)) • 1 from smul_right_injective _ (Nat.cast_ne_zero.2 M0 : (M : ℂ_[p]) ≠ 0) (tendsto_nhds_unique (x3.pw M) (by
    have := ((sa_chi sw s).pw M).lin (Algebra.linearMap ℂ_[p] (Matrix (Fin m) (Fin m) ℂ_[p])) (LinearMap.continuous_of_finiteDimensional _)
    rw [← map_pow (padicComplexMatrixRep μ), ← baseChange_eq_padicComplexMatrixRep, a, baseChange_smul_algebraMap, bc, Matrix.map_one _ (map_zero _) (map_one _), show algebraMap ℚ_[p] ℂ_[p] (χ (s ^ M) : ℤ_[p]) = zC p (χ s) ^ M from (hc _).symm.trans (by rw [map_pow, hc])]
    simpa [hasPrimePowerDerivative, Algebra.algebraMap_eq_smul_one, smul_pow, mul_smul] using this))] at x3
  simp only [baseChange_eq_padicComplexMatrixRep] at ae as
  generalize lm p (padicComplexMatrixRep ρ e⁻¹) = A at hA ae
  generalize lm p (padicComplexMatrixRep ρ s⁻¹) = X at x2 as
  generalize lm p (padicComplexMatrixRep ρ s) = X' at x1
  generalize lm p (zC p (χ s)) = c at x3
  obtain rfl : X' = -X := by
    have := x1.mul x2
    simp only [← map_pow, ← map_mul, inv_pow, mul_inv_cancel, map_one, mul_one, one_mul] at this
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique this (hasPrimePowerDerivative.cst 1))
  have x4 := (x1.mul (hasPrimePowerDerivative.cst A)).mul x2
  simp only [← map_pow, inv_pow, mul_one, one_mul, mul_zero, add_zero] at x4
  have x5 := x4.lin π π.continuous_of_finiteDimensional
  simp only [fun e => (cj e A hA).2] at x5
  simp only [map_pow] at x5
  have x6 := x3.lin ((mulVecBilin ℂ_[p] ℂ_[p]).flip (π A)) (LinearMap.continuous_of_finiteDimensional _)
  simp only [LinearMap.flip_apply, mulVecBilin_apply, one_mulVec, smul_mulVec] at x6
  have x7 := (ker ⟨_, sub_mem (x4.mem _ (Submodule.closed_of_finiteDimensional _) fun j => sub_mem (cj _ A hA).1 hA) (Submodule.smul_mem _ c hA)⟩).1
    (show π (_ - _) = 0 by rw [map_sub, tendsto_nhds_unique x5 x6, map_smul, sub_self])
  have w2 : -X * A + A * X - c • A ∈ W 2 := (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) : _ ≤ W 2) x7
  · obtain ⟨b, hb, bs⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 w2
    refine ⟨b, fun w u => hb u, fun l u => ?_⟩
    obtain ⟨x, rfl⟩ := (ho l).1 u
    have : ∀ w : List (Z.κ '' D₀), w.foldr (lg ·.1) (lgF φ x) = lgF φ ((w.map R).prod *ᵥ x) := fun w => by
      induction w with
      | nil => simp
      | cons a w q => rw [List.foldr_cons, q, ← hR, mulVec_mulVec, List.map_cons, List.prod_cons]
    have t := congrArg (fun M => lgF φ (M *ᵥ x)) bs
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, map_sum, smul_mulVec, map_smul, sub_mulVec, add_mulVec, neg_mul, neg_mulVec, map_sub, map_add, map_neg] at t
    simp only [br, this, ← ae, ← as, mulVec_mulVec, Finsupp.sum, t]
    abel
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨M, a, b⟩ := (((mapClusterPt_one_atTop_pow q).frequently rp.2.2).and_eventually (eventually_ne_atTop 0)).exists
    exact (congrArg (· ∈ W 2) ((hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm _)).fin b (by rw [← map_pow, ← map_pow, ← baseChange_eq_padicComplexMatrixRep, a, ← map_one ρ, baseChange_eq_padicComplexMatrixRep, map_one]))).mpr (zero_mem _)
  · rintro _ ⟨A, B, rfl⟩
    exact sub_mem (mul_mem_span_long_words_of_le_add R (w1 A.2) (w1 B.2) le_rfl) (mul_mem_span_long_words_of_le_add R (w1 B.2) (w1 A.2) le_rfl)
end ProPGrothendieck.SO.S
