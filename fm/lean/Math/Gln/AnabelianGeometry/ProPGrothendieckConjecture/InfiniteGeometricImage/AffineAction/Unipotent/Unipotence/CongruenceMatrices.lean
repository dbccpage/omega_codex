import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.GeneralElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PowerOfP

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
section
variable {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [IsUltrametricDist M] [FiniteDimensional ℚ_[p] M] {ρ : G →* M} (c : Continuous ρ) (δ : G →* Multiplicative ℚ_[p]) (k : ρ.ker ≤ δ.ker) {C : ℝ} (b : ∀ x, ‖(δ x).toAdd‖ ≤ C)
omit [FiniteDimensional ℚ_[p] M] in
theorem rw_in {u v A : M} (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (k : ‖v - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u A) (b : laL p v A) : u = v := by
  have := norm_log_sub_log_sub_le_half h k a b
  rw [sub_self, zero_sub, norm_neg] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
include c k b
theorem continuous_of_bounded_hom : Continuous δ := by
  have r := inv_prime_pos_and_le_half (p := p)
  let N := {x | ‖ρ x - 1‖ ≤ (p : ℝ)⁻¹ ^ 2}
  have o : IsClopen N := by simp only [N, ← dist_eq_norm]; exact (IsUltrametricDist.isClopen_closedBall (1 : M) (pow_pos r.1 2).ne').preimage c
  have pw : ∀ x ∈ N, ∀ n, x ^ n ∈ N := fun x m n => show ‖ρ _ - 1‖ ≤ _ from map_pow ρ x n ▸ norm_pow_sub_one_le₆ m (pow_le_one₀ r.1.le (by linarith [r.2.1])) n
  choose! g e using fun x (m : x ∈ N) => (exists_isLog_of_norm_sub_one_le m).elim fun A a => (⟨⟨A, log_mem_tangentCone c a⟩, a⟩ : ∃ A : tangentConeSubmodule p ρ, laL p (ρ x) A.1)
  have cg : ContinuousOn g N := fun x m => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (eventually_nhdsWithin_of_forall fun y n => show ‖(g y).1 - (g x).1‖ ≤ 2 * ‖ρ y - ρ x‖ by
    linarith [norm_log_sub_log_sub_le_half n m (e y n) (e x m), norm_sub_norm_le ((g y).1 - (g x).1) (ρ y - ρ x), norm_nonneg (ρ y - ρ x)]) (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (c.tendsto x)).const_mul 2).mono_left nhdsWithin_le_nhds))
  have gp : ∀ x ∈ N, ∀ n : ℕ, g (x ^ n) = (n : ℚ_[p]) • g x := fun x m n => Subtype.ext ((tendsto_nhds_unique (e _ (pw x m n)) (map_pow ρ x n ▸ isLog_pow (e x m) n)).trans (Nat.cast_smul_eq_nsmul ..).symm)
  have T := (o.1.isCompact.image_of_continuousOn cg).isClosed
  have := FiniteDimensional.complete ℚ_[p] (tangentConeSubmodule p ρ)
  have p0 := fun j => pow_ne_zero j (padic_prime_ne_zero (p := p))
  have tp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  obtain ⟨j, A, a⟩ := nonempty_interior_of_iUnion_of_closed (f := fun j : ℕ => ((p : ℚ_[p]) ^ j • ·) ⁻¹' (g '' N)) (fun j => T.preimage (continuous_const_smul _)) (Set.eq_univ_of_forall fun A => by
    obtain ⟨s, x, s0, m, l⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule c A.2
    obtain ⟨j, u⟩ := (tp.norm.eventually_le_const (norm_zero.trans_lt (norm_pos_iff.2 s0))).exists
    have := PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => z.1 • g x ∈ g '' N) ⟨p ^ j / s, by rw [norm_div]; exact div_le_one_of_le₀ u (norm_nonneg _)⟩ (T.preimage (by fun_prop)) fun n => ⟨_, pw x m n, gp x m n⟩
    rw [show g x = s • A from Subtype.ext (tendsto_nhds_unique (e x m) l), smul_smul, div_mul_cancel₀ _ s0] at this
    exact Set.mem_iUnion.2 ⟨j, this⟩)
  obtain ⟨x, m, v⟩ := interior_subset a
  refine continuous_of_continuousAt_one δ (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε ε0 => ?_)
  obtain ⟨i, u⟩ := ((tp.norm.mul_const C).eventually_le_const (by simpa using ε0)).exists
  have n := o.2.mem_nhds (pw x m (p ^ i))
  have := ((IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] ε0).toAddSubgroup.toSubgroup.comap δ).isOpen_of_mem_nhds (g := x ^ p ^ i) (by
    filter_upwards [n, ((cg.continuousAt n).const_smul ((p : ℚ_[p]) ^ (j + i))⁻¹).eventually_mem (mem_interior_iff_mem_nhds.1 (Set.mem_of_eq_of_mem (by simp [gp x m, v, smul_smul, ← pow_add, add_comm, p0]) a))] with y s ⟨z, t, w⟩
    have : ρ (z ^ p ^ i) = ρ y := rw_in (pw z t _) s (e _ (pw z t _)) (by convert e y s using 2; simp [gp z t, w, smul_smul, ← mul_assoc, ← pow_add, add_comm, p0])
    refine mem_closedBall_zero_iff.2 (le_trans ?_ u)
    rw [← inv_mul_eq_one.1 ((by rw [map_mul, map_inv] : (δ (z ^ p ^ i))⁻¹ * δ y = δ ((z ^ p ^ i)⁻¹ * y)).trans (k (show ρ ((z ^ p ^ i)⁻¹ * y) = 1 by rw [map_mul, ← this, ← map_mul, inv_mul_cancel, map_one]))), map_pow]
    simpa using mul_le_mul_of_nonneg_left (b z) (norm_nonneg ((p : ℚ_[p]) ^ i)))
  rw [map_one]
  exact this.mem_nhds (one_mem _)
theorem exists_linear_form_on_logarithms : ∃ l : M →ₗ[ℚ_[p]] ℚ_[p], ∀ x A, laL p (ρ x) A → l A = (δ x).toAdd ∧ ∀ y B, laL p (ρ y) B → l (A * B - B * A) = 0 := by
  obtain ⟨N, _, _, _, _, e, τ, e1, e2⟩ : ∃ (N : Type) (_ : NormedRing N) (_ : NormedAlgebra ℚ_[p] N) (_ : IsUltrametricDist N) (_ : FiniteDimensional ℚ_[p] N) (e : N) (τ : N →ₗ[ℚ_[p]] ℚ_[p]), e * e = 0 ∧ τ e = 1 :=
    ⟨SenTheoryCharts.Mx (Fin 2) ℚ_[p], _, _, inferInstance, inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p])), single 0 1 1, entryLinearMap ℚ_[p] _ 0 1, single_mul_single_of_ne _ _ _ _ one_ne_zero _, single_apply_same ..⟩
  have : IsUltrametricDist (M × N) := ⟨fun x y z => max_le ((IsUltrametricDist.dist_triangle_max _ y.1 _).trans (max_le_max (le_max_left _ _) (le_max_left _ _))) ((IsUltrametricDist.dist_triangle_max _ y.2 _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))⟩
  let χ : G →* N := ⟨⟨fun x => 1 + (δ x).toAdd • e, by simp⟩, fun x y => by simp [mul_add, add_mul, e1, add_smul, add_assoc]⟩
  have l : ∀ x, laL p (χ x) ((δ x).toAdd • e) := fun x => tendsto_const_nhds.congr fun n => by rw [← map_pow]; simp [χ, smul_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (padic_prime_ne_zero (p := p)))]
  have d : Continuous (ρ.prod χ) := c.prodMk (continuous_const.add ((continuous_toAdd.comp (continuous_of_bounded_hom c δ k b)).smul continuous_const))
  obtain ⟨r, h⟩ := (LinearMap.fst _ _ _ ∘ₗ (tangentConeSubmodule p (ρ.prod χ)).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun A o => by
    obtain ⟨s, x, s0, m, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule d A.2
    have := tendsto_nhds_unique (l x) a.snd_nhds
    rw [k (rw_in ((le_max_left _ _).trans m) (by simp) a.fst_nhds (by rw [Prod.smul_fst, show A.1.1 = 0 from o, smul_zero]; exact log_one_eq_zero)), toAdd_one, zero_smul] at this
    exact Subtype.ext (Prod.ext o ((smul_eq_zero_iff_right s0).1 this.symm)))
  have m : ∀ x A, laL p (ρ x) A → (A, (δ x).toAdd • e) ∈ tangentConeSubmodule p (ρ.prod χ) := fun x A a => log_mem_tangentCone d (x := x) (a.prodMk_nhds (l x))
  exact ⟨τ ∘ₗ .snd _ _ _ ∘ₗ Submodule.subtype _ ∘ₗ r, fun x A a => ⟨(congrArg (τ ·.1.2) (LinearMap.congr_fun h ⟨_, m x A a⟩)).trans (by simp [e2]), fun y B a' =>
    (congrArg (τ ·.1.2) (LinearMap.congr_fun h ⟨_, commutator_mem_tangentCone d (m x A a) (m y B a')⟩)).trans (by simp [e1])⟩⟩
end
theorem rw_lc {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℚ_[p]} (c : Continuous ρ) (t : ∀ x, Tendsto (fun k : ℕ => ρ x ^ p ^ k) atTop (𝓝 1)) {δ : G → ℂ_[p]} (a : ∀ x y, δ (x * y) = δ x + δ y) (k : ∀ x, ρ x = 1 → δ x = 0) {C : ℝ} (b : ∀ x, ‖δ x‖ ≤ C)
    (V : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] V] (v : ∀ x, δ x ∈ V) : ∃ Λ : _ →ₗ[ℂ_[p]] ℂ_[p], ∀ x, Λ (lm p (bc (ρ x))) = δ x ∧ ∀ y, Λ (lm p (bc (ρ x)) * lm p (bc (ρ y)) - lm p (bc (ρ y)) * lm p (bc (ρ x))) = 0 := by
  let M := SenTheoryCharts.Mx (Fin n) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
  let B := Module.finBasis ℚ_[p] V
  let j := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (m := Fin n)
  choose A e using fun x => show ∃ A : Matrix (Fin n) (Fin n) ℚ_[p], laL p (M := M) (ρ x) A from (VirtuallySolubleAction.exists_log_of_tendsto_pow_one (t x) : ∃ A : M, laL p (M := M) (ρ x) A)
  have f : ∀ x, lm p (bc (ρ x)) = j (A x) := fun x => Tendsto.limUnder_eq ((((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp (e x)).congr fun i => by
    show j (((p : ℚ_[p]) ^ i)⁻¹ • (ρ x ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
    rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl)
  choose l h using fun i => exists_linear_form_on_logarithms (M := M) c (.mk' (fun x => .ofAdd (B.coord i ⟨_, v x⟩)) fun x y => (congrArg (B.coord i) (Subtype.ext (a x y))).trans ((B.coord i).map_add ⟨_, v x⟩ ⟨_, v y⟩))
    (fun x o => (congrArg (B.coord i) (Subtype.ext (k x o))).trans (map_zero _)) fun x => (B.coord i).toContinuousLinearMap.le_opNorm_of_le (x := ⟨_, v x⟩) (b x)
  obtain ⟨L, o⟩ : ∃ L : Matrix (Fin n) (Fin n) ℚ_[p] →ₗ[ℚ_[p]] ℂ_[p], ∀ X, L X = ∑ i, l i X • (B i).1 := ⟨∑ i, (l i).smulRight (B i).1, fun X => LinearMap.sum_apply (M := M) _ (fun i => (l i).smulRight (B i).1) X⟩
  obtain ⟨Λ, q⟩ : ∃ Λ : _ →ₗ[ℂ_[p]] ℂ_[p], ∀ X, Λ (j X) = L X := ⟨∑ r, ∑ s, (entryLinearMap ℂ_[p] _ r s).smulRight (L (single r s 1)), fun X => by
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (Algebra.smul_def (X r s) _).symm.trans ((map_smul ..).symm.trans (by simp))⟩
  refine ⟨Λ, fun x => ⟨?_, fun y => ?_⟩⟩
  · rw [f, q, o]
    exact (Finset.sum_congr rfl fun i _ => congrArg (· • _) (h i x _ (e x)).1).trans ((V.coe_sum ..).symm.trans (congrArg Subtype.val (B.sum_repr ⟨_, v x⟩)))
  rw [f, f, ← map_mul, ← map_mul, ← map_sub, q, o]
  exact Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ((h i x _ (e x)).2 y _ (e y)) _
theorem isNilpotent_sub_one_of_pow_of_congr_one_sq {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ_[p]} (a : (PadicInt.toZModPow 2).mapMatrix A = 1) {n : ℕ} (n0 : n ≠ 0) (h : IsNilpotent (A ^ n - 1)) : IsNilpotent (A - 1) := by
  induction n using Nat.recOnMul generalizing A with
  | zero => exact (n0 rfl).elim
  | one => rwa [pow_one] at h
  | mul u v s t => exact s a (left_ne_zero_of_mul n0) (t (by rw [map_pow, a, one_pow]) (right_ne_zero_of_mul n0) (pow_mul A u v ▸ h))
  | prime q q1 =>
    let j := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := I)
    rw [← IsNilpotent.map_iff (f := j) (map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])), map_sub, map_one] at h ⊢
    rw [map_pow, ← mul_geom_sum, IsUnit.isNilpotent_mul_unit_of_commute_iff _ (SO.U.commute_sub_one_geom_sum _ q)] at h
    · exact h
    simp only [← map_pow, ← map_sum]
    have : (PadicInt.toZModPow 2).mapMatrix (∑ i ∈ .range q, A ^ i - (q : ℤ_[p]) • 1) = 0 := by simp only [Nat.cast_smul_eq_nsmul, map_sub, map_sum, map_pow, a, map_nsmul, map_one]; simp
    obtain ⟨r, e⟩ : (q : ℤ_[p]) ∣ p := (em (p = q)).elim (· ▸ dvd_rfl) fun o => (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out q1).2 o))).dvd
    choose X x using fun u v => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow 2).le (congrFun₂ this u v))
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, show ∑ i ∈ .range q, A ^ i = (q : ℤ_[p]) • (1 + (p * r) • of X) from ext fun u v => by
      have := x u v; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢; linear_combination this + p * X u v * e, det_smul, isUnit_iff_ne_zero, map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])]
    refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 n0)) fun z => ?_
    have := congrArg PadicInt.toZMod z
    rw [RingHom.map_det, map_add, map_one, show RingHom.mapMatrix _ _ = 0 from ext fun u v => by simp] at this
    simp at this
end ProPGrothendieck.SO.A.U
