import Gln.GaussianModel.Foundations.CompactLieGroups.Exponential
noncomputable section
namespace FormsAsCovers.Close.Span
open Filter Topology Polynomial

theorem mem_of_recurrent {M : Type*} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M) (s : ℤ → M) {H : ℂ[X]} (ne : H ≠ 0)
    (h : ∀ n : ℤ, ∑ j ∈ H.support, H.coeff j • s (j + n) = 0) (base : ∀ j ≤ H.natDegree, s j ∈ N) (n : ℤ) : s n ∈ N := by
  have step {i} (m : i ∈ H.support) (n : ℤ) (k : ∀ j ∈ H.support, j ≠ i → s (j + (n - i)) ∈ N) : s n ∈ N := by
    have := h (n - i)
    rw [← Finset.add_sum_erase _ _ m, add_sub_cancel, add_eq_zero_iff_eq_neg] at this
    rw [← N.smul_mem_iff (mem_support_iff.1 m), this]
    exact neg_mem (sum_mem fun j m => N.smul_mem _ (k j (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m)))
  suffices ∀ k : ℕ, ∀ n : ℤ, -k ≤ n → n ≤ H.natDegree + k → s n ∈ N from this n.natAbs n (by omega) (by omega)
  intro k
  induction k with
  | zero => intro n a b; lift n to ℕ using by omega
            exact base n (by omega)
  | succ k ih =>
    intro n a b
    have := H.natTrailingDegree_le_natDegree
    by_cases l : n < -k
    · refine step (natTrailingDegree_mem_support_of_nonzero ne) n fun j m _ => ?_
      have := natTrailingDegree_le_of_mem_supp j m; have := le_natDegree_of_mem_supp j m
      exact ih _ (by omega) (by omega)
    by_cases u : H.natDegree + k < n
    · refine step (natDegree_mem_support_of_nonzero ne) n fun j m _ => ?_
      have := le_natDegree_of_mem_supp j m
      exact ih _ (by omega) (by omega)
    exact ih n (by omega) (by omega)

theorem mem_of_irrational {S : Set ℝ} (c : IsClosed S) {a b : ℝ} (i : Irrational (a / b)) (h : ∀ m n : ℤ, m * a + n * b ∈ S) (t) : t ∈ S :=
  closure_minimal (fun x k => by obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 k; simpa using h m n) c
    (dense_addSubgroupClosure_pair_iff.2 i t)

theorem irrational_log {p q : ℕ} (a : p.Prime) (b : q.Prime) (n : p ≠ q) : Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, e⟩
  have lp : 0 < Real.log p := Real.log_pos (mod_cast a.one_lt)
  have lq : 0 < Real.log q := Real.log_pos (mod_cast b.one_lt)
  obtain ⟨k, h⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_nonneg.1 (e ▸ (div_pos lp lq).le)))
  rw [Rat.cast_def, h, div_eq_div_iff (mod_cast r.den_nz) lq.ne', Int.cast_natCast, mul_comm (Real.log p), ← Real.log_pow, ← Real.log_pow] at e
  have : q ^ k = p ^ r.den := mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (mod_cast pow_pos b.pos k : (0 : ℝ) < q ^ k))
    (Set.mem_Ioi.2 (mod_cast pow_pos a.pos r.den : (0 : ℝ) < p ^ r.den)) e
  exact n (Nat.prime_eq_prime_of_dvd_pow a b (this ▸ dvd_pow_self p r.den_nz))

theorem exists_sample {ι X : Type*} [TopologicalSpace X] (f : ι → X → ℂ) (c : ∀ i, Continuous (f i)) {E : Submodule ℂ (X → ℂ)} (fg : E.FG)
    (m : ∀ i, f i ∈ E) : ∃ (N : Finset X) (e : N → X → ℂ), (∀ n, Continuous (e n)) ∧ ∀ i x, f i x = ∑ n : N, f i n * e n x := by
  classical
  let W := E ⊓ continuousSubmodule X ℂ ℂ
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.2 (fg.of_le inf_le_left)
  let ev (x : X) : W →ₗ[ℂ] ℂ := .proj x ∘ₗ W.subtype
  obtain ⟨N, h⟩ := Finset.exists_inf_le fun x => LinearMap.ker (ev x)
  obtain ⟨s, k⟩ := (LinearMap.pi fun n : N => ev n).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun g z =>
    Subtype.ext <| funext fun x => h x (Submodule.mem_finsetInf.2 fun n m => congrFun z ⟨n, m⟩)
  refine ⟨N, fun n => s fun j => if n = j then 1 else 0, fun _ => (s _).2.2, fun i x => ?_⟩
  have := congr(($k ⟨f i, m i, c i⟩).1 x)
  rw [LinearMap.comp_apply, s.pi_apply_eq_sum_univ] at this
  simpa [ev] using this.symm

theorem eventually_sample {ι X : Type*} [Fintype ι] [TopologicalSpace X] {e : ι → X → ℂ} (c : ∀ n, Continuous (e n)) (x : X) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ a : ι → ℂ, ‖∑ n, a n * e n y - ∑ n, a n * e n x‖ ≤ ‖a‖ * ε := by
  filter_upwards [((by fun_prop : Continuous fun y => ∑ n, ‖e n y - e n x‖).tendsto' x 0 (by simp)).eventually_le_const p] with y h a
  grw [← h, ← Finset.sum_sub_distrib, norm_sum_le, Finset.mul_sum]
  gcongr with n
  grw [← mul_sub, norm_mul, norm_le_pi_norm a n]

theorem exists_pow_bound {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {U : Set G} (n : U ∈ 𝓝 1) :
    ∃ N : Finset ℕ+, ∀ g : G, ∃ k ∈ N, g ^ (k : ℕ) ∈ U := by
  obtain ⟨N, h⟩ := isCompact_univ.elim_finite_subcover (fun k : ℕ+ => (· ^ (k : ℕ)) ⁻¹' interior U)
    (fun _ => isOpen_interior.preimage (continuous_pow _)) fun (g : G) _ => by
      obtain ⟨k, a, b⟩ := (((mapClusterPt_one_atTop_pow g).frequently (interior_mem_nhds.2 n)).and_eventually (eventually_gt_atTop 0)).exists
      exact Set.mem_iUnion.2 ⟨⟨k, b⟩, a⟩
  exact ⟨N, fun g => have ⟨k, a, b⟩ := Set.mem_iUnion₂.1 (h (Set.mem_univ g)); ⟨k, a, interior_subset b⟩⟩

open GaussianFoundations.Lie in
theorem exists_nhds_of_pow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {B : Set G}
    (c : IsClosed B) {N : Finset ℕ+} (h : ∀ g : G, ∃ k ∈ N, g ^ (k : ℕ) ∈ B) : ∃ g, B ∈ 𝓝 g := by
  have root (k : ℕ) (p : 0 < k) : ∀ᶠ g : G in 𝓝 1, (· ^ k) ⁻¹' B ∈ 𝓝 g → B ∈ 𝓝 (g ^ k) := by
    have p : (k : ℝ) ≠ 0 := by positivity
    filter_upwards [Exp_Log, ((continuous_pow k).tendsto' (1 : G) 1 (by simp)).eventually Exp_Log.eventually_nhds,
      ((by fun_prop : Continuous fun g : G => k • Log g).tendsto' 1 0 (by simp)).eventually Log_Exp] with g a b e n
    rw [Exp_nsmul, a, ← Nat.cast_smul_eq_nsmul ℝ] at e
    filter_upwards [b, (by fun_prop : Continuous fun y : G => Exp ((k : ℝ)⁻¹ • Log y)).tendsto' (g ^ k) g (by rw [e, inv_smul_smul₀ p, a]) n]
      with y e (m : Exp _ ^ k ∈ B)
    rwa [← Exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ p, e] at m
  obtain ⟨g, a, b⟩ := (dense_iUnion_interior_of_closed (f := fun k : N => (· ^ (k.1 : ℕ)) ⁻¹' B) (fun _ => c.preimage (continuous_pow _))
    (Set.iUnion_eq_univ_iff.2 fun g => have ⟨k, a, b⟩ := h g; ⟨⟨k, a⟩, b⟩)).inter_nhds_nonempty (N.eventually_all.2 fun k _ => root k k.2)
  obtain ⟨k, a⟩ := Set.mem_iUnion.1 a
  exact ⟨_, b k k.2 (mem_interior_iff_mem_nhds.1 a)⟩

theorem exists_factor {H : ℂ[X]} (p : H.natDegree ≠ 0) : ∃ r Q, H = (X - C r) * Q ∧ Q ≠ 0 ∧ Q.natDegree < H.natDegree := by
  obtain ⟨r, h⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero p))
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 h
  have : Q ≠ 0 := by rintro rfl; simp at p
  exact ⟨r, Q, rfl, this, by simp [natDegree_mul (X_sub_C_ne_zero r) this]⟩

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {A : Module.End ℂ M}

theorem aeval_factor (r : ℂ) (Q : ℂ[X]) (f : M) : aeval A ((X - C r) * Q) f = 0 ↔ A (aeval A Q f) = r • aeval A Q f := by
  simp [sub_eq_zero]

theorem exists_eigenvector {H : ℂ[X]} (ne : H ≠ 0) {f : M} (n : f ≠ 0) (h : aeval A H f = 0) :
    ∃ (r : ℂ) (Q : ℂ[X]), H.IsRoot r ∧ aeval A Q f ≠ 0 ∧ A (aeval A Q f) = r • aeval A Q f := by
  induction e : H.natDegree using Nat.strong_induction_on generalizing H with | _ d ih
  subst e
  obtain ⟨r, Q, rfl, q, lt⟩ := exists_factor (H := H) fun z => by obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 z; simp_all
  by_cases z : aeval A Q f = 0
  · obtain ⟨s, P, a, b⟩ := ih _ lt q z rfl
    exact ⟨s, P, root_mul_left_of_isRoot _ a, b⟩
  · exact ⟨r, Q, by simp, z, (aeval_factor ..).1 h⟩

theorem exists_circle {W : Set M} (u : ∀ f ∈ W, ∀ (Q : ℂ[X]) (r : ℂ), aeval A Q f ≠ 0 → A (aeval A Q f) = r • aeval A Q f → ‖r‖ = 1) {d : ℕ}
    {H : ℂ[X]} (ne : H ≠ 0) (le : H.natDegree ≤ d) (P : ℂ[X]) (h : ∀ f ∈ W, aeval A (H * P) f = 0) :
    ∃ μ : Fin d → Circle, ∀ f ∈ W, aeval A ((∏ i, (X - C (μ i : ℂ))) * P) f = 0 := by
  induction d using Nat.strong_induction_on generalizing H P with | _ d ih
  by_cases z : H.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 z
    refine ⟨1, fun f m => ?_⟩
    have : aeval A P f = 0 := by simpa [C_ne_zero.1 ne] using h f m
    simp [this]
  obtain ⟨r, Q, rfl, q, lt⟩ := exists_factor z
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := d) (by omega)
  obtain ⟨s, k⟩ : ∃ s : Circle, ∀ f ∈ W, aeval A ((X - C (s : ℂ)) * (Q * P)) f = 0 := by
    simp only [mul_assoc, aeval_factor] at h ⊢
    by_cases o : ‖r‖ = 1
    · exact ⟨⟨r, mem_sphere_zero_iff_norm.2 o⟩, h⟩
    · exact ⟨1, fun f m => by rw [of_not_not fun n => o (u f m _ r n (h f m))]; simp⟩
  obtain ⟨μ, e⟩ := ih d (by omega) q (by omega) ((X - C (s : ℂ)) * P) (by rwa [mul_left_comm])
  exact ⟨Fin.cons s μ, by simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, mul_left_comm (X - C (s : ℂ))] using e⟩

theorem drift_le {a : ℕ → ℂ} {ν u : ℂ} {B C : ℝ} (o : ‖ν‖ = 1) (b : ∀ k, ‖a k‖ ≤ C) (h : ∀ k, ‖a (k + 1) - ν * a k - ν ^ k * u‖ ≤ B) : ‖u‖ ≤ B := by
  have s (k : ℕ) : ‖ν * a k - ν ^ (k + 1) * a 0 - k * ν ^ k * u‖ ≤ k * B := by
    induction k with
    | zero => simp
    | succ k ih =>
      convert norm_mul_le_of_le o.le (norm_add_le_of_le ih (h k)) using 1
      · congr 1; push_cast; ring
      · push_cast; ring
  by_contra! lt
  obtain ⟨k, l⟩ := exists_nat_gt (2 * C / (‖u‖ - B))
  rw [div_lt_iff₀ (by linarith)] at l
  have := norm_sub_le_of_le (norm_sub_le (ν * a k) (ν ^ (k + 1) * a 0)) (s k)
  simp [o] at this
  linarith [b k, b 0]
end FormsAsCovers.Close.Span
