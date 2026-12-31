import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B Submodule
section
variable {K R V ι : Type} [Field K] [Ring R] [Algebra K R] [AddCommGroup V] [Module K V] (π : R →ₐ[K] End K V) (L : ι → R)
def wbS (M : Submodule K V) : Subalgebra K R where
  carrier := {X | ∀ v ∈ M, π X v ∈ M}
  mul_mem' a b v m := by rw [map_mul]; exact a _ (b v m)
  add_mem' a b v m := by rw [map_add]; exact add_mem (a v m) (b v m)
  algebraMap_mem' c v m := by rw [π.commutes]; exact M.smul_mem c m
theorem exists_matrix_rep_subquotient [FiniteDimensional K V] (M M' : Submodule K V) : ∃ (m : ℕ) (Φ : R →ₗ[K] Matrix (Fin m) (Fin m) K), Φ 1 = 1 ∧ ∀ X ∈ wbS π M ⊓ wbS π M', (∀ Y ∈ wbS π M ⊓ wbS π M', Φ (X * Y) = Φ X * Φ Y) ∧ (Φ X = 0 ↔ ∀ v ∈ M, π X v ∈ M') := by
  let f : (wbS π M ⊓ wbS π M').toSubmodule →ₗ[K] End K (M ⧸ M'.submoduleOf M) := ⟨⟨fun X => mapQ _ _ ((π X).restrict X.2.1) fun v m => X.2.2 _ m,
    fun X Y => LinearMap.ext fun x => x.induction_on _ fun v => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_add π X.1 Y.1) v))⟩,
    fun c X => LinearMap.ext fun x => x.induction_on _ fun v => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_smul π c X.1) v))⟩
  let T := LinearMap.toMatrixAlgEquiv (finBasis K (M ⧸ M'.submoduleOf M))
  obtain ⟨Φ, h⟩ := (T.toLinearMap ∘ₗ f).exists_extend
  replace h : ∀ X m, Φ X = T (f ⟨X, m⟩) := fun X m => LinearMap.congr_fun h ⟨X, m⟩
  refine ⟨_, Φ, (h 1 (one_mem (wbS π M ⊓ wbS π M'))).trans ((congrArg T (LinearMap.ext fun x => x.induction_on _ fun v => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_one π) v)))).trans (map_one T)),
    fun X m => ⟨fun Y o => ?_, ?_⟩⟩
  · rw [h _ (Subalgebra.mul_mem _ m o), h X m, h Y o, ← map_mul]
    exact congrArg T (LinearMap.ext fun x => x.induction_on _ fun v => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_mul π X Y) v)))
  · rw [h X m, map_eq_zero_iff T T.injective]
    exact ⟨fun e v o => (Submodule.Quotient.mk_eq_zero (M'.submoduleOf M)).1 (LinearMap.congr_fun e (Submodule.Quotient.mk ⟨v, o⟩)), fun e => LinearMap.ext fun x => x.induction_on _ fun v => (Submodule.Quotient.mk_eq_zero _).2 (e _ v.2)⟩
variable (K) in
def longWordSpan₂ (i : ℕ) : Submodule K R := span K {X | ∃ w : List ι, i ≤ w.length ∧ X = (w.map L).prod}
def longWordKernel (i : ℕ) : Submodule K V := ⨅ (w : List ι) (_ : i ≤ w.length), LinearMap.ker (π (w.map L).prod)
variable {π L} {i j : ℕ} {X Y T a : R} {e : K}
theorem mem_longWordKernel_iff {v} : v ∈ longWordKernel π L i ↔ ∀ w : List ι, i ≤ w.length → π (w.map L).prod v = 0 := by simp only [longWordKernel, Submodule.mem_iInf]; rfl
theorem apply_eq_zero_of_mem_longWordSpan {v} (h : X ∈ longWordSpan₂ K L i) (m : v ∈ longWordKernel π L i) : π X v = 0 :=
  (span_le (p := LinearMap.ker (LinearMap.applyₗ v ∘ₗ π.toLinearMap))).2 (by rintro _ ⟨w, l, rfl⟩; exact mem_longWordKernel_iff.1 m w l) h
theorem longWordSpan_anti (h : i ≤ j) : longWordSpan₂ K L j ≤ longWordSpan₂ K L i := span_mono fun _ a => a.imp fun _ b => ⟨h.trans b.1, b.2⟩
theorem prod_mem_longWordSpan_length (w : List ι) : (w.map L).prod ∈ longWordSpan₂ K L w.length := subset_span ⟨w, le_rfl, rfl⟩
theorem generator_mem_longWordSpan_one (k) : L k ∈ longWordSpan₂ K L 1 := by simpa using prod_mem_longWordSpan_length (K := K) (L := L) [k]
theorem mul_mem_longWordSpan (h : X ∈ longWordSpan₂ K L i) (h' : Y ∈ longWordSpan₂ K L j) : X * Y ∈ longWordSpan₂ K L (i + j) := by
  refine (show longWordSpan₂ K L i * longWordSpan₂ K L j ≤ _ from (span_mul_span ..).trans_le (span_mono ?_)) (mul_mem_mul h h')
  rintro _ ⟨_, ⟨w, a, rfl⟩, _, ⟨w', b, rfl⟩, rfl⟩
  exact ⟨w ++ w', by simp; omega, by simp⟩
theorem exists_word_prod_mul_eq_mul_prod (h : ∀ k, ∃ k', L k * a = a * L k') (w : List ι) : ∃ w' : List ι, w'.length = w.length ∧ (w.map L).prod * a = a * (w'.map L).prod := by
  induction w with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons k w i =>
    obtain ⟨w', b, c⟩ := i
    obtain ⟨k', d⟩ := h k
    exact ⟨k' :: w', by simp [b], by simp [mul_assoc, c, ← mul_assoc a, ← d]⟩
theorem mem_wbS_longWordKernel (h : ∀ k, ∃ k', L k * a = a * L k') : a ∈ wbS π (longWordKernel π L i) := fun v m => mem_longWordKernel_iff.2 fun w l => by
  obtain ⟨w', b, c⟩ := exists_word_prod_mul_eq_mul_prod h w
  rw [← End.mul_apply, ← map_mul, c, map_mul, End.mul_apply, mem_longWordKernel_iff.1 m w' (b ▸ l), map_zero]
theorem apply_mem_longWordKernel_of_succ {v} (m : v ∈ longWordKernel π L (i + 1)) (k) : π (L k) v ∈ longWordKernel π L i := mem_longWordKernel_iff.2 fun w l => by
  rw [← End.mul_apply, ← map_mul]
  exact apply_eq_zero_of_mem_longWordSpan (mul_mem_longWordSpan (longWordSpan_anti l (prod_mem_longWordSpan_length w)) (generator_mem_longWordSpan_one k)) m
theorem commutator_sub_mul_smul_mem_longWordSpan_succ (h : ∀ k, L k * T - T * L k - e • L k ∈ longWordSpan₂ K L 2) (m : X ∈ longWordSpan₂ K L i) : X * T - T * X - (i * e) • X ∈ longWordSpan₂ K L (i + 1) := by
  have : ∀ w : List ι, (w.map L).prod * T - T * (w.map L).prod - (w.length * e) • (w.map L).prod ∈ longWordSpan₂ K L (w.length + 1) := fun w => by
    induction w with
    | nil => simp
    | cons k w i =>
      convert add_mem (longWordSpan_anti (i := (k :: w).length + 1) (by simp) (mul_mem_longWordSpan (generator_mem_longWordSpan_one k) i)) (longWordSpan_anti (by simp; omega) (mul_mem_longWordSpan (h k) (prod_mem_longWordSpan_length w))) using 1
      simp [add_mul, add_smul, mul_sub, sub_mul, mul_assoc]
      abel
  refine (span_le (p := (longWordSpan₂ K L (i + 1)).comap (LinearMap.mulRight K T - LinearMap.mulLeft K T - (i * e) • LinearMap.id))).2 ?_ m
  rintro _ ⟨w, l, rfl⟩
  rcases l.eq_or_lt with rfl | l
  · exact this w
  · convert add_mem (longWordSpan_anti (by omega) (this w)) (smul_mem _ (w.length * e - i * e) (longWordSpan_anti l (prod_mem_longWordSpan_length w))) using 1
    simp [sub_smul]
theorem exists_bracket_eigen_mod_longWordSpan [CharZero K] (h : ∀ k, L k * T - T * L k - e • L k ∈ longWordSpan₂ K L 2) (e0 : e ≠ 0) (U : Submodule K R) (u : ∀ X ∈ U, X * T - T * X ∈ U) {k} (m : L k ∈ U) (j : ℕ) :
    ∃ N ∈ U, N - L k ∈ longWordSpan₂ K L 2 ∧ N * T - T * N - e • N ∈ longWordSpan₂ K L (j + 2) := by
  induction j with
  | zero => exact ⟨_, m, by simp, h k⟩
  | succ j i =>
    obtain ⟨N, a, b, c⟩ := i
    have d := commutator_sub_mul_smul_mem_longWordSpan_succ h c
    have f := sub_mem (u N a) (U.smul_mem e a)
    generalize g : N * T - T * N - e • N = Y at c d f
    have z : ((j + 1) * e)⁻¹ * ((j + 2 : ℕ) * e) = 1 + ((j + 1) * e)⁻¹ * e := by
      have := Nat.cast_add_one_ne_zero (R := K) j
      push_cast
      field_simp
      ring
    refine ⟨N - ((j + 1) * e)⁻¹ • Y, sub_mem a (U.smul_mem _ f), by rw [sub_right_comm]; exact sub_mem b (smul_mem _ _ (longWordSpan_anti (by omega) c)), ?_⟩
    convert neg_mem (smul_mem _ ((j + 1) * e)⁻¹ d) using 1
    simp only [smul_sub, smul_smul, z, add_smul, one_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_comm e]
    rw [← sub_eq_zero, ← sub_eq_zero.2 g]
    abel
theorem pow_apply_sub_pow_smul_mem {f : End K V} {M : Submodule K V} (h : ∀ v ∈ M, f v ∈ M) {v} (k : f v - e • v ∈ M) (t : ℕ) : (f ^ t) v - e ^ t • v ∈ M := by
  induction t with
  | zero => simp
  | succ t i =>
    convert add_mem (h _ i) (M.smul_mem (e ^ t) k) using 1
    simp [pow_succ' f, pow_succ e, smul_sub, smul_smul]
theorem pow_sub_pow_apply_mem_of_sub_apply_mem {W W' : Submodule K V} (a : X ∈ wbS π W') (b : Y ∈ wbS π W) (h : ∀ v ∈ W, π (X - Y) v ∈ W') {v} (m : v ∈ W) (t : ℕ) : π (X ^ t - Y ^ t) v ∈ W' := by
  induction t with
  | zero => simp
  | succ t i => simpa [pow_succ'] using add_mem (a _ i) (h _ (pow_mem b t v m))
open Polynomial in
theorem exists_pow_sub_algebraMap_pow_eq_mul (a : R) (e : K) (t j : ℕ) : ∃ y, (a ^ t - algebraMap _ _ (e ^ t)) ^ j = y * (a - algebraMap _ _ e) ^ j := by
  obtain ⟨y, h⟩ := dvd_iff_exists_eq_mul_left.1 (pow_dvd_pow_of_dvd (sub_dvd_pow_sub_pow Polynomial.X (C e) t) j)
  exact ⟨aeval a y, by simpa using congrArg (aeval a) h⟩
end
variable {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {u v A B N : M}
theorem isLog_mul_of_commute (a : laL p u A) (b : laL p v B) (c : Commute u v) : laL p (u * v) (A + B) := by
  have := (Tendsto.mul a (tendsto_pow_prime_pow_one_of_isLog b)).add b
  rw [mul_one] at this
  exact this.congr fun k => by rw [smul_mul_assoc, ← smul_add, c.mul_pow]; congr 1; noncomm_ring
theorem isLog_map_of_map_pow {M' : Type} [NormedRing M'] [NormedAlgebra ℚ_[p] M'] (f : M →ₗ[ℚ_[p]] M') (c : Continuous f) {u' : M'} (h : ∀ t : ℕ, f (u ^ t) = u' ^ t) (a : laL p u A) : laL p u' (f A) :=
  ((c.tendsto A).comp a).congr fun k => by simpa [h] using congrArg (fun x => ((p : ℚ_[p]) ^ k)⁻¹ • (u' ^ p ^ k - x)) (by simpa using h 0 : f 1 = 1)
theorem laL_conj₂ (g : Mˣ) (a : laL p u A) : laL p (g * u * g⁻¹) (g * A * g⁻¹) :=
  isLog_map_of_map_pow (LinearMap.mulRight _ g⁻¹.1 ∘ₗ LinearMap.mulLeft _ g.1) ((continuous_const.mul continuous_id).mul continuous_const) (fun _ => (Units.conj_pow ..).symm) a
omit [NormedAlgebra ℚ_[p] M] in
theorem eventually_norm_sub_one_le_inv_sq₂ : ∀ᶠ u : M in 𝓝 1, ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := mem_of_superset (Metric.closedBall_mem_nhds (1 : M) (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)) fun _ => mem_closedBall_iff_norm.1
variable [IsUltrametricDist M]
theorem eq_of_isLog_of_norm_sub_one_le (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (k : ‖v - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u A) (b : laL p v A) : u = v := by
  have := norm_log_sub_log_sub_le_half h k a b
  rw [sub_self, zero_sub, norm_neg] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
theorem exists_pow_prime_pow_eq_of_isLog (a : laL p u A) (b : laL p v A) : ∃ i, u ^ p ^ i = v ^ p ^ i :=
  (((tendsto_pow_prime_pow_one_of_isLog a).eventually eventually_norm_sub_one_le_inv_sq₂).and ((tendsto_pow_prime_pow_one_of_isLog b).eventually eventually_norm_sub_one_le_inv_sq₂)).exists.imp fun _ h => eq_of_isLog_of_norm_sub_one_le h.1 h.2 (isLog_pow a _) (isLog_pow b _)
open Matrix in
theorem exists_intertwine_pow_of_intertwine_log (a : laL p u A) (b : laL p v B) (h : N * A = B * N) : ∃ i, N * u ^ p ^ i = v ^ p ^ i * N := by
  let g : (Matrix (Fin 2) (Fin 2) M)ˣ := ⟨!![1, N; 0, 1], !![1, -N; 0, 1], by simp [← one_fin_two], by simp [← one_fin_two]⟩
  have d : laL p (M := SenTheoryCharts.Mx (Fin 2) M) (diagonal ![v, u]) (diagonal ![B, A]) := isLog_map_of_map_pow (p := p) (M := Fin 2 → M) (M' := SenTheoryCharts.Mx (Fin 2) M) (u := ![v, u]) (A := ![B, A]) (diagonalLinearMap _ _ _) continuous_id.matrix_diagonal (fun t => (diagonal_pow _ t).symm)
    (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨b, a⟩))
  have e : g * diagonal ![B, A] * g⁻¹ = diagonal ![B, A] := (Units.mul_inv_eq_iff_eq_mul _).2 (by ext i j; fin_cases i <;> fin_cases j <;> simp [g, h])
  obtain ⟨i, k⟩ := exists_pow_prime_pow_eq_of_isLog (M := SenTheoryCharts.Mx (Fin 2) M) (u := (g * diagonal ![v, u] * g⁻¹ :)) (e ▸ laL_conj₂ (M := SenTheoryCharts.Mx (Fin 2) M) g d) d
  replace k : (g * diagonal ![v, u] * g⁻¹) ^ p ^ i = diagonal ![v, u] ^ p ^ i := k
  rw [Units.conj_pow, Units.mul_inv_eq_iff_eq_mul, diagonal_pow] at k
  exact ⟨i, by simpa [g] using congrFun₂ k 0 1⟩
variable [NormedAlgebra ℂ_[p] M] [IsScalarTower ℚ_[p] ℂ_[p] M] {q e : ℂ_[p]}
omit [IsUltrametricDist M] in
theorem isLog_algebraMap (b : laL p q e) : laL p (algebraMap _ M q) (algebraMap _ M e) := isLog_map_of_map_pow (IsScalarTower.toAlgHom ℚ_[p] ℂ_[p] M).toLinearMap (continuous_algebraMap _ _) (map_pow (algebraMap _ M) q) b
omit [IsUltrametricDist M] in
theorem log_eq_of_isLog (a : laL p u A) : lm p u = A := Tendsto.limUnder_eq (Tendsto.congr (fun k => by rw [← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]) a)
theorem exists_mul_pow_eq_smul_of_commutator_log (a : laL p u A) (b : laL p q e) (h : N * A - A * N - e • N = 0) : ∃ i, N * u ^ p ^ i = q ^ p ^ i • (u ^ p ^ i * N) :=
  (exists_intertwine_pow_of_intertwine_log (N := N) a (isLog_mul_of_commute (isLog_algebraMap b) a (Algebra.commutes ..)) (by rw [add_mul, ← Algebra.smul_def e, ← sub_eq_zero, ← h]; abel)).imp fun i k => by rw [k, ← Algebra.smul_def, smul_pow, smul_mul_assoc]
omit [IsUltrametricDist M]
variable [FiniteDimensional ℂ_[p] M]
theorem mem_of_tendsto_inv_prime_pow_smul {f : ℕ → M} (S : Submodule ℂ_[p] M) (h : Tendsto (fun k => ((p : ℚ_[p]) ^ k)⁻¹ • f k) atTop (𝓝 A)) (m : ∀ k, f k ∈ S) : A ∈ S :=
  S.closed_of_finiteDimensional.mem_of_tendsto h (.of_forall fun k => S.smul_of_tower_mem _ (m k))
theorem commutator_mem_of_laL (a : laL p u A) (b : laL p v B) (c : v * u = 1) (c' : Commute v u) (S : Submodule ℂ_[p] M) (h : ∀ X ∈ S, v * X * u ∈ S) (m : N ∈ S) : N * A - A * N ∈ S := by
  have k : ∀ t : ℕ, v ^ t * N * u ^ t ∈ S := fun t => by
    induction t with
    | zero => simpa
    | succ t i => simpa [pow_succ' v, pow_succ u, mul_assoc] using h _ i
  rw [← one_mul (_ - _)]
  refine mem_of_tendsto_inv_prime_pow_smul S (((tendsto_pow_prime_pow_one_of_isLog b).mul ((Tendsto.const_mul N a).sub (Tendsto.mul_const N a))).congr fun t => ?_) fun t => sub_mem (k (p ^ t)) m
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, show ∀ x y : M, x * (N * (y - 1) - (y - 1) * N) = x * N * y - x * y * N from fun x y => by noncomm_ring, ← c'.mul_pow, c, one_pow, one_mul]
theorem mem_of_sum_smul_pow_sub_one_mem (a : laL p u A) (S : Submodule ℂ_[p] M) (c : ℕ → ℂ_[p]) (c0 : c 0 = 1) (m : ℕ) (h : ∀ t : ℕ, ∑ i ∈ Finset.range (m + 1), c i • (u ^ t - 1) ^ (i + 1) ∈ S) : A ∈ S := by
  have := tendsto_finsetSum (Finset.range (m + 1)) fun i _ => (Tendsto.mul a (((tendsto_pow_prime_pow_one_of_isLog a).sub_const 1).pow i)).const_smul (c i)
  rw [Finset.sum_range_succ'] at this
  simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero, smul_zero, Finset.sum_const_zero, pow_zero, mul_one, c0, one_smul, zero_add] at this
  exact mem_of_tendsto_inv_prime_pow_smul S (this.congr fun t => by simp only [Finset.smul_sum, smul_mul_assoc, pow_succ', smul_comm (c _)]) fun t => h (p ^ t)
variable {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (π : M →ₐ[ℂ_[p]] End ℂ_[p] V)
theorem mem_subalgebra_of_laL (a : laL p u A) (S : Subalgebra ℂ_[p] M) (m : u ∈ S) : A ∈ S := mem_of_tendsto_inv_prime_pow_smul S.toSubmodule a fun _ => sub_mem (pow_mem m _) (one_mem S)
theorem exists_generalized_eigenvalue_of_log_weight [FiniteDimensional ℂ_[p] V] (a : laL p u A) {W W' : Submodule ℂ_[p] V} (s : u ∈ wbS π W) (s' : u ∈ wbS π W') {l} (m : l ∈ W) (n : l ∉ W') {β : ℂ_[p]} {t : ℕ} (h : π ((A - algebraMap _ _ β) ^ t) l ∈ W') :
    ∃ v ∈ W, v ∉ W' ∧ ∃ (γ : ℂ_[p]) (j : ℕ), π ((u - algebraMap _ _ γ) ^ j) v = 0 ∧ laL p γ β := by
  classical
  have cm : (A - algebraMap _ _ β) ^ t * u = u * _ := (pow_mem (sub_mem (mem_subalgebra_of_laL a (Subalgebra.centralizer _ {u}) (by rintro _ rfl; rfl)) (Subalgebra.algebraMap_mem _ β)) t u rfl).symm
  let S := W ⊓ W'.comap (π ((A - algebraMap _ _ β) ^ t))
  have st : u ∈ wbS π S := fun v o => ⟨s v o.1, show π _ (π u v) ∈ W' by rw [← End.mul_apply, ← map_mul, cm, map_mul]; exact s' _ o.2⟩
  obtain ⟨γ, k⟩ := not_forall.1 fun o => n (((End.iSup_maxGenEigenspace_eq_top ((π u).restrict st)).ge.trans (iSup_le (a := W'.comap S.subtype) o)) (mem_top (x := ⟨l, m, h⟩)))
  obtain ⟨w, w1, w2⟩ := SetLike.not_le_iff_exists.1 k
  have sg : ∀ j : ℕ, (u - algebraMap _ _ γ) ^ j ∈ wbS π S := pow_mem (sub_mem st (Subalgebra.algebraMap_mem _ γ))
  obtain ⟨j, w1⟩ : ∃ j : ℕ, π ((u - algebraMap _ _ γ) ^ j) w = 0 := ((End.mem_maxGenEigenspace ..).1 w1).imp fun j o => .trans (by
    clear o
    induction j with
    | zero => simp
    | succ j i => rw [pow_succ', pow_succ', map_mul, End.mul_apply, i]; simp; rfl) (congrArg Subtype.val o)
  have ex : ∃ i : ℕ, π ((u - algebraMap _ _ γ) ^ i) w ∈ W' := ⟨j, w1 ▸ zero_mem _⟩
  obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun o => w2 (by have := Nat.find_spec ex; rw [o] at this; simpa using this)
  have v1 := Nat.find_spec ex
  have v2 := Nat.find_min ex (e ▸ i.lt_succ_self)
  have v3 := sg i _ w.2
  refine ⟨_, v3.1, v2, γ, j, by rw [← End.mul_apply, ← map_mul, ← pow_add, add_comm, pow_add, map_mul, End.mul_apply, w1, map_zero], ?_⟩
  rw [e, pow_succ', map_mul, End.mul_apply] at v1
  generalize π ((u - algebraMap _ _ γ) ^ i) w = v at *
  replace v1 := pow_apply_sub_pow_smul_mem (e := γ) s' (by simpa using v1)
  obtain ⟨f, f1, f2⟩ := W'.exists_le_ker_of_notMem v2
  let F := (f v)⁻¹ • (f ∘ₗ LinearMap.applyₗ v ∘ₗ π.toLinearMap)
  have b : laL p γ (F A) := isLog_map_of_map_pow (F.restrictScalars _) F.continuous_of_finiteDimensional (fun t => by
    have : f _ = 0 := f2 (v1 t)
    simp only [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at this
    simp [F, this, mul_comm _ (f v), f1]) a
  have c := mem_of_tendsto_inv_prime_pow_smul (W'.comap (LinearMap.applyₗ v ∘ₗ π.toLinearMap)) ((Tendsto.sub a (isLog_algebraMap b)).congr fun k => (smul_sub ..).symm) fun k => by rw [← map_pow]; simpa [-map_pow, map_pow π] using v1 _
  have d := pow_apply_sub_pow_smul_mem (e := F A - β) (sub_mem (mem_subalgebra_of_laL a _ s') (Subalgebra.algebraMap_mem _ β)) (v := v) (by simpa [sub_smul] using c) t
  rw [← map_pow, W'.sub_mem_iff_right v3.2] at d
  rwa [← sub_eq_zero.1 (eq_zero_of_pow_eq_zero (by_contra fun o => v2 ((W'.smul_mem_iff o).1 d)))]
end ProPGrothendieck.SO.F
