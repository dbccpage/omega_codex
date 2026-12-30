import Gln.GaussianModel.AllRanks.TestFunctions.Basic
import Gln.GaussianModel.AllRanks.TestFunctions.Ideles

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸
open Matrix hiding vec

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℕ} {A B : ℝ}

structure LevelSeminormBound (L : (κ → 𝔸) → ι → 𝔸) (D : ℕ) (A : ℝ) : Prop where
  ne_zero : D ≠ 0
  one_le : 1 ≤ A
  level {E : Type} [Zero E] {f : (ι → 𝔸) → E} {N} : HasLevel f N → HasLevel (fun x => f (L x)) (D * N)
  decays {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (ι → 𝔸) → E} {k M} : Decays k M f → Decays k (A ^ k * M) fun x => f (L x)

theorem norm_le_sum_abs (u : Euc ι) : ‖u‖ ≤ ∑ i, |u i| := le_of_sq_le_sq (by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem norm_realMap_le {P : Matrix ι κ 𝔸} (h : ∀ i j, |(P i j).1| ≤ A) (u) : ‖realMap P u‖ ≤ Fintype.card ι * Fintype.card κ * A * ‖u‖ := by
  refine (norm_le_sum_abs _).trans (le_trans (b := ∑ _ : ι, ∑ _ : κ, A * ‖u‖) ?_ (by simp [mul_assoc]))
  exact Finset.sum_le_sum fun i _ => norm_sum_le_of_le (E := ℝ) _ fun j _ => norm_mul_le_of_le (h i j) (PiLp.norm_apply_le u j)

namespace LevelSeminormBound

variable {L : (κ → 𝔸) → ι → 𝔸} {φ : Test ι E} {ψ : Test κ E}

theorem isTest (d : LevelSeminormBound L D A) (φ : Test ι E) : IsTest fun x => φ (L x) := (d.level φ.hasLevel).isTest fun k => ⟨_, d.decays (φ.decays k)⟩
theorem dvd (d : LevelSeminormBound L D A) (e : ∀ x, ψ x = φ (L x)) : ψ.level ∣ D * φ.level := HasLevel.dvd (funext e ▸ d.level φ.hasLevel)
theorem le (d : LevelSeminormBound L D A) (e : ∀ x, ψ x = φ (L x)) (k) : ψ.seminorm k ≤ A ^ k * φ.seminorm k := Decays.le (funext e ▸ d.decays (φ.decays k))

theorem gauge_le (d : LevelSeminormBound L D A) (e : ∀ x, ψ x = φ (L x)) (k) : ψ.gauge k ≤ (D * A) ^ k * φ.gauge k :=
  (Test.gauge_le (d.dvd e) (by simp [d.ne_zero]) (d.le e k)).trans_eq (by simp only [Test.gauge]; push_cast; ring)

theorem pos (d : LevelSeminormBound L D A) : 0 < D * A := mul_pos (mod_cast d.ne_zero.bot_lt) (one_pos.trans_le d.one_le)

theorem of_matrix {P : Matrix ι κ 𝔸} {Q : Matrix κ ι 𝔸} (e : ∀ x, Q *ᵥ P *ᵥ x = x) (n : D ≠ 0)
    (p : ∀ i j, (P i j).2 ∈ multiples (D : ℚ)⁻¹) (q : ∀ i j, (Q i j).2 ∈ multiples (D : ℚ)⁻¹) (a : 1 ≤ A) (b : 1 ≤ B)
    (r : ∀ u, ‖realMap P u‖ ≤ B * ‖u‖) (s : ∀ u, ‖realMap Q u‖ ≤ A * ‖u‖) : LevelSeminormBound (P *ᵥ ·) D (A * B) where
  ne_zero := n
  one_le := one_le_mul_of_one_le_of_one_le a b
  level h := by
    refine ⟨mul_ne_zero n h.ne_zero, fun {x} z => ?_, fun {x y} c d => h.periodic (by simp only [real_mulVec, c]) ?_⟩
    · rw [← e x, finite_mulVec, Nat.cast_mul, mul_inv]; exact mulVec_mem_lattice q (h.support z)
    · simpa [finite_mulVec, mulVec_sub, n] using mulVec_mem_lattice (A := P.map Prod.snd) p d
  decays h y := by
    simp only [mulVec_vec]
    refine (h _).linear (realMap P) a b r fun u => le_trans ?_ (s _)
    have := congrArg real (e (vec u 0))
    simp only [real_mulVec, real_vec] at this
    rw [this]

theorem of_entries {P : Matrix ι κ 𝔸} {Q : Matrix κ ι 𝔸} (e : ∀ x, Q *ᵥ P *ᵥ x = x) (n : D ≠ 0)
    (p : ∀ i j, (P i j).2 ∈ multiples (D : ℚ)⁻¹ ∧ |(P i j).1| ≤ A) (q : ∀ i j, (Q i j).2 ∈ multiples (D : ℚ)⁻¹ ∧ |(Q i j).1| ≤ A) :
    LevelSeminormBound (P *ᵥ ·) D (max 1 (Fintype.card ι * Fintype.card κ * A) ^ 2) := by
  rw [sq]
  exact of_matrix e n (p · · |>.1) (q · · |>.1) (le_max_left ..) (le_max_left ..) (fun u => by grw [norm_realMap_le (p · · |>.2), ← le_max_right])
    fun u => by grw [norm_realMap_le (q · · |>.2), ← le_max_right, mul_comm (Fintype.card κ : ℝ)]

variable (ι κ) in
theorem uniform {K : Set 𝔸} (c : IsCompact K) : ∃ D ≠ 0, ∃ A ≥ 1, ∀ (P : Matrix ι κ 𝔸) (Q : Matrix κ ι 𝔸), (∀ x, Q *ᵥ P *ᵥ x = x) →
    (∀ i j, P i j ∈ K) → (∀ i j, Q i j ∈ K) → LevelSeminormBound (P *ᵥ ·) D A := by
  obtain ⟨D, n, d⟩ := (divisible_ne_zero.and (eventually_subset_multiples (c.image continuous_snd))).exists
  obtain ⟨A, a⟩ := c.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact ⟨D, n, _, one_le_pow₀ (le_max_left ..), fun P Q e p q => of_entries (A := A) e n (fun i j => ⟨d _ ⟨_, p i j, rfl⟩, a _ (p i j)⟩) fun i j => ⟨d _ ⟨_, q i j, rfl⟩, a _ (q i j)⟩⟩

theorem family {X : Type*} [TopologicalSpace X] {K : Set X} (c : IsCompact K) {P : X → Matrix ι κ 𝔸} {Q : X → Matrix κ ι 𝔸} (p : Continuous P) (q : Continuous Q)
    (e : ∀ t x, Q t *ᵥ P t *ᵥ x = x) : ∃ D ≠ 0, ∃ A ≥ 1, ∀ t ∈ K, LevelSeminormBound (P t *ᵥ ·) D A := by
  obtain ⟨D, n, A, a, h⟩ := uniform ι κ (isCompact_iUnion fun i => isCompact_iUnion fun j => (c.image (p.matrix_elem i j)).union (c.image (q.matrix_elem j i)))
  exact ⟨D, n, A, a, fun t m => h _ _ (e t) (fun i j => Set.mem_iUnion₂.2 ⟨i, j, .inl ⟨t, m, rfl⟩⟩) fun j i => Set.mem_iUnion₂.2 ⟨i, j, .inr ⟨t, m, rfl⟩⟩⟩

theorem of_linear (L : (κ → 𝔸) →ₗ[𝔸] ι → 𝔸) (h : ∃ M : (ι → 𝔸) →ₗ[𝔸] κ → 𝔸, ∀ x, M (L x) = x) : ∃ D A, LevelSeminormBound L D A := by
  classical
  obtain ⟨M, e⟩ := h
  obtain ⟨D, -, A, -, h⟩ := family (isCompact_singleton (x := ())) (continuous_const (y := LinearMap.toMatrix' L)) (continuous_const (y := LinearMap.toMatrix' M))
    (by simp only [LinearMap.toMatrix'_mulVec, e, implies_true])
  exact ⟨D, A, by simpa only [LinearMap.toMatrix'_mulVec] using h () rfl⟩

theorem of_compact [DecidableEq ι] {K : Set (GL ι 𝔸)} (c : IsCompact K) : ∃ D ≠ 0, ∃ A ≥ 1, ∀ g ∈ K, LevelSeminormBound (g⁻¹.1 *ᵥ ·) D A :=
  family c Units.continuous_coe_inv Units.continuous_val fun g => (mulEquiv g).right_inv

theorem of_unit [DecidableEq ι] (g : GL ι 𝔸) : ∃ D A, LevelSeminormBound (g.1 *ᵥ ·) D A := of_linear g.1.mulVecLin ⟨g⁻¹.1.mulVecLin, (mulEquiv g).left_inv⟩

theorem of_integral [DecidableEq ι] {g : GL ι 𝔸} (h : finiteGL g ∈ integralGL ι) :
    LevelSeminormBound (g.1 *ᵥ ·) 1 (max 1 ‖realMap g⁻¹.1‖ * max 1 ‖realMap g.1‖) := by
  have := mem_integralGL.1 h
  refine of_matrix (Q := g⁻¹.1) (mulEquiv g).left_inv one_ne_zero ?_ ?_ (le_max_left ..) (le_max_left ..)
    ((realMap g.1).le_of_opNorm_le (le_max_right ..)) ((realMap g⁻¹.1).le_of_opNorm_le (le_max_right ..)) <;> simp only [Nat.cast_one, _root_.inv_one, mem_multiples_one]
  exacts [this.1, this.2]

theorem of_idele {a : 𝔸ˣ} (n : D ≠ 0) (p : a.1.2 ∈ multiples (D : ℚ)⁻¹) (q : a⁻¹.1.2 ∈ multiples (D : ℚ)⁻¹) :
    LevelSeminormBound (fun x : ι → 𝔸 => a.1 • x) D (max 1 |a⁻¹.1.1| * max 1 |a.1.1|) := by
  classical
  have k (a : 𝔸ˣ) (u) : ‖realMap (GeneralLinearGroup.scalar ι a).1 u‖ ≤ max 1 |a.1.1| * ‖u‖ := by
    rw [← real_vec u 0, ← real_mulVec, scalar_mulVec, real_smul, norm_smul]; gcongr; simp
  have m {a : 𝔸ˣ} (p : a.1.2 ∈ multiples (D : ℚ)⁻¹) (i j : ι) : (diagonal (fun _ => a.1) i j).2 ∈ multiples (D : ℚ)⁻¹ := by
    by_cases e : i = j <;> simp [e, p]
  simpa only [scalar_mulVec] using of_matrix (by simp only [scalar_mulVec, smul_smul, a.inv_mul, one_smul, implies_true]) n
    (P := (GeneralLinearGroup.scalar ι a).1) (Q := (GeneralLinearGroup.scalar ι a⁻¹).1) (m p) (m q) (le_max_left ..) (le_max_left ..) (k a) (k a⁻¹)

theorem of_equiv (e : ι ≃ κ) : LevelSeminormBound (fun x : κ → 𝔸 => x ∘ e) 1 1 where
  ne_zero := one_ne_zero
  one_le := le_rfl
  level h := by
    rw [one_mul]
    exact ⟨h.ne_zero, fun n => mem_lattice.2 (e.surjective.forall.2 (mem_lattice.1 (h.support n))),
      fun a b => h.periodic (PiLp.ext fun i => congr($a (e i))) fun i => b (e i)⟩
  decays h y := by
    have := (h (y ∘ e)).linear (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).toLinearIsometry.toContinuousLinearMap le_rfl le_rfl (by simp) (by simp)
    rwa [mul_one] at this

end LevelSeminormBound

end Grand.Test
