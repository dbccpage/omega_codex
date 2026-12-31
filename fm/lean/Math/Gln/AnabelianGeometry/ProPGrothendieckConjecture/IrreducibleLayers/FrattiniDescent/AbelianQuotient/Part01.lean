import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.UnipotentTranslates

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem add_le_order_matrix_mul {I A : Type} [CommRing A] {r : ℕ} {x y : Matrix (Fin r) (Fin r) (MvPowerSeries I A)} {m n : ℕ} (a : ∀ i j, m ≤ (x i j).order) (b : ∀ i j, n ≤ (y i j).order) (i j) :
    (m + n : ℕ) ≤ ((x * y) i j).order := le_order fun s o => by
  rw [mul_apply, map_sum]
  exact Finset.sum_eq_zero fun k _ => coeff_of_lt_order (o.trans_le ((Nat.cast_add m n).trans_le ((add_le_add (a i k) (b k j)).trans le_order_mul)))
variable {p : ℕ} [Fact p.Prime] {I K N : Type} [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] [Group N] {r : ℕ} (ρ : N →* Matrix (Fin r) (Fin r) K)
  {d : K} (a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (d0 : d ≠ 0) (ha : ∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order)
include d0 ha in
theorem commute_of_commute_on_normal_subgroup [TopologicalSpace N] [IsTopologicalGroup N] (ca : ∀ k, Continuous (a · k)) (M : Subgroup N) [nM : M.Normal]
    (z : ∀ φ : N → ℂ_[p], Continuous φ → (∀ m ∈ M, φ m = 0) → (∀ g h, φ (g * h) = φ g + φ h) → φ = 0) (b : Matrix (Fin r) (Fin r) K) (hb : ∀ m ∈ M, ρ m * b = b * ρ m) (g : N) : ρ g * b = b * ρ g := by
  classical
  let μ : Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p]) →+* Matrix (Fin r) (Fin r) K := (algebraMap _ K).mapMatrix
  have inj : Function.Injective μ := map_injective (IsFractionRing.injective _ K)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries I ℚ_[p])) fun i : Fin r × Fin r => b i.1 i.2
  choose y hy using hc
  have c0 : algebraMap _ K c.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
  obtain ⟨y, hy⟩ : ∃ y, μ y = algebraMap _ K c.1 • b := ⟨of fun i j => y (i, j), Matrix.ext fun i j => (hy (i, j)).trans (Algebra.smul_def _ _)⟩
  generalize algebraMap _ K c.1 = c at c0 hy
  have h1 : ∀ u k, μ (a u k) = d • (ρ u - 1) ^ k := fun u k => (ha u k).1.symm
  let α (u) := a u 1 + a u 0
  have h2 : ∀ u, μ (α u) = d • ρ u := fun u => by rw [map_add, h1, h1, ← smul_add]; simp
  have iv : ∀ u, ρ u * ρ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have e : ∀ g h x x', ρ h * μ x * ρ h⁻¹ = μ x' → α (g * h) * x * α (g * h)⁻¹ = α g * x' * α g⁻¹ := fun g h x x' o => inj (by
    simp only [map_mul, h2, ← o, _root_.mul_inv_rev, smul_mul_assoc, mul_smul_comm, mul_assoc])
  have y0 : μ (a 1 0 * y * a 1 0) = (d * d * c) • b := by simp [h1, hy, smul_smul, mul_comm, mul_left_comm]
  have key : α g * (a 1 0 * y * a 1 0) * α g⁻¹ = α 1 * (a 1 0 * y * a 1 0) * α 1⁻¹ := Matrix.ext fun i j => MvPowerSeries.ext fun s => (algebraMap ℚ_[p] ℂ_[p]).injective <| by
    let Φ (x : Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (g : N) := algebraMap ℚ_[p] ℂ_[p] (coeff s ((α g * x * α g⁻¹) i j))
    have e' : ∀ g h x x', ρ h * μ x * ρ h⁻¹ = μ x' → Φ x (g * h) = Φ x' g := fun g h x x' o => by simp only [Φ, e g h x x' o]
    have cα : Continuous α := (ca 1).add (ca 0)
    have cΦ : ∀ x, Continuous (Φ x) := fun x => (continuous_algebraMap _ _).comp ((WithPiTopology.continuous_coeff _ s).comp (((cα.matrix_mul continuous_const).matrix_mul (cα.comp continuous_inv)).matrix_elem i j))
    have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun (t : Fin r × Fin r × Finset.HasAntidiagonal.antidiagonal s) g => algebraMap ℚ_[p] ℂ_[p] (coeff t.2.2.1.2 (α g i t.1 * α g⁻¹ t.2.1 j)))
    refine apply_eq_apply_one_of_unipotent_translates (Φ (a 1 0 * y * a 1 0)) (Submodule.span ℂ_[p] (Set.range fun (t : Fin r × Fin r × Finset.HasAntidiagonal.antidiagonal s) g => algebraMap ℚ_[p] ℂ_[p] (coeff t.2.2.1.2 (α g i t.1 * α g⁻¹ t.2.1 j))))
      ⟨⟨⟨{φ | Continuous φ ∧ ∀ m ∈ M, φ m = 0}, fun u v => ⟨u.1.add v.1, fun m o => by simp [u.2 m o, v.2 m o]⟩⟩, continuous_const, fun _ _ => rfl⟩, fun t φ u => ⟨u.1.const_smul t, fun m o => by simp [u.2 m o]⟩⟩
      (fun h => ?_) (s.degree + 1) (fun h => ⟨fun m n => Φ (a h m * y * a h⁻¹ n), congrArg Φ (inj (by simp [h1])), fun m n u => ?_, fun m n o => funext fun u => ?_⟩) (fun h => ⟨?_, fun m o => ?_⟩) (fun φ o => z φ o.1 o.2) g
    · rw [funext fun u => e' u h _ (α h * y * α h⁻¹) (by simp [h1, h2])]
      generalize α h * y * α h⁻¹ = x
      rw [show Φ x = ∑ l, ∑ k, ∑ t ∈ Finset.HasAntidiagonal.antidiagonal s, algebraMap ℚ_[p] ℂ_[p] (coeff t.1 (x k l)) • fun g => algebraMap ℚ_[p] ℂ_[p] (coeff t.2 (α g i k * α g⁻¹ l j)) from funext fun u => by
        simp only [Φ, mul_apply, Finset.sum_mul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm (α u i k), mul_assoc, coeff_mul, map_sum]
        simp only [map_mul]]
      exact sum_mem fun l _ => sum_mem fun k _ => sum_mem fun t o => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l, ⟨t, o⟩), rfl⟩)
    · refine (e' u h _ (a h m * y * a h⁻¹ n + a h (m + 1) * y * a h⁻¹ n + a h m * y * a h⁻¹ (n + 1) + a h (m + 1) * y * a h⁻¹ (n + 1)) ?_).trans (by simp only [Φ, mul_add, add_mul, Matrix.add_apply, map_add])
      simp only [map_add, map_mul, h1, pow_succ' _ m, pow_succ _ n, smul_mul_assoc, mul_smul_comm, ← smul_add]
      generalize (ρ h - 1) ^ m = v
      generalize (ρ h⁻¹ - 1) ^ n = w
      congr 2
      noncomm_ring
    · have := add_le_order_matrix_mul (add_le_order_matrix_mul (x := α u) (m := 0) (fun _ _ => zero_le) (add_le_order_matrix_mul (add_le_order_matrix_mul (y := y) (n := 0) (ha h m).2 fun _ _ => zero_le) (ha h⁻¹ n).2)) (y := α u⁻¹) (n := 0) (fun _ _ => zero_le) i j
      exact (congrArg _ (coeff_of_lt_order ((Nat.cast_lt.2 (by omega)).trans_le this))).trans (map_zero _)
    · exact ((cΦ _).comp (continuous_mul_const h)).sub continuous_const
    · show Φ _ (m * h) - _ = 0
      rw [show m * h = h * (h⁻¹ * m * h) by group, e' h _ _ (a 1 0 * y * a 1 0) (by rw [y0, mul_smul_comm, hb _ (nM.conj_mem' m o h), smul_mul_assoc, mul_assoc b, iv, mul_one]), sub_self]
  generalize a 1 0 * y * a 1 0 = x at key y0
  have k := congrArg (fun x => μ x * ρ g) key
  simp only [map_mul μ, y0, h2, inv_one, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, ← map_mul ρ, inv_mul_cancel] at k
  simpa [d0, c0] using k
end ProPGrothendieck.IR
