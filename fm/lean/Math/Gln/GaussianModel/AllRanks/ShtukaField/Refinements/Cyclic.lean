import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Defs
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.Defs

namespace Grand.Far
open Filter Topology 𝔸 Matrix Function NumberField

variable {F : Type} [Field F] [NumberField F] {𝔭 : FPrime F} {n N q : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {α α' : Fin n → 𝓞 F}

structure FCyclic (𝔭 : FPrime F) (q : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (α α' : Fin n → 𝓞 F) : Prop where
  power : ∃ k, q = (𝔭.p : ℕ) ^ k
  det_eq : M.det.natAbs = q
  vecMul_eq : α' ᵥ* M.map (↑) = q • α
  unit : ∃ i, 𝔭.res (α' i) ≠ 0

theorem site_mem_ring (α : Fin n → 𝓞 F) (h : ¬(𝔭.p : ℕ) ∣ N) {t : Fin n → ℚ} (m : ratToFinite t ∈ lattice _ (N : ℚ)⁻¹) : ∑ i, t i * (α i : F) ∈ 𝔭.ring := by
  obtain ⟨m, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 m
  refine sum_mem fun i _ => mul_mem ?_ (𝔭.coe_mem _)
  push_cast
  exact mul_mem (𝔭.mem_ring.2 (by simp [Padic.norm_natCast_eq_one_iff.2 (𝔭.p.2.coprime_iff_not_dvd.2 h)])) (intCast_mem ..)

namespace FCyclic
variable (c : FCyclic 𝔭 q M α α')
include c

omit [NumberField F] in
theorem pos : 0 < q := let ⟨_, e⟩ := c.power; e ▸ pow_pos 𝔭.p.2.pos _

theorem exists_cyclic : ∃ a a', Cyclic 𝔭.p q M a a' ∧ ∀ i, ∃ e ∈ 𝔭.ring, (α' i : F) = a' i + q * e := by
  obtain ⟨k, power⟩ := c.power
  choose m _ e mem eq using fun i => FPrime.exists_nat (𝔭.coe_mem (α' i)) (k + 1)
  have (j : Fin n) : (q : ℤ) ∣ ∑ i, m i * M i j := by
    have : ((∑ i, m i * M i j : ℤ) : F) = q * (α j - ∑ i, (𝔭.p : ℕ) * e i * M i j) := by
      have : ∑ i, (α' i : F) * M i j = q * α j := by simpa [vecMul, dotProduct] using congr(algebraMap _ F ($c.vecMul_eq j))
      rw [mul_sub, ← this, Finset.mul_sum, ← Finset.sum_sub_distrib]; push_cast [eq, power]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [power, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd, ← map_intCast 𝔭.hom, this, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (𝔭.mem_ring.1 (sub_mem (𝔭.coe_mem _)
      (sum_mem fun i _ => mul_mem (mul_mem (natCast_mem ..) (mem i)) (intCast_mem ..))))).trans (by simp [power])
  choose a div using this
  refine ⟨a, (m ·), ⟨𝔭.p.2, c.power, c.det_eq, funext fun j => (div j).trans (by simp), c.unit.imp fun i u d => u ?_⟩,
    fun i => ⟨_, mul_mem (natCast_mem _ (𝔭.p : ℕ)) (mem i), by push_cast [eq, power]; ring⟩⟩
  rw [𝔭.res_eq, (FPrime.residue_eq_iff (𝔭.coe_mem _) (natCast_mem _ (m i))).2 ⟨_, mul_mem (natCast_mem _ q) (mem i), by push_cast [eq, power]; ring⟩]
  simpa [ZMod.natCast_eq_zero_iff] using Int.natCast_dvd_natCast.1 d

theorem exists_clusters (h : ¬(𝔭.p : ℕ) ∣ N) : ∃ f : Fin q → Fin n → ℚ, (∀ a, ratToFinite (f a) ∈ lattice _ (N : ℚ)⁻¹) ∧
    (∀ a, ∃ e ∈ 𝔭.ring, ∑ i, f a i * (α' i : F) = (a : ℕ) + q * e) ∧
    Set.InjOn (fun z : Fin q × (Fin n → ℚ) => f z.1 + M.map (↑) *ᵥ z.2) {z : Fin q × _ | ratToFinite z.2 ∈ lattice _ (N : ℚ)⁻¹} ∧
    ∀ z, ratToFinite z ∈ lattice _ (N : ℚ)⁻¹ → ∃ t, ratToFinite t ∈ lattice _ (N : ℚ)⁻¹ ∧ ∃ a, f a + M.map (↑) *ᵥ t = z := by
  obtain ⟨β, β', c, near⟩ := c.exists_cyclic
  choose e mem eq using near
  obtain ⟨f, b, int, dot, rest⟩ := c.exists_clusters h
  refine ⟨f, int, fun a => ⟨b a + ∑ i, f a i * e i, add_mem (intCast_mem ..) (sum_mem fun i _ => mul_mem ?_ (mem i)), ?_⟩, rest⟩
  · simpa [Pi.single_apply] using site_mem_ring (Pi.single i (1 : 𝓞 F)) h (int a)
  have : ∑ i, (β' i : F) * f a i = (a : ℕ) + q * b a := by simpa [dotProduct] using congr(($(dot a 0) : F))
  rw [mul_add, ← add_assoc, ← this, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [eq]; ring

end FCyclic

theorem exists_cluster_vectors (g : GL (Fin n) 𝔸) {K : Set (Fin n → 𝔸)} (k : IsCompact K) (z : N ≠ 0) : ∃ Y : Set (Fin n → ℚ), Y.Finite ∧
    ∀ {N' M g'}, Refines N' M g g' → ∀ f, ∃ s, ratToFinite s ∈ lattice _ (N : ℚ)⁻¹ ∧
      ∀ t, address g' (f + M.map (↑) *ᵥ t) ∈ K → ratToFinite t ∈ lattice _ (N : ℚ)⁻¹ → t + s ∈ Y := by
  obtain ⟨B, h⟩ := k.exists_bound_of_continuousOn (f := fun u => (realGL g)⁻¹.1 *ᵥ (real u).ofLp) (by fun_prop)
  refine ⟨_, Set.Finite.pi' fun _ : Fin n => (Set.finite_Icc (-⌊N * (B + 1)⌋) ⌊N * (B + 1)⌋).image fun m : ℤ => (N : ℚ)⁻¹ * m, fun {_ M g'} r f => ?_⟩
  have e (t : Fin n → ℚ) : (realGL g)⁻¹.1 *ᵥ (real (address g' (f + M.map (↑) *ᵥ t))).ofLp = (realGL g)⁻¹.1 *ᵥ (real (address g' f)).ofLp + fun i => (t i : ℝ) := by
    have : (fun i => ((M.map (↑) *ᵥ t : _ → ℚ) i : ℝ)) = M.map (↑) *ᵥ fun i => (t i : ℝ) := by ext; simp [mulVec, dotProduct]
    rw [map_add, map_add, WithLp.ofLp_add, mulVec_add, real_address _ (_ *ᵥ t), this, mulVec_mulVec, mulVec_mulVec, mul_assoc, r.real_eq, Units.inv_mul, one_mulVec]
  generalize (realGL g)⁻¹.1 *ᵥ (real (address g' f)).ofLp = x at e
  refine ⟨(⌊x ·⌋), ratToFinite_mem_lattice_inv_iff_exists.2 ⟨(N * ⌊x ·⌋), by simp [z]⟩, fun t m int i => ?_⟩
  obtain ⟨j, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 int
  refine ⟨j i + N * ⌊x i⌋, abs_le.1 (Int.le_floor.2 ?_), by simp [mul_add, z]⟩
  have : |x i + (N : ℝ)⁻¹ * j i| ≤ B := by have := (norm_le_pi_norm _ i).trans (h _ m); rw [e] at this; simpa using this
  rw [← inv_mul_le_iff₀ (by positivity), Int.cast_abs, ← abs_of_nonneg (a := (N : ℝ)⁻¹) (by positivity), ← abs_mul]
  push_cast; rw [mul_add, inv_mul_cancel_left₀ (by simpa)]
  rw [abs_le] at this ⊢; constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]

end Grand.Far
