import Gln.GaussianModel.AllRanks.ShtukaField.LatticeEquidistribution
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix Function

variable {n N N' p q : ℕ} {g g' : GL (Fin n) 𝔸} {M : Matrix (Fin n) (Fin n) ℤ} {α α' : Fin n → ℤ}

structure Refines (N : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (g g' : GL (Fin n) 𝔸) : Prop where
  integral : finiteGL g ∈ integralGL _
  integral' : finiteGL g' ∈ integralGL _
  real_eq : (realGL g').1 * M.map (↑) = (realGL g).1
  congr (i j) : ((finiteGL g').1 * M.map (↑) - (finiteGL g).1 : Matrix (Fin n) (Fin n) 𝔸f) i j ∈ multiples N

structure Cyclic (p q : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (α α' : Fin n → ℤ) : Prop where
  prime : p.Prime
  power : ∃ k, q = p ^ k
  det_eq : M.det.natAbs = q
  vecMul_eq : α' ᵥ* M = q • α
  unit : ∃ i, ¬(p : ℤ) ∣ α' i

theorem finite_address_eq (g : GL (Fin n) 𝔸) (t) : finite (address g t) = (finiteGL g).1 *ᵥ ratToFinite t := finite_mulVec ..
theorem real_address (g : GL (Fin n) 𝔸) (t) : (real (address g t)).ofLp = (realGL g).1 *ᵥ (t ·) := congrArg _ (real_mulVec ..)

theorem density_of_integral (h : finiteGL g ∈ integralGL _) : density g = |(realGL g).1.det|⁻¹ := by
  rw [← absDet_joinGL _ h, joinGL_parts, density]

namespace Refines
variable (r : Refines N M g g')
include r

theorem mono (d : N' ∣ N) : Refines N' M g g' := ⟨r.1, r.2, r.3, fun i j => multiples_le_of_dvd d (r.4 i j)⟩

theorem density_eq : density g' = M.det.natAbs * density g := by
  have e : (realGL g).1.det = (realGL g').1.det * M.det := by rw [← r.real_eq, det_mul, Int.cast_det]
  have := right_ne_zero_of_mul (e ▸ (realGL g).det_ne_zero)
  rw [density_of_integral r.1, density_of_integral r.2, e, abs_mul, Nat.cast_natAbs, Int.cast_abs]; field_simp

theorem address_eq {t c} (m : ratToFinite t ∈ lattice _ c) : ∃ y ∈ lattice _ (N * c), address g' (M.map (↑) *ᵥ t) = address g t + 𝔸.vec 0 y := by
  refine ⟨_, mulVec_mem_lattice r.congr m, ext_parts (WithLp.ofLp_injective _ ?_) ?_⟩
  · rw [map_add, real_vec, add_zero, real_address, real_address, ← r.real_eq, ← mulVec_mulVec]; congr 1; ext; simp [mulVec, dotProduct]
  · rw [map_add, finite_vec, finite_address_eq, finite_address_eq, sub_mulVec, add_sub_cancel, ← mulVec_mulVec]; congr 1; ext; simp [mulVec, dotProduct]

end Refines

theorem ratToFinite_mem_lattice_inv_iff_exists {t : Fin n → ℚ} : ratToFinite t ∈ lattice _ (N : ℚ)⁻¹ ↔ ∃ m : Fin n → ℤ, (fun i => (N : ℚ)⁻¹ * m i) = t := by
  rw [ratToFinite_mem_lattice, Classical.skolem]; simp only [funext_iff]

namespace Cyclic
variable (c : Cyclic p q M α α')
include c

theorem pos : 0 < q := let ⟨_, e⟩ := c.power; e ▸ pow_pos c.prime.pos _

theorem dotProduct_eq {R : Type} [CommRing R] (t : Fin n → R) : (Int.cast <| α' ·) ⬝ᵥ M.map (↑) *ᵥ t = q * (Int.cast <| α ·) ⬝ᵥ t := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]; congr 1; ext i
  simpa [vecMul, dotProduct] using congr(($c.vecMul_eq i : R))

theorem exists_cosets : ∃ (f : Fin q → Fin n → ℤ) (b : Fin q → ℤ), (∀ a, α' ⬝ᵥ f a = a + q * b a) ∧ ∀ z, ∃ a t, f a + M *ᵥ t = z := by
  obtain ⟨i, h⟩ := c.unit
  obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (α' i) := by
    obtain ⟨k, rfl⟩ := c.power; push_cast; exact ((Nat.prime_iff_prime_int.1 c.prime).coprime_iff_not_dvd.2 h).pow_left
  let f (a : Fin q) : Fin n → ℤ := Pi.single i (v * a)
  have dot (a) : α' ⬝ᵥ f a = a + q * -(u * a) := by rw [dotProduct_single]; linear_combination a * e
  have inj : Injective M.mulVecLin := (injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_mulVec_eq_zero (Int.natAbs_pos.1 (c.det_eq ▸ c.pos))
  have card : Nat.card (_ ⧸ LinearMap.range M.mulVecLin) = q := by
    rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ inj), ← c.det_eq, ← LinearMap.det_toLin' M]; rfl
  have := Nat.finite_of_card_ne_zero (card ▸ c.pos.ne')
  have : Injective fun a => (LinearMap.range M.mulVecLin).mkQ (f a) := fun a b e => by
    obtain ⟨t, e⟩ := (Submodule.Quotient.eq _).1 e
    have : α' ⬝ᵥ M.mulVecLin t = q * α ⬝ᵥ t := c.dotProduct_eq t
    rw [e, dotProduct_sub, dot, dot] at this
    exact Fin.ext ((Nat.modEq_of_dvd ⟨u * b - u * a - α ⬝ᵥ t, by linarith⟩).eq_of_lt_of_lt a.2 b.2)
  refine ⟨f, _, dot, fun z => ?_⟩
  obtain ⟨a, e⟩ := (this.bijective_of_nat_card_le (by simp [card])).2 (Submodule.mkQ _ z)
  obtain ⟨t, e⟩ := (Submodule.Quotient.eq _).1 e.symm
  exact ⟨a, t, add_eq_of_eq_sub' e⟩

theorem exists_clusters (h : ¬p ∣ N) : ∃ (f : Fin q → Fin n → ℚ) (b : Fin q → ℤ), (∀ a, ratToFinite (f a) ∈ lattice _ (N : ℚ)⁻¹) ∧
    (∀ a (t : Fin n → ℚ), (Int.cast <| α' ·) ⬝ᵥ (f a + M.map (↑) *ᵥ t) = a + q * ((Int.cast <| α ·) ⬝ᵥ t + b a)) ∧
    Set.InjOn (fun z : Fin q × (Fin n → ℚ) => f z.1 + M.map (↑) *ᵥ z.2) {z : Fin q × _ | ratToFinite z.2 ∈ lattice _ (N : ℚ)⁻¹} ∧
    ∀ z, ratToFinite z ∈ lattice _ (N : ℚ)⁻¹ → ∃ t, ratToFinite t ∈ lattice _ (N : ℚ)⁻¹ ∧ ∃ a, f a + M.map (↑) *ᵥ t = z := by
  obtain ⟨f, b, dot, onto⟩ := c.exists_cosets
  have z : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun e => h (e ▸ dvd_zero _)
  have co : q.Coprime N := let ⟨_, e⟩ := c.power; e ▸ (c.prime.coprime_iff_not_dvd.2 h).pow_left _
  have e (a) (t : Fin n → ℚ) : (Int.cast <| α' ·) ⬝ᵥ ((fun i => (f a i : ℚ)) + M.map (↑) *ᵥ t) = a + q * ((Int.cast <| α ·) ⬝ᵥ t + b a) := by
    have : (Int.cast <| α' ·) ⬝ᵥ (fun i => (f a i : ℚ)) = a + q * b a := by simpa [dotProduct] using congr(($(dot a) : ℚ))
    rw [dotProduct_add, c.dotProduct_eq, this]; ring
  refine ⟨(f · ·), b, fun a => ratToFinite_mem_lattice_inv_iff_exists.2 ⟨N • f a, by simp [z]⟩, e, ?_, fun _ x => ?_⟩
  · rintro ⟨a, t⟩ x ⟨a', t'⟩ x' k
    obtain rfl : a = a' := by
      obtain ⟨m, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 x; obtain ⟨m', rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 x'
      have d (m : Fin n → ℤ) : (Int.cast <| α ·) ⬝ᵥ (fun i => (N : ℚ)⁻¹ * m i) = (α ⬝ᵥ m : ℤ) / N := by simp [dotProduct, Finset.sum_div, inv_mul_eq_div, mul_div_assoc]
      have := congr((Int.cast <| α' ·) ⬝ᵥ $k)
      simp only [e, d] at this
      refine Fin.ext ((Nat.modEq_of_dvd (co.isCoprime.dvd_of_dvd_mul_left ⟨α ⬝ᵥ m - α ⬝ᵥ m' + N * (b a - b a'), ?_⟩)).eq_of_lt_of_lt a.2 a'.2)
      field_simp at this; qify; linarith
    refine congrArg _ (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ?_) (add_left_cancel k))
    rw [← Int.cast_det]; exact Ne.isUnit (Int.cast_ne_zero.2 (Int.natAbs_pos.1 (c.det_eq ▸ c.pos)))
  obtain ⟨m, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 x
  obtain ⟨u, v, k⟩ : IsCoprime M.det N := Int.isCoprime_iff_nat_coprime.2 (c.det_eq ▸ co)
  obtain ⟨a, t, s⟩ := onto (v • m)
  have : (N : ℤ) • f a + M *ᵥ ((N : ℤ) • t + u • M.adjugate *ᵥ m) = m := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    linear_combination (norm := module) (N : ℤ) • s + k • m
  generalize (N : ℤ) • t + u • M.adjugate *ᵥ m = y at this
  refine ⟨_, ratToFinite_mem_lattice_inv_iff_exists.2 ⟨y, rfl⟩, a, ?_⟩
  ext; simp [← this, mulVec, dotProduct, mul_add, z, Finset.mul_sum, mul_left_comm]

end Cyclic

end Grand.Far
