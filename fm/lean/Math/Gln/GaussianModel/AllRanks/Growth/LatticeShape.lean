import Gln.GaussianModel.AllRanks.Growth.GeneratorAction
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeEquidistribution
import Gln.GaussianModel.AllRanks.ShtukaField.FarPoints

noncomputable section

namespace Grand.Growth

open Filter Topology 𝔸 Matrix Far Finset

variable {n N : ℕ} [HasField n] {X K : ℝ} {g : GL (Fin n) 𝔸}

variable (n) in
def spread : ℝ := fdeg n * (n * genBound n)

variable (n) in
theorem one_le_spread : 1 ≤ spread n := one_le_mul_of_one_le_of_one_le (mod_cast fieldDegree_pos n) (one_le_mul_of_one_le_of_one_le (mod_cast HasField.pos n) (one_le_genBound n))

variable (n) in
def shape : ℝ := 4 * (16 * spread n * n) ^ n

variable (n) in
theorem two_le_shape : 2 ≤ shape n := by
  have : (1 : ℝ) ≤ n := mod_cast HasField.pos n
  unfold shape; linarith [one_le_pow₀ (n := n) (by nlinarith [one_le_spread n] : 1 ≤ 16 * spread n * n)]

variable (n) in
theorem one_le_shape : 1 ≤ shape n := one_le_two.trans (two_le_shape n)

structure Shaped (X : ℝ) (g : GL (Fin n) 𝔸) : Prop where
  one_le : 1 ≤ X
  integral : finiteGL g ∈ integralGL _
  le_density : X ^ n ≤ density g
  density_le : density g ≤ 2 * X ^ n
  inv_le (i j) : |(realGL g).1⁻¹ i j| ≤ shape n * X
  stable : IsStable g

omit [HasField n] in
theorem exists_bound_of_isCompact {S : Set (Fin n → 𝔸)} (c : IsCompact S) : ∀ᶠ K : ℝ in atTop, ∀ u ∈ S, ∀ i, |real u i| ≤ K := by
  obtain ⟨K, h⟩ := c.exists_bound_of_continuousOn continuous_real.continuousOn
  filter_upwards [eventually_ge_atTop K] with _ l u m i using ((PiLp.norm_apply_le (real u) i).trans (h u m)).trans l

def cube (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-⌊R⌋) ⌊R⌋

omit [HasField n] in
theorem mem_cube {z : Fin n → ℤ} : z ∈ cube n K ↔ ∀ i, |(z i : ℝ)| ≤ K := by
  simp only [cube, Fintype.mem_piFinset, mem_Icc, ← abs_le]; simp only [Int.le_floor, Int.cast_abs]

omit [HasField n] in
theorem card_cube (l : 1 ≤ K) : K ^ n ≤ #(cube n K) ∧ #(cube n K) ≤ (3 * K) ^ n := by
  have z := Int.floor_nonneg.2 (zero_le_one.trans l)
  have : (#(cube n K) : ℤ) = (2 * ⌊K⌋ + 1) ^ n := by simp [cube]; congr 1; omega
  rw [show (#(cube n K) : ℝ) = (2 * ⌊K⌋ + 1) ^ n from mod_cast this]
  constructor <;> gcongr ?_ ^ _ <;> linarith [Int.floor_le K, Int.lt_floor_add_one K]

namespace Shaped

variable (h : Shaped X g)
include h

theorem pos : 0 < X := one_pos.trans_le h.one_le

theorem abs_le (i j) : |(realGL g).1 i j| ≤ (n - 1).factorial * shape n ^ (n - 1) / X := by
  have := abs_inv_le h.inv_le i j
  rw [nonsing_inv_nonsing_inv _ (realGL g).det_ne_zero.isUnit, det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, ← density_of_integral h.integral] at this
  have ⟨_, _⟩ := And.intro h.pos (one_le_shape n)
  grw [this, ← h.le_density, mul_pow, ← mul_pow_sub_one i.pos.ne' X]; exact le_of_eq (by field_simp)

theorem abs_vector_le {t : Fin n → ℝ} (l : ∀ i, |((realGL g).1 *ᵥ t) i| ≤ K) (i) : |t i| ≤ n * (shape n * X * K) := by
  have : |((realGL g).1⁻¹ *ᵥ (realGL g).1 *ᵥ t) i| ≤ _ := abs_dotProduct_le (h.inv_le i) l
  rwa [mulVec_mulVec, nonsing_inv_mul _ (realGL g).det_ne_zero.isUnit, one_mulVec] at this

end Shaped

theorem eventually_shaped {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) : ∀ᶠ X in atTop, ∀ g, Shaped X g → P g := by
  have lim : Tendsto (·.2.1) (comap (Sigma.fst (β := fun X => {g : GL (Fin n) 𝔸 // Shaped X g})) atTop) (recedingFilter n) :=
    tendsto_recedingFilter₂ (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      squeeze_zero_norm (fun x => x.2.2.abs_le i j) (tendsto_const_nhds.div_atTop tendsto_comap)) (.of_forall (·.2.2.integral))
  exact (eventually_comap.1 (lim.eventually h)).mono fun X h g s => h ⟨X, g, s⟩ rfl

structure Boxed (N : ℕ) (K : ℝ) (w : ℝ) (ψ : ContinuousProfile n) : Prop where
  width : w⁻¹ ≤ K
  abs_le (u) : |ψ u| ≤ K
  finite_mem {u} : ψ u ≠ 0 → finite u ∈ lattice _ (N : ℚ)⁻¹
  real_le {u} : ψ u ≠ 0 → ∀ i, |real u i| ≤ K
  card_le {X : ℝ} {g : GL (Fin n) 𝔸} : Shaped X g → #(vectors g ψ) ≤ K * X ^ n
  exists_int {X : ℝ} {g : GL (Fin n) 𝔸} {t} : Shaped X g → t ∈ vectors g ψ → ∃ z ∈ cube n (K * X), (fun i => (N : ℚ)⁻¹ * z i) = t

theorem eventually_boxed (w : ℝ) (ψ : ContinuousProfile n) : ∀ᶠ N in divisible, ∀ᶠ K in atTop, Boxed N K w ψ := by
  obtain ⟨R, r⟩ := (exists_bound_of_isCompact ψ.hasCompactSupport).exists
  obtain ⟨B, b⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  filter_upwards [eventually_subset_lattice (ψ.hasCompactSupport.image continuous_finite), divisible_ne_zero] with N f ne
  replace f {u} (h : ψ u ≠ 0) := f _ ⟨u, subset_tsupport _ h, rfl⟩
  obtain ⟨A, o, big⟩ := exists_ge_ge 1 (N * (n * (shape n * R)))
  have key {X g t} (s : Shaped X g) (m : t ∈ vectors g ψ) : ∃ z ∈ cube n (A * X), (fun i => (N : ℚ)⁻¹ * z i) = t := by
    rw [mem_vectors] at m
    obtain ⟨z, rfl⟩ := ratToFinite_mem_lattice_inv_iff_exists.1 ((integralGL_mem_iff s.integral).1 (finite_address_eq g t ▸ f m))
    refine ⟨z, mem_cube.2 fun i => ?_, rfl⟩
    have := s.abs_vector_le (real_address g _ ▸ r _ (subset_tsupport _ m)) i
    simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast, abs_mul, abs_inv, Nat.abs_cast] at this
    rw [inv_mul_le_iff₀ (by positivity)] at this; nlinarith [s.pos]
  filter_upwards [eventually_ge_atTop w⁻¹, eventually_ge_atTop B, eventually_ge_atTop R, eventually_ge_atTop A, eventually_ge_atTop ((3 * A) ^ n)] with K a b' r' c d
  refine ⟨a, fun u => (b u).trans b', f, fun h i => (r _ (subset_tsupport _ h) i).trans r', fun {X g} s => ?_, fun s m => (key s m).imp fun _ h =>
    ⟨mem_cube.2 fun i => (mem_cube.1 h.1 i).trans (mul_le_mul_of_nonneg_right c s.pos.le), h.2⟩⟩
  have := s.pos
  grw [card_le_card fun t m => mem_image.2 (key s m), card_image_le, (card_cube (one_le_mul_of_one_le_of_one_le o s.one_le)).2, ← mul_assoc, mul_pow, d]

theorem exists_boxed (s : Finset (Pos × Cond n)) : ∃ N K, N ≠ 0 ∧ 1 ≤ K ∧ ∀ x ∈ s, Boxed N K x.1 x.2.1 :=
  let ⟨N, h, ne⟩ := ((s.eventually_all.2 fun x _ => eventually_boxed x.1 x.2.1).and divisible_ne_zero).exists
  let ⟨K, h, o⟩ := ((s.eventually_all.2 h).and (eventually_ge_atTop 1)).exists; ⟨N, K, ne, o, h⟩

theorem shaped_shrink [NeZero n] {Z : ℝ} (o : 1 ≤ X) (p : 0 < Z) (lo : X ^ n ≤ Z ^ n) (hi : Z ^ n ≤ 2 * X ^ n) : Shaped X (shrink n Z) := by
  have le : Z ≤ 2 * X := le_of_pow_le_pow_left₀ (NeZero.ne n) (by linarith) (by grw [hi, mul_pow, ← le_self_pow₀ one_le_two (NeZero.ne n)])
  have two := two_le_shape n
  refine ⟨o, ?_, by rwa [density_shrink p], by rwa [density_shrink p], fun i j => ?_, isStable_shrink Z⟩
  · convert one_mem (integralGL (Fin n))
    ext i j : 2; by_cases h : i = j <;> simp [shrink, p.ne', finiteGL, h]
  · rw [inv_eq_left_inv (B := Z • 1) (by ext i j; by_cases h : i = j <;> simp [shrink, p.ne', realGL, h, one_apply])]
    by_cases h : i = j <;> simp [h, abs_of_pos p] <;> nlinarith

open NumberField in
variable (n) in
theorem exists_bounded_basis : ∃ C ≥ (1 : ℝ), ∀ {X} {g : GL (Fin n) 𝔸}, Shaped X g → ∃ B : Fin (frank n) → Fin n → 𝓞 (Fld n), (∀ i, intDir (B i) ∈ linearAt g) ∧
    (∀ α ∈ linearAt g, ∃ a : Fin (frank n) → AlgebraicClosure ℚ, ∑ i, a i • intDir (B i) = α) ∧ ∀ i j, house (B i j : Fld n) ≤ C := by
  choose B mem span _ using exists_basis_linearAt (n := n)
  choose! G act using fun (Θ : Fin n → Fin n → ℤ) (h : ∃ g, HasAction g (of Θ)) => h
  obtain ⟨C, o, le⟩ := ((eventually_ge_atTop 1).and ((Fintype.piFinset fun _ : Fin n => cube n (n ^ 2 * genBound n * ((n - 1).factorial * shape n ^ (n - 1) * shape n))).eventually_all.2
    fun Θ _ => eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (house (B (G Θ) i j : Fld n)))).exists
  refine ⟨C, o, fun {X g} s => ?_⟩
  obtain ⟨Θ, h⟩ := exists_hasAction s.stable s.integral
  have h' : HasAction (G Θ) Θ := act Θ ⟨g, h⟩
  have same (c) : multAt g c = multAt (G Θ) c := by
    obtain ⟨f, rfl⟩ := exists_aeval_gen c
    simp only [← Polynomial.aeval_algHom_apply, h.multAt_gen, h'.multAt_gen]
  rw [show linearAt g = linearAt (G Θ) by ext; simp only [mem_linearAt, same]]
  exact ⟨_, mem _, span _, le Θ (Fintype.mem_piFinset.2 fun i => mem_cube.2 fun j => (h.abs_le s.abs_le s.inv_le i j).trans_eq (by have := s.pos; field_simp))⟩

end Grand.Growth
