import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Filter Topology Matrix
open scoped ComplexOrder

namespace PadicSections.G

theorem norm_geom_sum_succ_le (z : ℂ) (hz : z ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, z ^ (m + 1)‖ ≤ ‖z‖ * (‖z‖ ^ M + 1) / ‖z - 1‖ := by
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have : ∑ m ∈ Finset.range M, z ^ (m + 1) = z * ((z ^ M - 1) / (z - 1)) := by
    rw [← geom_sum_eq hz, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [this, norm_mul, norm_div, mul_div_assoc]
  gcongr
  calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖z‖ ^ M + 1 := by simp [norm_pow]

theorem tendsto_cesaro_mean_pow (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun M : ℕ => (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, z ^ (m + 1)) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases h : z = 1
  · subst h
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hM)
    field_simp
  · simp only [h, if_false]
    have hK : ∀ M : ℕ, ‖∑ m ∈ Finset.range M, z ^ (m + 1)‖ ≤ 2 / ‖z - 1‖ := by
      intro M
      refine (norm_geom_sum_succ_le z h M).trans ?_
      have hp : ‖z‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have hn : 0 ≤ ‖z - 1‖ := norm_nonneg _
      rw [div_le_div_iff_of_pos_right (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
      nlinarith [norm_nonneg z]
    have h0 : Tendsto (fun M : ℕ => (2 / ‖z - 1‖) * (1 / (M : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 / ‖z - 1‖)
    refine squeeze_zero_norm (fun M => ?_) h0
    rw [norm_mul, mul_comm]
    gcongr
    · exact hK M
    · simp


theorem tendsto_cesaro_pow_mul_ps_countP (B : Multiset ℂ) (w : ℂ) (hB : ∀ b ∈ B, ‖b * w‖ ≤ 1) :
    Tendsto (fun M : ℕ => (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, w ^ (m + 1) * PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps B (m + 1))
      atTop (𝓝 ((B.countP (fun b => b * w = 1) : ℕ) : ℂ)) := by
  induction B using Multiset.induction_on with
  | empty => simp [PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps]
  | cons a B ih =>
    have ha : ‖a * w‖ ≤ 1 := hB a (Multiset.mem_cons_self a B)
    have ih' := ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    have hc := tendsto_cesaro_mean_pow (a * w) ha
    have e : ∀ M : ℕ, (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, w ^ (m + 1) * PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps (a ::ₘ B) (m + 1)
        = (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, (a * w) ^ (m + 1)
          + (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, w ^ (m + 1) * PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps B (m + 1) := by
      intro M
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps, Multiset.map_cons, Multiset.sum_cons]
      ring
    simp_rw [e]
    rw [Multiset.countP_cons]
    convert hc.add ih' using 2
    split_ifs <;> push_cast <;> ring

theorem posSemidef_of_tendsto {n : ℕ} (S : ℕ → Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ)
    (hS : ∀ M, (S M).PosSemidef) (hT : ∀ i j, Tendsto (fun M => S M i j) atTop (𝓝 (N i j))) :
    N.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    rw [Matrix.conjTranspose_apply]
    refine tendsto_nhds_unique ((hT j i).star) ?_
    simpa only [(hS _).1.apply i j] using hT i j
  · have : Tendsto (fun M => star x ⬝ᵥ (S M *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (N *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      refine tendsto_finsetSum _ fun i _ => (tendsto_const_nhds).mul ?_
      exact tendsto_finsetSum _ fun j _ => (hT i j).mul tendsto_const_nhds
    exact ge_of_tendsto' this fun M => (hS M).dotProduct_mulVec_nonneg x


theorem key_mul_eq_one_iff_circle_div (b : ℂ) (u v : Circle) (q : ℝ) (hq : 0 < q) :
    b * (star (u : ℂ) * v / q) = 1 ↔ (q : ℂ) * ((u / v : Circle) : ℂ) = b := by
  have hu : star (u : ℂ) = (u : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; rfl
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hv0 : (v : ℂ) ≠ 0 := Circle.coe_ne_zero v
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Circle.coe_div, hu]
  constructor
  · intro h; field_simp at h ⊢; linear_combination -h
  · intro h; subst h; field_simp

theorem norm_mul_circle_div_le_one (b : ℂ) (u v : Circle) (q : ℝ) (hq : 0 < q) (hb : ‖b‖ ≤ q) :
    ‖b * (star (u : ℂ) * v / q)‖ ≤ 1 := by
  rw [norm_mul, norm_div, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe,
    Complex.norm_of_nonneg hq.le, one_mul, ← mul_div_assoc, mul_one]
  exact (div_le_one hq).mpr hb

end PadicSections.G

theorem PadicSections.G.FunctionFieldLanglands.B2.sequence_geometricBound_holds : PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.PoleOrdersPositiveDefinite := by
  intro n B B' q hq hb hA c
  let w : Fin n → Fin n → ℂ := fun i j => star (c i : ℂ) * (c j : ℂ) / (q : ℂ)
  let A : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m =>
    Matrix.of fun i j => PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps (B' i j) m - PadicSections.G.FunctionFieldLanglands.DoubleCosetMass.ps (B i j) m
  let P : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m => Matrix.of fun i j => w i j ^ m * A m i j
  have hP : ∀ m, 1 ≤ m → (P m).PosSemidef := by
    intro m hm
    have hD := (hA m hm).conjTranspose_mul_mul_same (Matrix.diagonal fun j => (c j : ℂ) ^ m)
    have hq' : (0 : ℝ) ≤ (q ^ m)⁻¹ := by positivity
    have h2 := hD.smul hq'
    convert h2 using 1
    ext i j
    simp only [P, A, w, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul, Complex.real_smul, Pi.star_apply, star_pow, div_pow, mul_pow]
    push_cast
    ring
  let S : ℕ → Matrix (Fin n) (Fin n) ℂ := fun M => (1 / (M : ℝ)) • ∑ m ∈ Finset.range M, P (m + 1)
  have hS : ∀ M, (S M).PosSemidef := fun M =>
    (Matrix.posSemidef_sum _ fun m _ => hP (m + 1) (Nat.le_add_left 1 m)).smul (by positivity)
  refine PadicSections.G.posSemidef_of_tendsto S _ hS fun i j => ?_
  have h1 := PadicSections.G.tendsto_cesaro_pow_mul_ps_countP (B' i j) (w i j) fun b hb' =>
    PadicSections.G.norm_mul_circle_div_le_one b (c i) (c j) q hq (hb i j b (Multiset.mem_add.mpr (Or.inr hb')))
  have h0 := PadicSections.G.tendsto_cesaro_pow_mul_ps_countP (B i j) (w i j) fun b hb' =>
    PadicSections.G.norm_mul_circle_div_le_one b (c i) (c j) q hq (hb i j b (Multiset.mem_add.mpr (Or.inl hb')))
  have hc : ∀ C : Multiset ℂ, C.countP (fun b => b * w i j = 1) = C.count (q * (c i / c j : Circle) : ℂ) := by
    intro C
    rw [Multiset.count]
    exact Multiset.countP_congr rfl fun b _ => propext (PadicSections.G.key_mul_eq_one_iff_circle_div b (c i) (c j) q hq)
  rw [hc] at h1 h0
  simp only [Matrix.of_apply]
  convert h1.sub h0 using 1
  funext M
  simp only [S, P, A, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Complex.real_smul]
  push_cast
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring
