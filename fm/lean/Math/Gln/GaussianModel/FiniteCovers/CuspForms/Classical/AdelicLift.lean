import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ResidueStrongApproximation

noncomputable section
namespace FiniteCoverTheory.Rational
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example CongruenceSubgroup
open MeasureTheory hiding integral
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {Φ : Mat → ℂ} {φ : GL (Fin 2) 𝔸[ℚ] → ℂ} {s : ℂ} {a : ℕ → ℂ}
  {u : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]}

variable (N) in
def Lifts (Φ : Mat → ℂ) (φ : GL (Fin 2) 𝔸[ℚ] → ℂ) : Prop := ∀ γ, ∀ u ∈ level N, φ (map rat γ * u) = Φ (part u)

theorem OnGroup.exists_lift (H : OnGroup χ Φ s a) : ∃ φ, Lifts N Φ φ := by
  choose δ w k e using exists_level N
  refine ⟨fun g => Φ (part (w g)), fun γ u h => ?_⟩
  have {δ w} (k : w ∈ level N) (e : map rat γ * u = map rat δ * w) : Φ (part w) = Φ (part u) := by
    obtain rfl : w = map rat (δ⁻¹ * γ) * u := by rw [map_mul, mul_assoc, e, map_inv, inv_mul_cancel_left]
    rw [mul_mem_cancel_right h] at k
    obtain ⟨s, e⟩ := exists_modular k.1
    rw [← e, ← principal] at k ⊢
    obtain ⟨-, c, d⟩ := k
    rw [bar_principal] at c d
    rw [map_mul, part_principal, H.modular (Gamma0_mem.2 c) (det_part h.1), d, map_one, one_mul]
  exact this (k _) (e _)

theorem multiple_of_inCompletion {F : Type} [Field F] [NumberField F] {N : ℕ} {x : 𝔸[F]} (h : InCompletion (.span {(N : 𝓞 F)}) x) :
    x ∈ multiples F N := fun v => by
  obtain ⟨a, m, l⟩ := h.2 v
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 m
  refine Valued.toNormedField.norm_le_iff.2 (l.trans ?_)
  rw [← map_natCast (algebraMap F (v.adicCompletion F)), ← map_natCast (algebraMap (𝓞 F) F), valued_algebraMap, v.valuation_of_algebraMap, map_mul]
  exact mul_le_of_le_one_right' (v.intValuation_le_one b)

theorem part_upper (x) : part (upperRightHom x) = !![1, real x; 0, 1] := congrArg Units.val (map_upper real x)

theorem part_scalar (z : 𝔸[ℚ]ˣ) (u) : part (scalar _ z * u) = real z • part u := by ext; simp [part_apply, -map_mul]; exact map_mul ..

theorem bar_scalar {z : 𝔸[ℚ]ˣ} : bar N (scalar _ z) = .diagonal fun _ => res N z := Matrix.diagonal_map res_zero

theorem diagonalGL_self (z : 𝔸[ℚ]ˣ) : diagonalGL z z = scalar _ z := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem exists_real {g : Mat} (p : 0 < g.det) : ∃ u, part u = g ∧ ∀ v, map (ev v) u = 1 := by
  let A (g : Mat) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ] := .of fun i j => withArch (algebraMap ℝ _ (g i j)) ((1 : Matrix _ _ _) i j)
  have e : A g * A g⁻¹ = 1 := by
    have := congrArg (algebraMap ℝ (mixedEmbedding.mixedSpace ℚ)).mapMatrix (g.mul_nonsing_inv p.ne'.isUnit)
    rw [map_mul, map_one] at this
    refine Matrix.ext fun i j => Adele.ext ?_ fun v => ?_
    · simpa [A, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ this i j
    · fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, Matrix.ext fun i j => real_withArch .., fun v => ext fun i j => by simp [A, Matrix.one_apply]⟩

namespace Lifts
variable (L : Lifts N Φ φ)
include L

theorem eq (h : u ∈ level N) : φ u = Φ (part u) := by simpa using L 1 u h

theorem left (γ g) : φ (map rat γ * g) = φ g := by
  obtain ⟨δ, u, h, rfl⟩ := exists_level N g
  rw [← mul_assoc, ← map_mul, L _ _ h, L _ _ h]

theorem right (g k : GL (Fin 2) 𝔸[ℚ])
    (h : ∀ i j, InCompletion (.span {(N : 𝓞 ℚ)}) ((k.1 - 1) i j) ∧ InCompletion (.span {(N : 𝓞 ℚ)}) ((k⁻¹.1 - 1) i j)) : φ (g * k) = φ g := by
  have e : part k = 1 := (Matrix.ext fun i j => real_congr (sub_eq_zero.1 (h i j).1.1) : part k = part 1).trans (map_one _)
  obtain ⟨δ, u, m, rfl⟩ := exists_level N g
  rw [mul_assoc, L _ _ m, L _ _ (mul_mem m (level_of_near (fun i j => multiple_of_inCompletion (h i j).1)
    (fun i j => multiple_of_inCompletion (h i j).2) (by simp [e]))), map_mul, e, mul_one]

variable (H : OnGroup χ Φ s a)
include H

theorem ne_zero : φ ≠ 0 := by
  obtain ⟨g, p, n⟩ := H.ne_zero
  obtain ⟨u, rfl, o⟩ := exists_real p
  rintro rfl
  exact n (L.eq (level_of_real o p)).symm

theorem bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C := H.bounded.imp fun C b g => by
  obtain ⟨δ, u, h, rfl⟩ := exists_level N g
  rw [L _ _ h]; exact b _ (det_part h.1)

theorem continuous : Continuous φ := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨γ, u, h, rfl⟩ := exists_level N g
  have m := continuous_const_mul (map rat γ)⁻¹
  have p : Continuous part := Units.continuous_val.matrix_map continuous_real
  have c : ContinuousAt Φ (part u) := (H.smooth (det_part h.1)).continuousAt
  refine (c.comp_of_eq (p.comp m).continuousAt (congrArg part (inv_mul_cancel_left ..))).congr
    (Filter.eventually_of_mem (((isOpen_level (N := N)).preimage m).mem_nhds (by simpa)) fun g k => ?_)
  exact (L γ _ k).symm.trans (congrArg φ (mul_inv_cancel_left ..))

theorem triangular (h : u ∈ reduced) (z : bar N u 1 0 = 0) : χ (bar N u 1 1) * φ u = Φ (part u) := by
  obtain ⟨s, k⟩ := exists_principal N h
  have ⟨_, c, d⟩ := k
  have i := congrArg Matrix.det (bar_inv (N := N) h)
  rw [Matrix.det_one, Matrix.det_mul, Matrix.det_fin_two, z] at i
  simp only [bar_mul (u := principal s) (whole_of (modular_reduced s)) (whole_of h), Matrix.mul_apply, Fin.sum_univ_two, bar_principal, z] at c d
  have o : (s 1 0 : ZMod N) = 0 := by linear_combination bar N u 1 1 * (bar N u⁻¹).det * c - s 1 0 * i
  rw [o, zero_mul, zero_add, mul_comm] at d
  rw [← L.left (s.mapGL ℚ), ← principal, L.eq k, map_mul, part_principal, H.modular (Gamma0_mem.2 o) (det_part h), ← mul_assoc, ← map_mul, d,
    map_one, one_mul]

theorem unit {z : 𝔸[ℚ]ˣ} (n : ∀ v, ‖ev v z.1‖ = 1) (p : 0 < real z) (g) : χ (res N z) * φ (scalar _ z * g) = φ g := by
  have r : scalar (Fin 2) z ∈ reduced := by apply reduced_of_det <;> simp [mem_whole, mem_integral.2 (n · |>.le), n, p]
  obtain ⟨δ, u, h, rfl⟩ := exists_level N g
  have := L.triangular H (mul_mem r h.1)
  simp only [bar_mul (whole_of r) (whole_of h.1), bar_scalar, Matrix.diagonal_mul, h.2, mul_zero, mul_one, forall_const] at this
  rw [L _ _ h, ← mul_assoc, scalar_commute, mul_assoc, L.left, this, part_scalar, H.central (det_part h.1) p]

theorem exists_central : ∃ ω : 𝔸[ℚ]ˣ →ₜ* Circle, ∀ z g, φ (scalar _ z * g) = ω z * φ g := by
  obtain ⟨g, n : φ g ≠ 0⟩ := Function.ne_iff.1 (L.ne_zero H)
  have (z : 𝔸[ℚ]ˣ) : ∃ c : Circle, ∀ g, φ (scalar _ z * g) = c * φ g := by
    obtain ⟨w, rfl⟩ := det_surjective (n := Fin 2) z
    obtain ⟨γ, u, h, rfl⟩ := exists_reduced w
    have e := L.unit H (z := u.det) (norm_det h) (mem_reduced.1 h).2.2
    have z := left_ne_zero_of_mul ((e g).trans_ne n)
    have o : ‖χ (res N u.det)‖ = 1 := χ.unit_norm_eq_one (not_not.1 (mt χ.map_nonunit z)).unit
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 o⟩ : Circle)⁻¹, fun g => (eq_inv_mul_iff_mul_eq₀ z).2 ?_⟩
    rw [map_mul, map_mul, Matrix.GeneralLinearGroup.map_det, ← map_scalar, mul_assoc, L.left, e]
  choose ω e using this
  refine ⟨⟨.mk' ω fun z w => Circle.ext (mul_right_cancel₀ n ?_), continuous_induced_rng.2 ?_⟩, e⟩
  · rw [← e, map_mul, mul_assoc, e, e, Circle.coe_mul, mul_assoc]
  · have c : Continuous (scalar (Fin 2) (R := 𝔸[ℚ])) := .units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
    exact (((L.continuous H).comp (c.mul_const g)).div_const (φ g)).congr fun z => div_eq_of_eq_mul n (e z g)

theorem horocycle (g) : ∃ r, ∀ x, ∫ t in (0 : ℝ)..N, φ (upperRightHom (r * atInfinity t + x) * g) = 0 := by
  obtain ⟨γ, z, u, h, rfl⟩ := exists_upper g
  obtain ⟨a, d⟩ : γ 0 0 ≠ 0 ∧ γ 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, z] using γ.det_ne_zero
  have swap (x) : upperRightHom x * map rat γ = map rat γ * upperRightHom (rat (γ 1 1 / γ 0 0) * x) := by
    have : rat (γ 0 0) * rat (γ 1 1 / γ 0 0) = rat (γ 1 1) := by rw [← map_mul, mul_div_cancel₀ _ a]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, z, ← mul_assoc, this, add_comm, mul_comm x, -Matrix.cons_mul]
  refine ⟨rat (γ 0 0 / γ 1 1), fun x => ?_⟩
  obtain ⟨b, m⟩ := exists_add_integral (rat (γ 1 1 / γ 0 0) * x)
  have w := mul_mem (upper_reduced (x := _ + rat b) m) h
  obtain ⟨s, k⟩ := exists_principal N w
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans (H.cuspidal s (det_part w))
  have r : principal s ∈ reduced := modular_reduced s
  have n := upper_reduced (atInfinity_mem t)
  have o : bar N (upperRightHom (atInfinity t)) = 1 := by
    have := res_eq (N := N) (x := atInfinity t) (n := 0) fun v => by simp [atInfinity]
    ext i j; fin_cases i <;> fin_cases j <;> simp [bar, this]
  have := L (γ * upperRightHom (-b) * (s.mapGL ℚ)⁻¹) _ ⟨mul_mem r (mul_mem n w), by
    rw [bar_mul (whole_of r) (whole_of (mul_mem n w)), bar_mul (whole_of n) (whole_of w), o, one_mul, ← bar_mul (whole_of r) (whole_of w)]; exact k.2⟩
  rw [map_mul part, map_mul part, part_principal, part_upper, show real (atInfinity t) = t from real_withArch .., map_mul, map_inv, ← principal,
    mul_assoc, inv_mul_cancel_left] at this
  refine .trans (congrArg _ ?_) this
  rw [← mul_assoc, swap, mul_add, ← mul_assoc (rat _), ← map_mul, div_mul_div_cancel₀ a, div_self d, map_one, one_mul, map_mul, map_upper]
  simp only [mul_assoc, ← mul_assoc (upperRightHom _), ← AddChar.map_add_eq_mul]
  congr 3; rw [map_neg]; abel

theorem cuspidal [MeasurableSpace (Solenoid ℚ)] [BorelSpace (Solenoid ℚ)] (μ : Measure (Solenoid ℚ)) [μ.IsAddHaarMeasure] (g) :
    ∫ x, φ (upperRightHom x.out * g) ∂μ = 0 := by
  obtain ⟨r, z⟩ := L.horocycle H g
  have k := continuous_out L.left (L.continuous H) g
  set Ψ := fun x : Solenoid ℚ => φ (upperRightHom x.out * g)
  let s (t : ℝ) : Solenoid ℚ := ↑(r * atInfinity t)
  have : Continuous s := QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_withArch (continuous_algebraMap ..) continuous_const))
  have := integral_integral_swap (μ := volume.restrict (Set.Icc (0 : ℝ) N)) (ν := μ.restrict .univ) (f := fun t x => Ψ (s t + x)) (by
    rw [Measure.prod_restrict]
    exact (k.comp (this.fst'.add continuous_snd)).continuousOn.integrableOn_compact' (isCompact_Icc.prod isCompact_univ) (measurableSet_Icc.prod .univ))
  have z (x) : ∫ t in Set.Icc (0 : ℝ) N, Ψ (s t + x) = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← z x, intervalIntegral.integral_of_le N.cast_nonneg, integral_Icc_eq_integral_Ioc]
    exact congrArg _ (funext fun t => apply_out L.left (r * atInfinity t + x) g)
  simpa [z, integral_add_left_eq_self, NeZero.ne N] using this

end FiniteCoverTheory.Rational.Lifts
