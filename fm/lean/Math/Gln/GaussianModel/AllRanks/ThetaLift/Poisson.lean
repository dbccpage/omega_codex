import Gln.GaussianModel.AllRanks.ThetaLift.ThetaGrowth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
open Real (exp)
variable {m n : ℕ} {E ι κ : Type} [Field E] [NumberField E] [Fintype ι] [Fintype κ] {Φ : Mat m n E → ℂ}

theorem exists_bump₁ {a : Adele E} {V} (h : V ∈ 𝓝 a) : ∃ b : Adele E → ℝ, Bruhat₁ (fun y => (b y : ℂ)) ∧ (∀ y, 0 ≤ b y) ∧ b a = 1 ∧ ∀ y, b y ≠ 0 → y ∈ V := by
  obtain ⟨N, ne, s⟩ := exists_small_subset ((continuous_add_const a).tendsto' 0 a (zero_add a) h)
  have p : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
  let c : ContDiffBump (0 : mixedEmbedding.mixedSpace E) := ⟨_, _, half_pos p, half_lt_self p⟩
  let b (x : Adele E) : ℝ := if x ∈ multiples E N then c (arch x) else 0
  obtain ⟨f, e⟩ : ∃ f : SchwartzMap (mixedEmbedding.mixedSpace E) ℂ, ∀ u, f u = c u :=
    ⟨(c.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff), fun _ => rfl⟩
  have mem {x} (z : b x ≠ 0) := ite_ne_right_iff.1 z
  have : Bruhat₁ fun y => (b y : ℂ) := .of_slices ne (fun x z => mul_mem (natCast_mem _ _) (integral_of_multiple (mem (Complex.ofReal_ne_zero.1 z)).1))
    (fun x u m => by simp [b, add_mem_cancel_right m.2, norm_le_zero_iff.1 m.1]) fun x => ⟨if x ∈ multiples E N then f else 0, fun u => by
      have : withArch u x ∈ multiples E N ↔ x ∈ multiples E N := by simp [mem_multiples]
      split <;> simp [b, *]⟩
  refine ⟨fun y => b (y + -a), this.translate (-a), fun y => ite_nonneg c.nonneg le_rfl, by simpa [b] using c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le), fun y z => ?_⟩
  simpa using s ⟨le_of_not_ge fun l => (mem z).2 (c.zero_of_le_dist (by rwa [dist_zero_right])), (mem z).1⟩

theorem exists_bump {a : ι → Adele E} {V} (h : V ∈ 𝓝 a) : ∃ b : (ι → Adele E) → ℝ, Bruhat (fun y => (b y : ℂ)) ∧ (∀ y, 0 ≤ b y) ∧ b a = 1 ∧ ∀ y, b y ≠ 0 → y ∈ V := by
  obtain ⟨I, -, U, u, s⟩ := Filter.mem_pi.1 (nhds_pi (a := a) ▸ h)
  choose b B p o m using fun i => exists_bump₁ (u i)
  exact ⟨fun y => ∏ i, b i (y i), by simpa using Bruhat.prod B, fun y => Finset.prod_nonneg fun i _ => p i _, by simp [o],
    fun y z => s fun i _ => m i _ (Finset.prod_ne_zero_iff.1 z i (Finset.mem_univ i))⟩

theorem rapid_comp {Φ : (ι → Adele E) → ℂ} (r : Rapid Φ) (f : (κ → Adele E) → ι → Adele E) (c : Continuous f) (j : κ → ι) (e : ∀ y k, f y (j k) = y k) :
    Rapid fun y => Φ (f y) :=
  r.comp c (of fun i k => if i = j k then 1 else 0) fun y => funext fun k => by simp [vecMul, dotProduct, e]

theorem integral_reindex (e : κ ≃ ι) (f : (κ → Adele E) → ℂ) : ∫ y : ι → Adele E, f (fun k => y (e k)) = ∫ y, f y :=
  (volume_measurePreserving_piCongrLeft (fun _ => Adele E) e).symm.integral_comp' f

theorem integral_slide (f : Mat m n E → ℂ) (g : GA m E) (h : GA n E) :
    ∫ y : Fin m × Fin n → Adele E, f (g⁻¹.1 * of y.curry * h.1) = exp (m * detPos h - n * detPos g) * ∫ y : Fin m × Fin n → Adele E, f (of y.curry) := by
  refine (Constant.integral_levi (g⁻¹, h⁻¹) fun y => f (of y.curry)).trans ?_
  rw [Complex.real_smul, Constant.rho, detPos_inv, detPos_inv]; congr 3; ring

theorem integral_vecMul (f : (Fin n → Adele E) → ℂ) (h : GA n E) : ∫ a, f (a ᵥ* h.1) = power (-1) h * ∫ a, f a := by
  have := integral_slide (m := 1) (fun X => f (X 0)) 1 h
  simp only [inv_one, Units.val_one, Matrix.one_mul] at this
  rw [← integral_reindex (Equiv.uniqueProd (Fin n) (Fin 1)).symm, ← integral_reindex (Equiv.uniqueProd (Fin n) (Fin 1)).symm f]
  exact this.trans (congrArg (· * _) (by simp [power]))

def hat (Φ : Mat m n E → ℂ) (ξ : Mat n m E) : ℂ := transform (fun y : Fin m × Fin n → Adele E => Φ (of y.curry)) fun p => ξ p.2 p.1

theorem isBruhat_iff : IsBruhat Φ ↔ IsRapid Φ ∧ IsRapid (hat Φ) :=
  ⟨fun b => ⟨b.1, rapid_comp b.2 (fun y p => y p.swap) (by fun_prop) Prod.swap fun _ _ => rfl⟩,
    fun h => ⟨h.1, rapid_comp h.2 (fun y p => y p.swap) (by fun_prop) Prod.swap fun _ _ => rfl⟩⟩

theorem hat_eq (ξ) : hat Φ ξ = ∫ y : Fin m × Fin n → Adele E, Φ (of y.curry) * psi (-(ξ * of y.curry).trace) := by
  simp only [hat, transform, dotProduct, Fintype.sum_prod_type_right, Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply, Function.curry]

theorem hat_slide (g : GA m E) (h : GA n E) (ξ) :
    hat (fun X : Mat m n E => Φ (g⁻¹.1 * X * h.1)) ξ = exp (m * detPos h - n * detPos g) * hat Φ (h⁻¹.1 * ξ * g.1) := by
  have e (X : Mat m n E) : h⁻¹.1 * ξ * g.1 * (g⁻¹.1 * X * h.1) = h⁻¹.1 * (ξ * X) * h.1 := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g.1, Units.mul_inv, Matrix.one_mul]
  simpa only [hat_eq, e, trace_units_conj'] using integral_slide (fun X => Φ X * psi (-(h⁻¹.1 * ξ * g.1 * X).trace)) g h

theorem IsBruhat.slide (b : IsBruhat Φ) (g : GA m E) (h : GA n E) : IsBruhat fun X : Mat m n E => Φ (g.1 * X * h.1) := by
  refine isBruhat_iff.2 ⟨b.rapid.slide g h, ?_⟩
  rw [← inv_inv g, funext (hat_slide g⁻¹ h)]; exact Rapid.const_mul ((isBruhat_iff.1 b).2.slide h⁻¹ g⁻¹) _

theorem IsBruhat.sum_eq (b : IsBruhat Φ) : ∑' t, Φ (rationalMatrix t) = ∑' t, hat Φ (rationalMatrix t) := by
  rw [← ((Equiv.curry ..).trans of).tsum_eq, ← ((Equiv.curry (Fin m) (Fin n) E).trans ((Equiv.piComm _).trans of)).tsum_eq]
  exact Bruhat.sum_rat b

theorem IsBruhat.theta_eq (b : IsBruhat Φ) (g h) : theta Φ g h = exp (m * detPos h - n * detPos g) * theta (hat Φ) h g := by
  simpa only [hat_slide, tsum_mul_left, theta] using (b.slide g⁻¹ h).sum_eq

theorem tsum_le_mass {Y : Type} {j : Y → Matrix (Fin m) (Fin n) E} (i : j.Injective) (z : ∀ y, j y ≠ 0) (Φ : Mat m n E → ℂ) (g h) :
    ∑' y, ‖Φ (g⁻¹.1 * rationalMatrix (j y) * h.1)‖ₑ ≤ mass Φ g h :=
  le_trans (by simp only [z, ite_false, le_rfl]) (ENNReal.tsum_comp_le_tsum_of_injective i _)

theorem mass_eq (z : Φ 0 = 0) (g h) : mass Φ g h = ∑' t : Matrix (Fin m) (Fin n) E, ‖Φ (g⁻¹.1 * rationalMatrix t * h.1)‖ₑ := tsum_congr fun t => by simp +contextual [z]

theorem IsRapid.theta_le (r : IsRapid Φ) (z : Φ 0 = 0) {A} (l : rate m n E ≤ A) :
    ∃ K, ∀ g h, ‖theta Φ g h‖ ≤ exp (K + (A + 1) * (depth g + depth h) + A * (size g - size h)) := (r.mass_le l).imp fun K b g h => by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), ofReal_norm]
  grw [theta, enorm_tsum_le_tsum_enorm, ← mass_eq z, b, sub_le_self _ (abs_nonneg _)]

structure IsBalanced (Φ : Mat m n E → ℂ) : Prop where
  bruhat : IsBruhat Φ
  zero : Φ 0 = 0
  dual : hat Φ 0 = 0

theorem IsBalanced.theta_le (b : IsBalanced Φ) (A : ℝ) : ∃ B ≥ 0, ∃ K, ∀ g h, ‖theta Φ g h‖ ≤ exp (K + B * (depth g + depth h) - A * |size g - size h|) := by
  obtain ⟨B, p, q, u, v⟩ := ((eventually_ge_atTop (rate m n E)).and <| (eventually_ge_atTop (rate n m E)).and <|
    (eventually_ge_atTop A).and (eventually_ge_atTop (A + finrank ℚ E * m * n))).exists
  obtain ⟨K, x⟩ := b.1.rapid.theta_le b.zero p
  obtain ⟨L, y⟩ := (isBruhat_iff.1 b.1).2.theta_le b.dual q
  refine ⟨B + 1, by linarith [one_le_rate.trans p], max K L, fun g h => ?_⟩
  obtain ⟨e, l⟩ | ⟨e, l⟩ := abs_cases (size g - size h) <;> rw [e]
  · rw [b.1.theta_eq]
    refine norm_mul_le_exp (Complex.norm_of_nonneg (Real.exp_nonneg _)).le (y h g) ?_
    rw [detPos_eq, detPos_eq]; linarith [le_max_right K L, mul_le_mul_of_nonneg_right v l]
  · grw [x]; gcongr 1; linarith [le_max_left K L, mul_le_mul_of_nonpos_right u l.le]

end Grand.Edge
