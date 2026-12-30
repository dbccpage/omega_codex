import Gln.GaussianModel.AllRanks.Zeta.Faces
import Gln.GaussianModel.AllRanks.Zeta.DeterminantPeriods

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open scoped Pointwise
open Module (finrank)

variable {n : ℕ} {E : Type} [Field E] [NumberField E] {F : Mat n (n + 1) E → ℂ} {f : GA n E → ℂ} {Θ : GA (n + 1) E → ℂ} {C : Set (GA (n + 1) E)}

theorem parabolic_mul {R : Type} [CommRing R] (i x y) (g h : GL (Fin n) R) :
    parabolic i x g * parabolic i y h = parabolic i (x + (bif i then g else dual g).1 *ᵥ y) (g * h) := Units.ext <| by
  cases i
  · simp [Edge.val_parabolic_false, Edge.block_mul, add_vecMul, coe_dual, mulVec_transpose, -coe_units_inv]
  · simp [Edge.val_parabolic_true, Edge.block_mul, add_comm]

theorem global_parabolic (i v) (γ : GL (Fin n) E) : global (parabolic i v γ) = parabolic i (rat v) (global γ) := by
  ext a b
  cases i <;> simp only [← Edge.rationalMatrix_val, Edge.val_parabolic_true, Edge.val_parabolic_false, ← Edge.rat_vecMul] <;>
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [block, Edge.rationalMatrix_apply]

theorem parabolic_rat (i v x) (g : GA n E) : parabolic i (rat v + x) g = global (parabolic i v 1) * parabolic i x g := by
  rw [global_parabolic, parabolic_mul]; simp

theorem parabolic_global (i γ x) (g : GA n E) :
    parabolic i ((global (bif i then γ else dual γ)).1 *ᵥ x) (global γ * g) = global (parabolic i 0 γ) * parabolic i x g := by
  rw [global_parabolic, parabolic_mul, map_zero, zero_add, dual_global]; cases i <;> rfl

@[simp] theorem detPos_parabolic (i x) (g : GA n E) : detPos (parabolic i x g) = detPos g := by simp only [detPos, Edge.det_parabolic]
@[simp] theorem detPos_corner (t) : detPos (corner (.last n) (dilate E t) : GA _ E) = -(finrank ℚ E * t) := by simp [detPos, pos_mk]

theorem parabolic_corner (i x t) (g : GA n E) : parabolic i x (scale t * g) * corner (.last n) (dilate E t) = scale t * parabolic i x g := by
  ext a b
  simp only [Units.val_mul, Volume.coe_corner, scale_eq_torus, coe_torus, mul_diagonal, diagonal_mul]
  cases i <;> simp only [Edge.val_parabolic_true, Edge.val_parabolic_false, Units.val_mul, coe_torus, ← smul_eq_diagonal_mul, vecMul_smul] <;>
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [block, mul_comm]

variable (n E) in
theorem exists_cell : ∃ K, IsCompact K ∧ ∀ᵐ x ∂cell E (Fin n), x ∈ K := by
  obtain ⟨r, -, sub⟩ := exists_domain_subset E
  rw [cell_eq]
  exact ⟨_, isCompact_univ_pi fun _ => isCompact_cube (r := r), (ae_restrict_mem (.univ_pi fun _ => measurableSet_domain)).mono fun x m i t => sub (m i t)⟩

variable (n E) in
theorem exists_short_basis : ∃ B, ∀ g : GA n E, detPos g = 0 → ∃ γ h, g = global γ * h ∧ ∀ i j, h.1 i j ∈ cube E (B * height g) := by
  obtain ⟨N, ne, B, b⟩ := exists_reduced n E
  obtain ⟨δ, t⟩ := exists_times n E ne
  refine ⟨B, fun g z => ?_⟩
  obtain ⟨γ, h, e, l⟩ := b g
  exact ⟨γ * δ⁻¹, global δ * h, by simpa [z, mul_assoc] using e, fun i j => t h i j ▸ (l i j).1⟩

variable (n E) in
theorem height_parabolic : ∃ (K : ℕ) (B : ℝ), ∀ i x (g : GA n E), detPos g = 0 → height (parabolic i x g) ≤ B * height g ^ K := by
  obtain ⟨r, p, sub⟩ := exists_domain_subset E
  obtain ⟨K, k⟩ := height_mul_small (n + 1) E
  obtain ⟨B, b⟩ := exists_short_basis n E
  refine ⟨K, (2 + r + |B| + n * (r * |B|)) ^ K * height (1 : GA (n + 1) E), fun i x g z => ?_⟩
  obtain ⟨γ, h, rfl, l⟩ := b g z
  obtain ⟨x, rfl⟩ := (mulVecEquiv (global (bif i then γ else dual γ))).surjective x
  obtain ⟨v, m, -⟩ := existsUnique_rat x
  rw [mulVecEquiv_apply, parabolic_global, height_global_mul, ← height_global_mul (parabolic i v 1), ← parabolic_rat]
  rw [height_global_mul] at l ⊢
  generalize rat v + x = y at m
  have o := one_le_height h
  have q : 0 ≤ n * (r * |B|) := by positivity
  have s := abs_nonneg B
  replace l (a b) : h.1 a b ∈ cube E (|B| * height h) := cube_mono (by grw [← le_abs_self]) (l a b)
  have := (k (parabolic i y h) 1 ((2 + r + |B| + n * (r * |B|)) * height h) one_ne_zero (by nlinarith) (fun a b => ?_)
    ((inv_le_one_of_one_le₀ (by nlinarith)).trans (by simpa [detNorm_eq_exp] using z.le)) 1).1
  · rwa [one_mul, mul_pow, mul_right_comm] at this
  have zero : (0 : Adele E) ∈ cube E 0 := ⟨by simp, zero_mem _⟩
  have one : (1 : Adele E) ∈ cube E 1 := ⟨by simp, one_mem _⟩
  have dot (b) : (y ᵥ* h.1) b ∈ _ := Volume.dot_mem_cube (fun a => sub (m a trivial)) (l · b)
  rw [map_one, one_mul]
  cases i <;> cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
    simp only [Edge.val_parabolic_true, Edge.val_parabolic_false, block, of_apply, Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply]
  exacts [cube_mono (by nlinarith) one, cube_mono (by nlinarith) (dot _), cube_mono (by nlinarith) zero, cube_mono (by nlinarith) (l _ _),
    cube_mono (by nlinarith) one, cube_mono (by nlinarith) zero, cube_mono (by nlinarith) (sub (m _ trivial)), cube_mono (by nlinarith) (l _ _)]

def constant (i : Bool) (Θ : GA (n + 1) E → ℂ) (h : GA (n + 1) E) (g : GA n E) : ℂ := ∫ x, Θ (parabolic i x g * h) ∂cell E (Fin n)

variable (n E) in
abbrev Site := ℝ × GA n E × (Fin n → Adele E)

variable (n E) in
def fibre : Measure (GA n E × (Fin n → Adele E)) := (unit n E).prod (cell E (Fin n))

instance : IsFiniteMeasure (fibre n E) := inferInstanceAs (IsFiniteMeasure (.prod _ _))

def point (t : Site n E) : GA n E := ray t.1 * flatten t.2.1
def above (i : Bool) (t : Site n E) : GA (n + 1) E := scale (t.1 / (n * finrank ℚ E)) * parabolic i t.2.2 (flatten t.2.1)

def average (i : Bool) (Θ : GA (n + 1) E → ℂ) (h : GA (n + 1) E) (f : GA n E → ℂ) (u : ℝ) : ℂ :=
  Complex.exp (i.toNat * u) * ∫ p, f (point (u, p)) * Θ (above i (u, p) * h) ∂fibre n E

@[fun_prop] theorem continuous_point : Continuous (point (n := n) (E := E)) := continuous_ray.fst'.mul (continuous_flatten.comp continuous_snd.fst)

@[fun_prop] theorem continuous_parabolic {Z : Type} [TopologicalSpace Z] {x : Z → Fin n → Adele E} {g : Z → GA n E} (i) (p : Continuous x) (q : Continuous g) :
    Continuous fun z => parabolic i (x z) (g z) := by simpa only [Function.comp_def] using (Edge.continuous_parabolic i).comp (p.prodMk q)

@[fun_prop] theorem continuous_above (i) : Continuous (above (n := n) (E := E) i) :=
  (continuous_scale.comp (continuous_fst.div_const _)).mul (continuous_parabolic i continuous_snd.snd (continuous_flatten.comp continuous_snd.fst))

@[fun_prop] theorem measurable_point : Measurable (point (n := n) (E := E)) := continuous_point.measurable
@[fun_prop] theorem measurable_above (i) : Measurable (above (n := n) (E := E) i) := (continuous_above i).measurable
theorem height_point (t : Site n E) : height (point t) = height t.2.1 := by simp only [point, flatten, height_ray_mul]

theorem period_const_mul (f : GA n E → ℂ) (c : ℂ) (Φ : Mat n n E → ℂ) (u) : period f (thetaSum fun X => c * Φ X) u = c * period f (thetaSum Φ) u := by
  simp only [period, thetaSum, tsum_mul_left, mul_left_comm _ c, integral_const_mul]

theorem period_corner (i t h u) : period f (thetaSum (sect i F (corner (.last n) (dilate E t) * h))) u =
    Complex.exp (-(i.toNat * (n * (finrank ℚ E * t)))) * period f (thetaSum (sect i F h)) u := by rw [sect_corner, period_const_mul]; simp [power, mul_assoc]

variable [NeZero n]

theorem detPos_above (i) (t : Site n E) : detPos (above i t) = -((n + 1) / n * t.1) := by
  have := Module.finrank_pos (R := ℚ) (M := E)
  simp [above]; field_simp

theorem height_parabolic_mul (c : IsCompact C) : ∃ K : ℕ, ∃ B ≥ 0, ∀ i x (g : GA n E), ∀ h ∈ C, height (parabolic i x (flatten g) * h) ≤ B * height g ^ K := by
  obtain ⟨K, B, b⟩ := height_parabolic n E
  obtain ⟨A, a⟩ := height_mul_compact c
  refine ⟨K, |A| * |B|, by positivity, fun i x g h m => ?_⟩
  have := height_pos (parabolic i x (flatten g)); have := height_pos g
  grw [a _ h m, mul_le_mul_of_nonneg_right (le_abs_self A) (height_pos _).le, b i x _ (detPos_flatten g), flatten, height_ray_mul, ← le_abs_self B, mul_assoc]

theorem Mild.parabolic_le (m : Mild Θ) (i h) (T : ℝ) : ∃ K : ℕ, ∃ B ≥ 0, ∀ g : GA n E, |detPos g| ≤ T → ∀ x, ‖Θ (parabolic i x g * h)‖ ≤ B * height g ^ K := by
  obtain ⟨K, B, p, b⟩ := height_parabolic_mul ((isCompact_Icc (a := -T) (b := T)).image
    ((continuous_parabolic i (continuous_const (y := 0)) (continuous_ray (n := n)).inv).mul_const h))
  obtain ⟨L, A, q, a⟩ := m.bound (T + |detPos h|)
  refine ⟨K * L, A * B ^ L, by positivity, fun g l x => ?_⟩
  have e := b i x g _ ⟨_, abs_le.1 l, rfl⟩
  simp only [← mul_assoc, parabolic_mul, mulVec_zero, add_zero, flatten, (ray_comm _ g).eq, Pi.inv_apply, mul_inv_cancel_right] at e
  have := height_pos (parabolic i x g * h)
  grw [a _ (by grw [detPos_mul, detPos_parabolic, abs_add_le, l]), e, mul_pow, pow_mul, mul_assoc]

theorem Mild.constant (m : Mild Θ) (i h) : Mild (constant (n := n) (E := E) i Θ h) where
  continuous := by
    obtain ⟨K, c, ae⟩ := exists_cell n E
    unfold Jacquet.constant
    rw [← Measure.restrict_eq_self_of_ae_mem ae]
    exact continuous_parametric_integral_of_continuous (f := fun g x => Θ (parabolic i x g * h)) (m.1.comp ((continuous_parabolic i continuous_snd continuous_fst).mul_const h)) c
  left γ g := (integral_cell_mulVec (bif i then γ else dual γ) fun v x => by rw [parabolic_rat, mul_assoc, m.left]).symm.trans <| by
    simp only [parabolic_global, mul_assoc, m.left, Jacquet.constant]
  bound T := have ⟨K, B, p, b⟩ := m.parabolic_le i h T
    ⟨K, B, p, fun g l => (norm_integral_le_of_norm_le_const (.of_forall (b g l))).trans (by simp)⟩

theorem period_sect (two : 2 ≤ n) (b : IsBruhat F) (c : IsCusp f) (d : Decays f) (i h) : period f (thetaSum (sect i F h)) = average i (thetaSum F) h f := by
  ext u
  have m := mild_thetaSum b.rapid
  have e (h) := period_eq c d (mild_thetaSum (bruhat_sect b i h).rapid) (m.constant i h) fun _ t =>
    ⟨_, t.pairs_theta two (bruhat_sect b i h).rapid, (t.pairs_face two (bruhat_right b h) i).congr (fun g => by
      simp only [← thetaSum_eq, constant, thetaSum, Units.val_mul, Matrix.mul_assoc]) rfl⟩
  have := period_corner (f := f) (F := F) i (u / (n * finrank ℚ E)) h u
  rw [e, Complex.exp_neg, eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)] at this
  obtain ⟨K, B, p, l⟩ := m.parabolic_le i (corner (.last n) (dilate E (u / (n * finrank ℚ E))) * h) |u|
  obtain ⟨A, d⟩ := d K
  have q (p : _ × _) : above i (u, p) * h = parabolic i p.2 (point (u, p)) * (corner (.last n) (dilate E (u / (n * finrank ℚ E))) * h) := by
    rw [← mul_assoc, point, ray, parabolic_corner, above]
  have k := c.1.measurable; have k' := m.1.measurable
  rw [← this, average, fibre, integral_prod _ (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (B * A)
    (.of_forall fun t => q t ▸ le_of_decay p (d _) (l _ (by simp [point]) _)))]
  congr 1
  · have : (n : ℂ) ≠ 0 := NeZero.ne _
    have : (finrank ℚ E : ℂ) ≠ 0 := mod_cast Module.finrank_pos.ne'
    congr 1; push_cast; field_simp
  · refine integral_congr_ae (ae_unit.mono fun g z => ?_)
    simp only [q, point, integral_const_mul, constant, show flatten g = g by simp [flatten, z, ray]]

end Grand.Jacquet
