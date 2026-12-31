import Gln.ForMathlib.CatZeroCone.Associativity
import Gln.ForMathlib.ValuedLattice.RealFiltration.Lovasz

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

variable {L : Type*} [CompleteMetricLattice L]

namespace RealFiltration

variable {x y z x' y' z' : RealFiltration L}

theorem iInf_sup_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    ⨅ t, x.step t ⊔ y.step (a + b - t) ∈ uIcc (x.step a) (y.step b) := by
  refine ⟨le_iInf fun t => ?_, iInf_le_of_le a (by simp)⟩
  obtain le | le := le_total t a
  · exact inf_le_of_left_le (le_sup_of_le_left (x.antitone_step le))
  · exact inf_le_of_right_le (le_sup_of_le_right (y.antitone_step (by linarith)))

@[irreducible] noncomputable instance instConeAdd : ConeAdd (RealFiltration L) where
  coneAdd x y :=
    have anti : Antitone fun c => ⨅ a, x.step a ⊔ (y.translate a).step c :=
      fun _ _ le => iInf_mono fun a => sup_le_sup_left ((y.translate a).antitone_step le) _
    { step := _
      antitone_step := anti
      iInf_le_step c := le_iInf fun a => ge_of_tendsto
        (tendsto_const_nhds.sup_nhds (tendsto_step_nhdsLT _ c))
        (eventually_nhdsWithin_of_forall fun b lt => iInf₂_le_of_le b lt (iInf_le _ a))
      integrable_mul := anti.integrable_mul_of_mem_uIcc ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) fun c => by
        simpa only [add_halves, step_smul two_ne_zero] using!
          iInf_sup_mem_uIcc x y (c / 2) (c / 2) }

unseal instConeAdd

theorem step_coneAdd_mem_uIcc (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ∈ uIcc (x.step a) (y.step b) :=
  iInf_sup_mem_uIcc x y a b

theorem step_inf_step_le_step_coneAdd (x y : RealFiltration L) (a b : ℝ) :
    x.step a ⊓ y.step b ≤ (x ∔ y).step (a + b) :=
  (step_coneAdd_mem_uIcc ..).1

theorem step_coneAdd_le_sup (x y : RealFiltration L) (a b : ℝ) :
    (x ∔ y).step (a + b) ≤ x.step a ⊔ y.step b :=
  (step_coneAdd_mem_uIcc ..).2

theorem coneAdd_mono (hx : x ≤ x') (hy : y ≤ y') : x ∔ y ≤ x' ∔ y' :=
  fun c => iInf_mono fun a => sup_le_sup (hx a) (hy (c - a))

theorem _root_.mem_uIcc_inf_sup {α : Type*} [Lattice α] [IsModularLattice α] {X X' Y Y' Z : α}
    (hX : X' ≤ X) (hY : Y' ≤ Y) (h : Z ∈ uIcc X Y') (h' : Z ∈ uIcc X' Y) :
    Z ∈ uIcc (X ⊓ Y) (X' ⊔ Y') := by
  constructor
  · calc _ = (Y ⊓ X' ⊔ Y') ⊓ X := by rw [inf_assoc, inf_sup_assoc_of_le _ hY, inf_comm]
      _ = Y ⊓ X' ⊔ Y' ⊓ X := sup_inf_assoc_of_le _ (inf_le_of_right_le hX)
      _ ≤ Z := sup_le (inf_comm X' Y ▸ h'.1) (inf_comm X Y' ▸ h.1)
  · calc Z ≤ (X' ⊔ Y) ⊓ (X ⊔ Y') := le_inf h'.2 h.2
      _ = X' ⊔ Y ⊓ (X ⊔ Y') := sup_inf_assoc_of_le _ (le_sup_of_le_left hX)
      _ = _ := by rw [← inf_sup_assoc_of_le _ hY, inf_comm, sup_left_comm]

theorem step_mem_uIcc_sort_shift (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b))
    (s a b : ℝ) :
    z.step (a + b) ∈ uIcc (((x ⊓ y).translate s).step a) (((x ⊔ y).translate (-s)).step b) := by
  suffices ∀ a b, z.step (a + b) ∈ uIcc (x.step a ⊓ y.step a) (x.step b ⊔ y.step b) by
    simpa [step_translate] using! this (a - s) (b + s)
  intro a b
  obtain le | le := le_total a b
  · exact mem_uIcc_inf_sup (x.antitone_step le) (y.antitone_step le) (between a b)
      (add_comm a b ▸ between b a)
  · exact Icc_subset_uIcc <| Icc_subset_Icc (inf_le_inf_left _ (y.antitone_step le))
      (sup_le_sup_right (x.antitone_step le) _) (between a b)

theorem IsInterleaved.sort_shift {ρ : ℝ} (h : IsInterleaved x y ρ) (hρ : 0 ≤ ρ) :
    IsInterleaved ((x ⊓ y).translate (ρ / 4)) ((x ⊔ y).translate (-(ρ / 4))) (ρ / 2) := by
  have width : x ⊔ y ≤ (x ⊓ y).translate ρ := sup_le (le_inf (x.le_translate_of_nonneg hρ) h.2)
    (le_inf h.symm.2 (y.le_translate_of_nonneg hρ))
  constructor
  · rw [translate_neg_le_iff, translate_neg_le_iff, translate_translate, translate_translate]
    exact width.trans (translate_le_translate le_rfl (by linarith))
  · rw [translate_translate]
    exact translate_le_translate inf_le_sup (by linarith)

theorem exists_dist_lt_of_sort_shift {P : RealFiltration L → RealFiltration L → Prop}
    (start : P x y) (move : ∀ s u v, P u v → P ((u ⊓ v).translate s) ((u ⊔ v).translate (-s)))
    {ε : ℝ} (pos : 0 < ε) : ∃ u v, P u v ∧ dist u v < ε := by
  obtain ⟨δ, δ_pos, small⟩ := exists_pos_mul_lt pos (2 + √(mass L))
  have limit (w : RealFiltration L) : ∀ᶠ R in atTop, dist w (w.truncate R) ^ 2 ≤ δ ^ 2 / 2 :=
    ((tendsto_const_nhds.dist w.tendsto_truncate).pow 2).eventually_le_const (by simp [δ_pos])
  obtain ⟨R, near_x, near_y⟩ := ((limit x).and (limit y)).exists
  have moves (n : ℕ) : ∃ u v u' v', P u v ∧ dist u u' ^ 2 + dist v v' ^ 2 ≤ δ ^ 2 ∧
      IsInterleaved u' v' ((R + R) / 2 ^ n) := by
    induction n with
    | zero =>
      exact ⟨x, y, x.truncate R, y.truncate R, start, by linarith,
        by simpa using (x.isBounded_truncate R).trans (y.isBounded_truncate R).symm⟩
    | succ n ih =>
      obtain ⟨u, v, u', v', h, near, close⟩ := ih
      rw [pow_succ 2, ← div_div]
      refine ⟨_, _, _, _, move ((R + R) / 2 ^ n / 4) u v h, ?_, close.sort_shift (by positivity)⟩
      simpa [dist_translate_sq] using (IsSortingLattice.sort ..).trans near
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (R + R) / 2 ^ n ≤ δ := (((tendsto_pow_atTop_atTop_of_one_lt
    one_lt_two).const_div_atTop _).eventually_le_const δ_pos).exists
  obtain ⟨u, v, u', v', h, near, close⟩ := moves n
  refine ⟨u, v, h, ?_⟩
  calc dist u v ≤ dist u u' + dist v v' + dist u' v' := dist_triangle4_right ..
    _ ≤ δ + δ + δ * √(mass L) := by
        gcongr
        · exact le_of_sq_le_sq (le_of_add_le_of_nonneg_left near (sq_nonneg _)) δ_pos.le
        · exact le_of_sq_le_sq (le_of_add_le_of_nonneg_right near (sq_nonneg _)) δ_pos.le
        · exact (close.mono hn).dist_le δ_pos.le
    _ < ε := by linarith

theorem dist_half_sq_le (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b))
    (w : RealFiltration L) :
    dist w ((2⁻¹ : ℝ≥0) • z) ^ 2 ≤ (dist w x ^ 2 + dist w y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  set m := (2⁻¹ : ℝ≥0) • z
  let Φ (u v : RealFiltration L) := (dist w u ^ 2 + dist w v ^ 2) / 2 - dist u v ^ 2 / 4
  have sort (u v) : Φ (u ⊓ v) (u ⊔ v) ≤ Φ u v := by
    simpa [Φ, IsSortingLattice.dist_inf_sup, div_le_div_iff_of_pos_right] using
      IsSortingLattice.sort w u w v
  have shift (s u v) : Φ (translate u s) (translate v (-s)) = Φ u v := by
    have moved (u c) := w.translate_zero ▸ dist_translate_sq w u 0 c
    simp only [Φ, moved, dist_translate_sq]
    ring
  have limit : (m, m) ∈ closure {p | Φ p.1 p.2 ≤ Φ x y} := Metric.mem_closure_iff.2 fun ε pos => by
    obtain ⟨u, v, ⟨still, le⟩, close⟩ := exists_dist_lt_of_sort_shift
      (P := fun u v => (∀ a b, z.step (a + b) ∈ uIcc (u.step a) (v.step b)) ∧ Φ u v ≤ Φ x y)
      ⟨between, le_rfl⟩
      (fun s u v h => ⟨step_mem_uIcc_sort_shift h.1 s, by grw [shift, sort, h.2]⟩) pos
    have mem : m ∈ uIcc u v := forall_and.1 fun a => by
      simpa [m, step_smul, mul_two] using! still a a
    have near : dist (m, m) (u, v) ≤ dist u v := IsSortingLattice.dist_inf_sup u v ▸
      max_le (IsSortingLattice.dist_le_of_mem_Icc mem left_mem_uIcc)
        (IsSortingLattice.dist_le_of_mem_Icc mem right_mem_uIcc)
    exact ⟨(u, v), le, near.trans_lt close⟩
  calc _ = Φ m m := by simp [Φ]
    _ ≤ Φ x y := (isClosed_le (by fun_prop) continuous_const).closure_subset limit

noncomputable instance : CatZeroCone (RealFiltration L) where
  one_smul := RealFiltration.one_smul
  mul_smul := RealFiltration.mul_smul
  inner_eq x y := dist_comm y 0 ▸ x.inner_def y
  inner_smul_left t x y := x.inner_smul_left y t
  dist_midpoint_sq_le w x y := dist_half_sq_le (step_coneAdd_mem_uIcc x y) w

theorem eq_coneAdd_of_step_mem_uIcc
    (between : ∀ a b, z.step (a + b) ∈ uIcc (x.step a) (y.step b)) : z = x ∔ y := by
  let m := (2⁻¹ : ℝ≥0) • z
  have midpoint : dist m x ^ 2 + dist m y ^ 2 ≤ dist x y ^ 2 / 2 := by
    grw [dist_comm m, dist_comm m, dist_half_sq_le between, dist_half_sq_le between, dist_self,
      dist_self, dist_comm y]
    linarith
  simp only [m, EuclideanCone.dist_sq_eq, EuclideanCone.norm_smul, z.inner_smul_left,
    NNReal.coe_inv, NNReal.coe_two] at midpoint
  exact EuclideanCone.eq_coneAdd_of_norm_sq_add_le_inner (by linarith)

theorem translate_coneAdd_translate (x y : RealFiltration L) (c d : ℝ) :
    x.translate c ∔ y.translate d = (x ∔ y).translate (c + d) :=
  .symm <| eq_coneAdd_of_step_mem_uIcc fun a b => by
    simpa only [step_translate, add_sub_add_comm] using step_coneAdd_mem_uIcc x y (a - c) (b - d)

theorem coneAdd_const (x : RealFiltration L) (c : ℝ) : x ∔ const c = x.translate c := by
  simpa [translate_zero, const, EuclideanCone.coneAdd_zero] using
    translate_coneAdd_translate x 0 0 c

theorem sort_shift_coneAdd (s : ℝ) : (x ⊓ y).translate s ∔ (x ⊔ y).translate (-s) = x ∔ y :=
  (eq_coneAdd_of_step_mem_uIcc (step_mem_uIcc_sort_shift (step_coneAdd_mem_uIcc x y) s)).symm

theorem indicator_coneAdd_indicator (S T : L) :
    indicator S ∔ indicator T = indicator (S ⊔ T) ⊔ (2 : ℝ≥0) • indicator (S ⊓ T) := by
  refine (eq_coneAdd_of_step_mem_uIcc fun a b => ?_).symm
  simp only [uIcc, step_sup, step_smul_indicator, step_indicator, NNReal.coe_two]
  split_ifs <;> first | linarith | simp [*]

theorem inner_const_right (x : RealFiltration L) (c : ℝ) : ⟪x, const c⟫ = c * x.mean := by
    simp [const, inner_translate]

theorem mean_coneAdd (x y : RealFiltration L) : (x ∔ y).mean = x.mean + y.mean := by
  have le (c : ℝ) : c * x.mean + c * y.mean ≤ c * (x ∔ y).mean := by
    simpa only [(const c).inner_comm, inner_const_right] using
      EuclideanCone.inner_add_inner_le (const c) x y
  linarith [le 1, le (-1)]

end RealFiltration
