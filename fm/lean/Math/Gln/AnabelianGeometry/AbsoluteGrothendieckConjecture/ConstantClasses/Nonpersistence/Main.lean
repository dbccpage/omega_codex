import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.GramBilinearForm

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_mul_prime_pow_le {c C : ℝ} {n0 : ℕ} (hc : 0 ≤ c) (h : ∀ n, n0 ≤ n → c * (p : ℝ) ^ n ≤ C) : c = 0 := by
  by_contra h0
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm h0)
  obtain ⟨n, h1, h2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp).eventually_gt_atTop (C / c)).and
    (eventually_ge_atTop n0)).exists
  have := h n h2
  rw [div_lt_iff₀ hc'] at h1
  linarith

theorem dim_eq_two_mul_finrank_kerY (hI : Inv_Cut p) (hB : GramInverseNormBound p) (hL : Line_Cut p) (h R : ℕ) (D : PlaneClassData p h R) :
    D.m = 2 * Module.finrank D.K D.KernelZeroConstantTerm ∧
    ((∀ w ∈ D.KernelZeroConstantTerm, ∀ r, ∃ v', Hol D.β v' ∧ w r = PowerSeries.X * v') → D.m = 0) := by
  have := finiteDimensional_eigenspace₂ D
  obtain ⟨CE, n0, h0⟩ := hI h R D
  obtain ⟨C, n1, h1⟩ := hB h R D CE
  obtain ⟨C', h2⟩ := hL h R D CE C
  obtain ⟨n', e0, g0, hf0, -⟩ := h0 n0 le_rfl
  have hnd := eigenspaceBilinForm_nondegenerate D hf0
  let Y : Fin R → Module.Dual D.K D.Kx := fun r =>
    { toFun := fun w => PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  let v : Fin R → D.Kx := fun r => ((eigenspaceBilinForm D).toDual hnd).symm (Y r)
  have hv : ∀ r (w : D.Kx), eigenspaceBilinForm D w (v r) = PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r) :=
    fun r w => by rw [eigenspaceBilinForm_symm]; exact LinearMap.BilinForm.apply_toDual_symm_apply (Y r) w
  have key : ∀ n, max n0 n1 ≤ n → ∀ r0,
      (∀ r, ‖PowerSeries.constantCoeff ((v r0 : Fin R → PowerSeries D.K) r)‖ * (p : ℝ) ^ n ≤ C') ∧
      ((∀ r, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ (v r0 : Fin R → PowerSeries D.K) r = PowerSeries.X * v') →
        ∀ r, ‖PowerSeries.coeff 1 ((v r0 : Fin R → PowerSeries D.K) r)‖ * (p : ℝ) ^ n ≤ C') := by
    intro n hn r0
    obtain ⟨n', e, g, hf, hs⟩ := h0 n (le_of_max_le_left hn)
    obtain ⟨V, q, ht⟩ := h1 n (le_of_max_le_right hn) n' e g hf hs
    obtain ⟨ha, hb⟩ := h2 n n' e g V q hf ht (Matrix.of fun i r => co (e i r) 0 0)
      (Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K)) (fun _ _ => rfl) (fun _ _ => rfl)
    have hd := dual_vector_eq_sum_frame D hf r0 (v r0) (hv r0)
    refine ⟨fun r => ?_, hb r0 _ hd⟩
    have := ha r0 r
    rw [Matrix.mul_apply] at this
    rw [hd r, map_sum]
    convert this using 4 with k
    rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_restrictYZero]
    rfl
  have hvY : ∀ r0, (v r0 : Fin R → PowerSeries D.K) ∈ D.KernelZeroConstantTerm := fun r0 =>
    (mem_kerY_iff D _).mpr ⟨(v r0).2, fun r => norm_eq_zero.mp
      (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).1 r)⟩
  let P : Submodule D.K D.Kx := D.KernelZeroConstantTerm.comap D.Kx.subtype
  have hP : Module.finrank D.K P = Module.finrank D.K D.KernelZeroConstantTerm :=
    (Submodule.comapSubtypeEquivOfLe fun w hw => ((mem_kerY_iff D w).mp hw).1).finrank_eq
  have hiso : ∀ w ∈ P, ∀ w' ∈ P, eigenspaceBilinForm D w w' = 0 := fun w hw w' hw' => by
    rw [eigenspaceBilinForm_apply, D.kernelPairCondition₂ w w.2 w' w'.2 ((mem_kerY_iff D _).mp hw).2 ((mem_kerY_iff D _).mp hw').2, map_zero]
  have hPP : (eigenspaceBilinForm D).orthogonal P = P := by
    refine le_antisymm (fun w hw => ?_) fun w hw w' hw' => hiso w' hw' w hw
    refine (mem_kerY_iff D _).mpr ⟨w.2, fun r => ?_⟩
    have : eigenspaceBilinForm D (v r) w = 0 := hw (v r) (hvY r)
    rw [eigenspaceBilinForm_symm, hv] at this
    exact this
  have hd := LinearMap.BilinForm.finrank_orthogonal hnd P
  have hle := Submodule.finrank_le P
  rw [hPP, hP] at hd
  rw [hP] at hle
  refine ⟨by unfold PlaneClassData.m; omega, fun hs => ?_⟩
  have hv0 : ∀ r0, v r0 = 0 := fun r0 => Subtype.ext (eq_zero_of_coeff_zero_one_eq_zero D (v r0).2 fun r =>
    ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ((mem_kerY_iff D _).mp (hvY r0)).2 r,
      norm_eq_zero.mp (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).2 (fun r' => by
        obtain ⟨v', a, b⟩ := hs _ (hvY r0) r'
        exact ⟨v', a _ (D.r_pos n), b⟩) r)⟩)
  have hall : ∀ w : D.Kx, w ∈ P := fun w => (mem_kerY_iff D _).mpr ⟨w.2, fun r => (hv r w).symm.trans (by rw [hv0, map_zero])⟩
  have : Subsingleton D.Kx := ⟨fun a b => by
    rw [hnd.1 a fun w => hiso a (hall a) w (hall w), hnd.1 b fun w => hiso b (hall b) w (hall w)]⟩
  exact Module.finrank_zero_of_subsingleton

theorem main_cut (hI : Inv_Cut p) (hB : GramInverseNormBound p) (hL : Line_Cut p) : Main_Cut p := fun h R D =>
  ⟨(dim_eq_two_mul_finrank_kerY hI hB hL h R D).1.le, (dim_eq_two_mul_finrank_kerY hI hB hL h R D).2⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Top
