import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.Integrability.DeterminantShell

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem lf (h1 : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (h2 : ArchimedeanRankinSelberg.St_lin) (h3 : ArchimedeanWhittakerIntegrals.St_sc) (𝕜 : Type) [RCLike 𝕜] : ∃ (μ : Measure 𝕜) (Kp : ∀ n, Subgroup (GL (Fin n) 𝕜)), LF μ (dd 𝕜) Kp := by
  let Kp : ∀ n, Subgroup (GL (Fin n) 𝕜) := fun n =>
    { carrier := {o | IsUnitaryGL o}
      one_mem' := (h1 𝕜 n).2.1
      mul_mem' := fun a b => ((h1 𝕜 n).2.2.1 _ a).2.2.2 _ b
      inv_mem' := fun a => ((h1 𝕜 n).2.2.1 _ a).2.2.1 }
  refine ⟨Measure.addHaar, Kp, inferInstance, Module.finrank_pos, measure_singleton 0, h3 𝕜 _ inferInstance, ⟨2, by simp⟩, fun n => ?_,
    fun n => ⟨(h1 𝕜 n).1, fun κ hκ => ⟨((h1 𝕜 n).2.2.1 κ hκ).1, ((h1 𝕜 n).2.2.1 κ hκ).2.1⟩⟩, fun n => (h1 𝕜 n).2.2.2.1, fun n g => ?_, fun n σ g hg => ?_,
    fun n κ hκ => unitary_blockEmbedding_succ κ hκ⟩
  · obtain ⟨a, -, b, c⟩ := h2 𝕜 Measure.addHaar inferInstance n n
    exact ⟨a, b, c⟩
  · obtain ⟨x, x', a, b, c⟩ := car g
    exact ⟨x, a, x', b, c⟩
  · show g.val * g.valᴴ = 1
    rw [hg, conjTranspose_permMatrix, ← permMatrix_mul]
    simp

def nm (x : GL (Fin n) 𝕜) : ℝ := ∑ a, ∑ b, ‖x.val a b‖
def ph (x : GL (Fin n) 𝕜) : ℝ := ‖x.val.det‖ / nm x ^ n

theorem norm_entry_le_nm (x : GL (Fin n) 𝕜) (a b : Fin n) : ‖x.val a b‖ ≤ nm x :=
  (Finset.single_le_sum (f := fun b => ‖x.val a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x.val a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
theorem matrixNorm_pos (x : GL (Fin (m + 1)) 𝕜) : 0 < nm x := by
  by_contra h
  refine det_ne x (det_eq_zero_of_row_eq_zero 0 fun b => norm_le_zero_iff.1 ((norm_entry_le_nm x 0 b).trans (not_lt.1 h)))
theorem continuous_nm₂ : Continuous (nm : GL (Fin n) 𝕜 → ℝ) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (Units.continuous_val.matrix_elem a b).norm
theorem lpBoundAuxiliary_pos (x : GL (Fin (m + 1)) 𝕜) : 0 < ph x := div_pos (norm_pos_iff.2 (det_ne x)) (pow_pos (matrixNorm_pos x) _)
theorem measurable_ph₃ : Measurable (ph : GL (Fin n) 𝕜 → ℝ) := continuous_det_val₂.norm.measurable.div (continuous_nm₂.measurable.pow_const _)
theorem ph_scalar_mul (z : 𝕜ˣ) (x : GL (Fin n) 𝕜) : ph (blockScalarDiagonal n z * x) = ph x := by
  have e : nm (blockScalarDiagonal n z * x) = ‖z.val‖ * nm x := by simp only [nm, scalar_mul_val_apply₃, norm_mul, Finset.mul_sum]
  rw [ph, e, det_scalar_mul₂, norm_mul, norm_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.2 z.ne_zero)), ph]

theorem E_ge (t : Fin (m + 1) → 𝕜ˣ) (T : ℝ) (h : ∀ i, ‖(t i).val‖ ≤ T) : (∏ i, ‖(t i).val‖ / T) ^ m ≤ E t := by
  have p := BruhatCellMinorBound.npos t
  have T0 : 0 < T := (p 0).trans_le (h 0)
  rw [← Finset.prod_pow, E]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), div_self (p i).ne', min_self, one_mul]
  have : (‖(t i).val‖ / T) ^ m = ∏ _j ∈ Finset.univ.erase i, ‖(t i).val‖ / T := by simp [div_pow]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun j _ => le_min ((div_le_one T0).2 (h i)) (div_le_div_of_nonneg_left (p i).le (p j) (h j))

theorem ph_lp_bound (hmat : ReductionTheory.St_mat) {μ Kp} (L : LF (K := 𝕜) μ (dd 𝕜) Kp) (b p : ℝ) (hb : dd 𝕜 * m / 2 ≤ b) (hp : 2 < p) (ν : Measure (SL (m + 1) 𝕜)) (hν : ν.IsHaarMeasure) :
    MemLp (fun h => ph h.1 ^ b) (ENNReal.ofReal p) ν := by
  have : BorelSpace (SL (m + 1) 𝕜) := ⟨rfl⟩
  have b0 : 0 ≤ b := le_trans (by positivity) hb
  obtain ⟨ε, hε, h⟩ := lp (hmat 𝕜 (m + 1)) L (fun x => ph x ^ b) (measurable_ph₃.pow_const b) (fun x => Real.rpow_nonneg (lpBoundAuxiliary_pos x).le _) (fun θ θ0 θ1 => by
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
    have N0 : 0 < N := by positivity
    refine ⟨((N * N) ^ (m + 1)) ^ b, by positivity, fun x hx x' hx' t => ?_⟩
    set g := x * dg t * x' with hg
    have g0 := matrixNorm_pos g
    have hT : ∀ i, ‖(t i).val‖ ≤ N * N * nm g := fun i => by
      have e : (dg t).val = x.inv * g.val * x'.inv := congrArg Units.val (show dg t = x⁻¹ * g * x'⁻¹ by rw [hg]; group)
      have := mat_mul _ _ (mat_mul _ _ (fun a b => (((L.cpt _).2 x hx).1 a b).2) (norm_entry_le_nm g)) (fun a b => (((L.cpt _).2 x' hx').1 a b).2) i i
      rw [← e, ModulusCharacterTriangular.diagonalUnit_val₉, diagonal_apply_eq] at this
      linarith
    have e1 : ph g = (N * N) ^ (m + 1) * ∏ i, ‖(t i).val‖ / (N * N * nm g) := by
      rw [ph, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow (N * N)]
      conv_lhs => rw [hg, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul, ((L.cpt _).2 x hx).2, ((L.cpt _).2 x' hx').2, BruhatCellMinorBound.det_dg_eq_prod,
        one_mul, mul_one, norm_prod, ← hg]
      field_simp
    have h1 := E_ge t _ hT
    have h2 : ∏ i, ‖(t i).val‖ / (N * N * nm g) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ => (div_le_one (by positivity)).2 (hT i)
    have h3 : 0 < ∏ i, ‖(t i).val‖ / (N * N * nm g) := Finset.prod_pos fun i _ => div_pos (BruhatCellMinorBound.npos t i) (by positivity)
    rw [e1]
    generalize ∏ i, ‖(t i).val‖ / (N * N * nm g) = φ at h1 h2 h3
    rw [Real.mul_rpow (by positivity) h3.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h1) (by positivity))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h3.le, ← Real.rpow_mul h3.le]
    refine Real.rpow_le_rpow_of_exponent_ge h3 h2 (le_trans ?_ hb)
    have : (0 : ℝ) ≤ dd 𝕜 * m := by positivity
    nlinarith) p hp
  refine (h ν hν).of_le ((measurable_ph₃.pow_const b).comp continuous_subtype_val.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have a1 := Real.rpow_nonneg (lpBoundAuxiliary_pos x.1).le b
  have a2 := Real.one_le_rpow (sz1 x.1) hε.le
  rw [Real.norm_of_nonneg a1, Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right a1 a2

end GeneralLinearForms.Proofs₂.TemperedSphericalParameters_int
