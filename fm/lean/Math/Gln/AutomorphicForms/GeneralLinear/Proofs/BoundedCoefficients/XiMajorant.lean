import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.Existence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_xiQ
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.ReductionTheory Metric GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.BoundedCoefficients

section
variable {K : Type} [NormedField K] {m d : ℕ}

theorem nd_nonneg₂ (g : GL (Fin (m + 1)) K) : 0 ≤ nd g := by unfold nd; positivity
theorem det_pos (g : GL (Fin (m + 1)) K) : 0 < ‖g.val.det‖ := norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem continuous_nd : Continuous (nd : GL (Fin (m + 1)) K → ℝ) :=
  ((continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => (Units.continuous_val.matrix_elem a b).norm).pow _).div
    Units.continuous_val.matrix_det.norm fun g => (det_pos g).ne'
theorem ent_le (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a b) : ‖g a b‖ ≤ ∑ a, ∑ b, ‖g a b‖ :=
  (Finset.single_le_sum (f := fun b => ‖g a b‖) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖g a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
theorem sum_le {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C : ℝ} (h : ∀ a b, ‖g a b‖ ≤ C) : ∑ a, ∑ b, ‖g a b‖ ≤ (m + 1 : ℕ) * ((m + 1 : ℕ) * C) :=
  (Finset.sum_le_sum (g := fun _ => (m + 1 : ℕ) * C) fun a _ => (Finset.sum_le_sum (g := fun _ => C) fun b _ => h a b).trans (by simp)).trans (by simp)

theorem exists_nd_mul_le_of_isCompact (Ω : Set (GL (Fin (m + 1)) K)) (hΩ : IsCompact Ω) : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ Ω, ∀ g, nd (z * g) ≤ a * nd g := by
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn (continuous_nd (K := K) (m := m)).continuousOn
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  have N0 : 0 < N := by positivity
  refine ⟨(N * N * N) ^ (m + 1) * (|B| + 1), by positivity, fun z hz g => ?_⟩
  have h1 := sum_le (mat_mul z.val g.val (ent_le _) (ent_le _))
  have h2 : nd (z * g) ≤ (N * N * N) ^ (m + 1) * nd z * nd g := by
    unfold nd
    rw [Units.val_mul, det_mul, norm_mul, mul_assoc ((N * N * N) ^ (m + 1)), div_mul_div_comm, ← mul_div_assoc, ← mul_pow, ← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h1.trans (le_of_eq (by ring))) _) (by positivity)
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (nd_nonneg₂ g))
  linarith [(le_abs_self _).trans (hB z hz), le_abs_self B]

theorem le_nd_unipotent_mul_dg_mul {y κ : GL (Fin (m + 1)) K} (hy : Uni y) (t : Fin (m + 1) → Kˣ) (hκ : HasEntriesBoundedBy 1 κ) (hd : ‖κ.val.det‖ = 1) :
    ‖(t (Fin.last m)).val‖ ^ (m + 1) / ∏ i, ‖(t i).val‖ ≤ nd (y * dg t * κ) := by
  have e1 : ‖(y * dg t * κ).val.det‖ = ∏ i, ‖(t i).val‖ := by rw [Units.val_mul, det_mul, norm_mul, hd, mul_one, GindikinKarpelevichIntegral.det_unipotent_mul_diagonalUnit y t hy, norm_prod]
  rw [nd, e1]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have e2 := GindikinKarpelevichIntegral.unipotent_mul_diagonal_apply y t hy (Fin.last m) (Fin.last m) le_rfl
  rw [if_pos rfl, ← mul_inv_cancel_right (y * dg t) κ, Units.val_mul, Matrix.mul_apply] at e2
  rw [← e2]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖(y * dg t * κ).val a b‖) (fun _ _ => by positivity) (Finset.mem_univ (Fin.last m))))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hκ b _).2

theorem bd_le_dh_rpow_mul_rpow (t : Fin (m + 1) → Kˣ) (σ Y : ℝ) (hσ : 0 ≤ σ) (h : ‖(t (Fin.last m)).val‖ ^ (m + 1) / ∏ i, ‖(t i).val‖ ≤ Y) :
    bd d σ (fun i => t i.castSucc * (t (Fin.last m))⁻¹) ≤ dh t ^ (d : ℝ) * Y ^ (d * σ) := by
  have e1 : dh t = ∏ i : Fin m, ‖(t i.castSucc * (t (Fin.last m))⁻¹).val‖ ^ ((m : ℝ) / 2 - i.val) := by
    have : t = (fun _ => t (Fin.last m)) * fun i => t i * (t (Fin.last m))⁻¹ := by funext i; simp
    conv_lhs => rw [this, ModulusCharacterTriangular.torusModulus_mul, dh_const_eq_one, one_mul, dh, Fin.prod_univ_castSucc]
    simp
  have p := BruhatCellMinorBound.npos t
  have e2 : ‖(t (Fin.last m)).val‖ ^ (m + 1) / ∏ i, ‖(t i).val‖ = ∏ i : Fin m, ‖(t i.castSucc * (t (Fin.last m))⁻¹).val‖⁻¹ := by
    simp only [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, mul_inv, inv_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_inv_distrib, Fin.prod_univ_castSucc]
    have := (p (Fin.last m)).ne'
    have := (Finset.prod_pos fun (i : Fin m) (_ : i ∈ Finset.univ) => p i.castSucc).ne'
    field_simp
    ring
  rw [e2] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h (by positivity)) (Real.rpow_nonneg (ModulusCharacterTriangular.torusModulus_pos t).le _))
  rw [e1, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Finset.prod_mul_distrib, bd]
  refine Finset.prod_congr rfl fun i _ => ?_
  have p : 0 < ‖(t i.castSucc * (t (Fin.last m))⁻¹).val‖ := norm_pos_iff.2 (Units.ne_zero _)
  rw [← Real.rpow_mul p.le, Real.inv_rpow p.le, ← Real.rpow_neg p.le, ← Real.rpow_add p]
  congr 1; ring

theorem nd_mul_dg_mul_le_div {x x' : GL (Fin (m + 1)) K} (hx : HasEntriesBoundedBy 1 x) (hx' : HasEntriesBoundedBy 1 x') (t : Fin (m + 1) → Kˣ) (h : ∏ i, ‖(t i).val‖ = 1) (hd : ‖(x * dg t * x').val.det‖ = 1) :
    nd (x * dg t * x') ≤ (((m + 1 : ℕ) : ℝ) ^ 4) ^ (m + 1) / E t := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(t i).val‖) ⟨0, Finset.mem_univ _⟩
  have p := BruhatCellMinorBound.npos t
  have h1 : ∀ a b, ‖(dg t).val a b‖ ≤ ‖(t j).val‖ := fun a b => by
    rw [ModulusCharacterTriangular.diagonalUnit_val₉, diagonal_apply]
    split_ifs
    exacts [hj a (Finset.mem_univ _), by simp]
  have h2 := sum_le (mat_mul _ x'.val (mat_mul x.val _ (fun a b => (hx a b).1) h1) fun a b => (hx' a b).1)
  have h3 : E t * ‖(t j).val‖ ^ (m + 1) ≤ 1 := by
    have : E t ≤ ∏ i, ‖(t i).val‖ / ‖(t j).val‖ := Finset.prod_le_prod₀ (fun i _ => (Finset.prod_pos fun j _ => mpos t i j).le) fun i _ =>
      (prod_le_term _ (fun j => (mpos t i j).le) (fun _ => min_le_left _ _) j).trans (min_le_right _ _)
    rwa [Finset.prod_div_distrib, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_div_iff₀ (pow_pos (p j) _)] at this
  rw [nd, hd, div_one, le_div_iff₀ (E_pos t)]
  calc _ ≤ (((m + 1 : ℕ) : ℝ) ^ 4 * ‖(t j).val‖) ^ (m + 1) * E t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h2.trans (le_of_eq (by ring))) _) (E_pos t).le
    _ = (((m + 1 : ℕ) : ℝ) ^ 4) ^ (m + 1) * (E t * ‖(t j).val‖ ^ (m + 1)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3
end

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem exists_lintegral_compact_enorm_le_majorant {m : ℕ} {D : GL (Fin (m + 1)) K → ℝ} {ν} (hm : MatApi K (m + 1)) (L : LF μ d Kp) (hD : IsIwasawaHalfModulus (Kp (m + 1)) D) (hν : IsHaarProbabilityOn (Kp (m + 1)) ν)
    (hX : ∀ g, X d D ν g ≠ ⊤) (ν' : Measure (GL (Fin (m + 1)) K)) (σ : ℝ) (Y : Type) (W : Y → GL (Fin (m + 1)) K → ℂ) (Ω : Set (GL (Fin (m + 1)) K))
    (h1 : ν'.IsHaarMeasure) (hσ : 0 ≤ σ) (hZ : ∀ y, NormInvariantUnipotentCentre (W y)) (hP : UniformTorusBound d σ W) (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ y g, ∫⁻ z in Ω, ‖W y (z * g)‖ₑ ∂ν' ≤ ENNReal.ofReal (C * ((X d D ν g).toReal * nd g ^ (d * σ))) := by
  have := right_inv L ν'
  obtain ⟨C, hC⟩ := hP _ (L.cpt (m + 1)).1
  have hS : IsCompact (Ω * (Kp (m + 1) : Set _)) := hΩ.mul (L.cpt _).1
  have R := ModulusCharacterTriangular.rules hm _ (dec L) D hD
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (f := fun x => D x ^ (d : ℝ)) (hD.1.rpow_const fun x => Or.inl (R x).1.ne').continuousOn
  set s := (d : ℝ) * σ with hs
  obtain ⟨a, a0, ha⟩ := exists_nd_mul_le_of_isCompact Ω hΩ
  refine ⟨|C| * a ^ s * (|B| * (ν' (Ω * (Kp (m + 1) : Set _))).toReal), fun y g => ?_⟩
  have z0 : 0 ≤ nd g := nd_nonneg₂ g
  have p1 : ∀ z ∈ Ω, ‖W y (z * g)‖ₑ ≤ ENNReal.ofReal (|C| * a ^ s * nd g ^ s) * ENNReal.ofReal (D (z * g) ^ (d : ℝ)) := by
    intro z hz
    obtain ⟨u, t, κ, hu, hκ, hg⟩ := dec L (z * g)
    have ht := (le_nd_unipotent_mul_dg_mul hu t ((L.cpt _).2 κ hκ).1 ((L.cpt _).2 κ hκ).2).trans (hg ▸ ha z hz g)
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (by positivity), hg, hD.2 u t κ hκ hu]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := (hZ y).1 u (dg t * κ) hu
    beta_reduce at e1
    rw [mul_assoc u, e1, diagonal_eq_scalar_mul_blockEmbedding_diagonal hm t, mul_assoc, (hZ y).2]
    have e2 := bd_le_dh_rpow_mul_rpow (d := d) t σ _ hσ ht
    rw [Real.mul_rpow a0.le z0] at e2
    refine (hC y _ κ hκ).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.prod_nonneg fun _ _ => by positivity)).trans ?_)
    refine (mul_le_mul_of_nonneg_left e2 (abs_nonneg C)).trans (le_of_eq ?_)
    ring
  have hf : Measurable fun x => ENNReal.ofReal (D (x * g) ^ (d : ℝ)) := (measurable_ofReal_rpow_of_isD hD).comp (measurable_mul_const g)
  have p2 : ∫⁻ z in Ω * (Kp (m + 1) : Set _), ENNReal.ofReal (D (z * g) ^ (d : ℝ)) ∂ν' ≤
      ENNReal.ofReal |B| * X d D ν g * ν' (Ω * (Kp (m + 1) : Set _)) := by
    rw [avg hν _ _ hS.measurableSet (mul_mem_set_mul_subgroup_iff _ _) _ hf, ← setLIntegral_const]
    refine setLIntegral_mono' hS.measurableSet fun x hx => ?_
    rw [X_shift hm L hD hν]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hB x hx).trans (le_abs_self B)))) _
  refine (setLIntegral_mono' hΩ.measurableSet p1).trans ?_
  rw [lintegral_const_mul _ hf]
  refine (mul_le_mul_right ((lintegral_mono_set (Set.subset_mul_left _ (Kp (m + 1)).one_mem)).trans p2) _).trans (le_of_eq ?_)
  conv_lhs => rw [← ENNReal.ofReal_toReal (hX g), ← ENNReal.ofReal_toReal (hS.measure_lt_top (μ := ν')).ne]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end GeneralLinearForms.Proofs₂.BoundedCoefficients_xiQ
