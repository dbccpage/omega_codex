import Gln.ArtinConjecture.GaloisFields.PadicGroups.TestFunctionsFixed.CharacterTwist
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalTestFunctions
open ArtinGalois.EllipticWhittakerLocal

section topo
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem q1 : 1 < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)

theorem ex_level (V : Set (Matrix (Fin n) (Fin n) x.K)) (hV : V ∈ 𝓝 1) :
    ∃ a : ℕ, ∀ M : Matrix (Fin n) (Fin n) x.K, (∀ i j, ‖(M - 1) i j‖ ≤ (x.q : ℝ) ^ (-(a : ℤ))) → M ∈ V := by
  letI := Matrix.normedAddCommGroup (n := Fin n) (m := Fin n) (α := x.K)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (q1 (x := x)))
  refine ⟨a, fun M hM => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hlt : (x.q : ℝ) ^ (-(a : ℤ)) < ε := by rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow]
  have hpos : (0 : ℝ) ≤ (x.q : ℝ) ^ (-(a : ℤ)) := by positivity
  exact lt_of_le_of_lt ((Matrix.norm_le_iff hpos).mpr hM) hlt

theorem isOpen_det_ne : IsOpen {M : Matrix (Fin n) (Fin n) x.K | M.det ≠ 0} :=
  isOpen_ne_fun (continuous_id.matrix_det) continuous_const

theorem nhd_unit : {M : Matrix (Fin n) (Fin n) x.K | IsUnit M.det} ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K) := by
  have : {M : Matrix (Fin n) (Fin n) x.K | IsUnit M.det} = {M | M.det ≠ 0} := by
    ext M; simp [isUnit_iff_ne_zero]
  rw [this]; exact isOpen_det_ne.mem_nhds (by simp)

theorem norm_det_eq_one_mem_nhds_one : {M : Matrix (Fin n) (Fin n) x.K | ‖M.det‖ = 1} ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) x.K) := by
  have hc : ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => M.det) 1 := (continuous_id.matrix_det).continuousAt
  have h1 : {a : x.K | ‖a‖ = 1} ∈ 𝓝 (1 : x.K) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (1 : x.K) one_pos) ?_
    intro a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have hne : ‖a - 1‖ ≠ ‖(1 : x.K)‖ := by rw [norm_one]; exact ne_of_lt ha
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
    simp only [sub_add_cancel, norm_one] at this
    rw [Set.mem_setOf_eq, this]; exact max_eq_right (le_of_lt ha)
  exact hc.preimage_mem_nhds (by rw [det_one]; exact h1)

theorem contAt_inv (c : Matrix (Fin n) (Fin n) x.K) (hc : c.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => M⁻¹) c := by
  have : (fun M : Matrix (Fin n) (Fin n) x.K => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact ((continuous_id.matrix_det).continuousAt.inv₀ hc).smul (continuous_id.matrix_adjugate).continuousAt

theorem le_sum_sum_abs (f : Fin n → Fin n → ℝ) (i j : Fin n) : f i j ≤ ∑ a, ∑ b, |f a b| := by
  calc f i j ≤ |f i j| := le_abs_self _
    _ ≤ ∑ b, |f i b| := Finset.single_le_sum (f := fun b => |f i b|) (fun b _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ a, ∑ b, |f a b| := Finset.single_le_sum (f := fun a => ∑ b, |f a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)

theorem cpt_bd (C : Set (Matrix (Fin n) (Fin n) x.K)) (hC : IsCompact C) (hu : ∀ c ∈ C, IsUnit c.det) :
    ∃ M : ℝ, ∀ c ∈ C, ∀ i j, ‖c i j‖ ≤ M ∧ ‖c⁻¹ i j‖ ≤ M := by
  have h1 : ∀ i j, ∃ M : ℝ, ∀ c ∈ C, ‖(‖c i j‖ + ‖c⁻¹ i j‖)‖ ≤ M := by
    intro i j
    refine hC.exists_bound_of_continuousOn ?_
    intro c hc
    have hd : c.det ≠ 0 := (hu c hc).ne_zero
    have he : Continuous fun M : Matrix (Fin n) (Fin n) x.K => M i j := continuous_id.matrix_elem i j
    exact ((he.norm.continuousAt).add ((he.continuousAt.comp (contAt_inv c hd)).norm)).continuousWithinAt
  choose M hM using h1
  refine ⟨∑ a, ∑ b, |M a b|, fun c hc i j => ?_⟩
  have := hM i j c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  have h2 := le_sum_sum_abs M i j
  constructor <;> linarith [norm_nonneg (c i j), norm_nonneg (c⁻¹ i j)]

theorem cont_lowMinor (r : ℕ) (h : r ≤ n) : Continuous fun s : Matrix (Fin n) (Fin n) x.K => ArtinGalois.KA.lowMinor s r h := by
  unfold ArtinGalois.KA.lowMinor
  exact (continuous_id.matrix_submatrix (fun i : Fin r => (⟨n - r + i.val, by omega⟩ : Fin n))
    (fun j : Fin r => (⟨j.val, by omega⟩ : Fin n))).matrix_det

theorem cpt_minor (C : Set (Matrix (Fin n) (Fin n) x.K)) (hC : IsCompact C) (hu : ∀ c ∈ C, IsUnit c.det)
    (r : ℕ) (h : r ≤ n) : ∃ y : ℝ, ∀ c ∈ C, ‖ArtinGalois.KA.lowMinor c r h‖ * ‖ArtinGalois.KA.lowMinor c⁻¹ r h‖ ≤ y := by
  obtain ⟨y, hy⟩ := hC.exists_bound_of_continuousOn (f := fun c : Matrix (Fin n) (Fin n) x.K =>
    ‖ArtinGalois.KA.lowMinor c r h‖ * ‖ArtinGalois.KA.lowMinor c⁻¹ r h‖) (by
      intro c hc
      have hd : c.det ≠ 0 := (hu c hc).ne_zero
      exact (((cont_lowMinor r h).norm.continuousAt).mul
        (((cont_lowMinor r h).continuousAt.comp (contAt_inv c hd)).norm)).continuousWithinAt)
  refine ⟨y, fun c hc => ?_⟩
  have := hy c hc
  rw [Real.norm_eq_abs] at this
  exact le_trans (le_abs_self _) this

theorem lowMinor_smul (z : x.K) (s : Matrix (Fin n) (Fin n) x.K) (r : ℕ) (h : r ≤ n) :
    ArtinGalois.KA.lowMinor (z • s) r h = z ^ r * ArtinGalois.KA.lowMinor s r h := by
  unfold ArtinGalois.KA.lowMinor
  rw [show (of fun i j : Fin r => (z • s) (⟨n - r + i.val, by omega⟩ : Fin n) (⟨j.val, by omega⟩ : Fin n)) =
    z • of fun i j : Fin r => s (⟨n - r + i.val, by omega⟩ : Fin n) (⟨j.val, by omega⟩ : Fin n) from by ext; simp]
  rw [det_smul, Fintype.card_fin]

theorem inv_smul_u (z : x.Kˣ) (s : Matrix (Fin n) (Fin n) x.K) :
    ((z : x.K) • s)⁻¹ = (z : x.K)⁻¹ • s⁻¹ := by
  by_cases hs : IsUnit s.det
  · have := Matrix.inv_smul' (A := s) z hs
    rw [Units.smul_def, Units.smul_def] at this
    rw [this]; simp
  · have hs2 : ¬ IsUnit ((z : x.K) • s).det := by
      rw [det_smul]; intro h; exact hs ((IsUnit.mul_iff.mp h).2)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hs, Matrix.nonsing_inv_apply_not_isUnit _ hs2, smul_zero]

theorem whittakerModel_smooth {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sx.SmoothW W := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  have hU : IsOpen {g : x.G n | σ.π g a = a} := σ.smooth a
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  let ι : Matrix (Fin n) (Fin n) x.K → Matrix (Fin n) (Fin n) x.K × (Matrix (Fin n) (Fin n) x.K)ᵐᵒᵖ :=
    fun M => (M, MulOpposite.op M⁻¹)
  have hι : ContinuousAt ι 1 :=
    continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp (contAt_inv 1 (by simp)))
  have h1O : ι 1 ∈ O := by
    have h1 : (1 : x.G n) ∈ {g : x.G n | σ.π g a = a} := by simp
    rw [← hOU] at h1
    have hi : (1 : Matrix (Fin n) (Fin n) x.K)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
    have hι1 : ι 1 = (1, MulOpposite.op 1) := by simp only [ι]; rw [hi]
    rw [hι1]; simpa [Units.embedProduct_apply] using h1
  refine ⟨ι ⁻¹' O, hι.preimage_mem_nhds (hO.mem_nhds h1O), fun g h hh => ?_⟩
  have hmem : h ∈ {g : x.G n | σ.π g a = a} := by
    rw [← hOU]
    have : Units.embedProduct _ h = ι h.val := by
      simp [ι, Units.embedProduct_apply, Matrix.coe_units_inv]
    simp only [Set.mem_preimage]; rw [this]; exact hh
  simp only [Set.mem_setOf_eq] at hmem
  simp only [map_mul, Module.End.mul_apply, hmem]
end topo
end ArtinGaloisProofs.TwistedLocalTestFunctions
