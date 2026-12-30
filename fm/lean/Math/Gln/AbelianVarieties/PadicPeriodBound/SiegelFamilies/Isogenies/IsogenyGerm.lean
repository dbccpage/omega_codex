import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.ConvergentGerms
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.TensorsAndAdjoint
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.PeriodBlocks

open MvPowerSeries Matrix Filter Complex
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {io : ℂ →+* ℂ_[p]} {Z : Lin n g} {z w w' : Fin n → ℂ}
abbrev RectangularPeriodMatrix (g : ℕ) := Matrix (Fin g) (Fin (g + g)) ℂ
def rt (Q : RectangularPeriodMatrix g) : Mat ℂ g := Q.submatrix id (Fin.natAdd g)
def nz (Q : RectangularPeriodMatrix g) : Mat ℂ g := (rt Q)⁻¹ * Q.submatrix id (Fin.castAdd g)

theorem columnTransform_mul_left (A : Mat ℂ g) (Q : RectangularPeriodMatrix g) : rt (A * Q) = A * rt Q := submatrix_id_mul_columns _ _ _
theorem rightBlock_mul_periods (A X : Mat ℂ g) : rt (A * NormalizedPeriodMatrix X) = A := by rw [columnTransform_mul_left, rt, periodMatrix_submatrix_natAdd, Matrix.mul_one]
theorem normalize_mul_periods {A : Mat ℂ g} (h : A.det ≠ 0) (X : Mat ℂ g) : nz (A * NormalizedPeriodMatrix X) = X := by
  rw [nz, rightBlock_mul_periods, submatrix_id_mul_columns, periodMatrix_submatrix_castAdd, nonsing_inv_mul_cancel_left _ _ h.isUnit]
theorem nz_eq {Q : RectangularPeriodMatrix g} (h : (rt Q).det ≠ 0) : Q = rt Q * NormalizedPeriodMatrix (nz Q) := by
  refine matrix_ext_column_blocks _ _ ?_ (rightBlock_mul_periods _ _).symm
  rw [submatrix_id_mul_columns, periodMatrix_submatrix_castAdd, nz, mul_nonsing_inv_cancel_left _ _ h.isUnit]
theorem form (A X : Mat ℂ g) : A * NormalizedPeriodMatrix X * StandardAlternatingMatrix₂ ℂ g * (A * NormalizedPeriodMatrix X)ᵀ = A * (X - Xᵀ) * Aᵀ := by
  simp only [← periodMatrix_mul_symplecticMatrix_mul_transpose, transpose_mul, Matrix.mul_assoc]

theorem mem_mul {a b c : Type} [Fintype b] {B : Subring (Fn n)} {M : (Fin n → ℂ) → Matrix a b ℂ} {N : (Fin n → ℂ) → Matrix b c ℂ}
    (h : ∀ i j, (fun τ => M τ i j) ∈ B) (h' : ∀ i j, (fun τ => N τ i j) ∈ B) (i j) : (fun τ => (M τ * N τ) i j) ∈ B := by
  convert sum_mem (t := Finset.univ) fun k _ => mul_mem (h i k) (h' k j) using 1
  funext τ; simp [mul_apply]
theorem ca_nz (R : Mat ℂ g →ₗ[ℂ] Fin n → ℂ) {Q : (Fin n → ℂ) → RectangularPeriodMatrix g} (h : ∀ i j, (fun τ => Q τ i j) ∈ GermsWithSeriesIn io (Cv n p)) (h0 : (rt (Q 0)).det ≠ 0) (i) :
    (fun τ => R (nz (Q τ)) i) ∈ GermsWithSeriesIn io (Cv n p) := by
  have := mem_mul (N := fun τ => (Q τ).submatrix id (Fin.castAdd g)) (inv_entry_mem_convergent_germs (M := fun τ => rt (Q τ)) (fun i j => h _ _) h0) fun i j => h _ _
  convert sum_mem (t := Finset.univ) fun a _ => sum_mem (t := Finset.univ) fun b _ => mul_mem (this a b) (const_mem_convergentGerms (R (single a b 1) i)) using 1
  funext τ
  conv_lhs => rw [matrix_eq_sum_single (nz (Q τ))]
  simp only [map_sum, Finset.sum_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_one (nz _ a b), ← smul_eq_mul, ← smul_single, map_smul]; rfl

theorem hom_iff {φ : Mx g ℤ} : Hom Φ w w' φ ↔ ∃ A : Mat ℂ g, Φ.P w' * φ.map ((↑) : ℤ → ℂ) = A * Φ.P w := Iff.rfl
theorem comp_section_mem_convergent_of_admissible {G : Fn n} (h : G ∈ Φ.SlowGrowthSubring io z) : G ∘ Φ.sec z ∈ GermsWithSeriesIn io (Cv n p) := ⟨(mem_admissible_iff.1 h).1, mem_convergentSeries_of_polynomialGrowth (mem_admissible_iff.1 h).2⟩

variable (f : Φ.Fam l)
include f
theorem per_eq (hz : z ∈ Φ.T) (i j) : (fun y => Φ.per y i j) = ∑ s, (fun y => (Φ.per y * (Φ.per z)⁻¹) i s) * fun _ => Φ.per z s j := by
  funext y
  conv_lhs => rw [← nonsing_inv_mul_cancel_right _ (Φ.per y) (f.per_unit hz), mul_apply]
  simp
theorem fullPeriodMatrix_entry_mem_admissible (hz : z ∈ Φ.T) (h : Φ.Good io z) (i j) : (fun y => Φ.per y i j) ∈ Φ.SlowGrowthSubring io z := by
  obtain ⟨C, h⟩ := h.2.2.2
  exact per_eq f hz i j ▸ sum_mem fun s _ => mul_mem (f.period_frame_mem_admissible hz h i s) (const_mem_admissible _)
theorem val_per (hz : z ∈ Φ.T) (h : Φ.Good io z) {x} (hx : Φ.Near io z x) :
    (of fun i j => Φ.val io z x fun y => Φ.per y i j) = Jm Φ io z x * (Φ.per z).map io := by
  obtain ⟨C, h'⟩ := h.2.2.2
  ext i j
  have : (⟨_, fullPeriodMatrix_entry_mem_admissible f hz h i j⟩ : Φ.SlowGrowthSubring io z) = ∑ s, ⟨_, f.period_frame_mem_admissible hz h' i s⟩ * ⟨_, const_mem_admissible (Φ.per z s j)⟩ :=
    Subtype.ext (by simpa using per_eq f hz i j)
  refine (congrArg (valHom hx) this).trans ?_
  rw [map_sum, mul_apply]
  exact Finset.sum_congr rfl fun s _ => (map_mul _ _ _).trans (congrArg _ (val_const _))
theorem periodMatrix_entry_mem_convergent (hz : z ∈ Φ.T) (h : Φ.Good io z) (i j) : (fun ξ => Φ.P (Φ.sec z ξ) i j) ∈ GermsWithSeriesIn io (Cv n p) := by
  simp only [period_eq_two_pi_I_mul_periodMatrix]
  exact mul_mem (const_mem_convergentGerms _) (comp_section_mem_convergent_of_admissible (fullPeriodMatrix_entry_mem_admissible f hz h _ _))
theorem sec_det (hz : z ∈ Φ.T) : (of fun e i => partialDerivAt i (fun ξ => Φ.sec z ξ e) 0).det ≠ 0 := by
  obtain ⟨a, b, c⟩ := f.chart.2 z hz
  refine (isUnit_det_of_left_inverse (B := of fun j e => partialDerivAt e (fun τ => Φ.y τ j) (Φ.sec z 0)) ?_).ne_zero
  ext j i
  refine (partialDeriv_comp_eq_sum (F := fun τ => Φ.y τ j) (by rw [b]; exact (analyticAt_pi_iff.1 (f.chart.1 z hz) j).differentiableAt) a.differentiableAt i).symm.trans ?_
  rw [(partialDeriv_eventuallyEq (A := (fun τ => Φ.y τ j) ∘ Φ.sec z) (B := fun ξ => Φ.y z j + ξ j) (c.mono fun ξ h => congrFun h j) i).eq_of_nhds, partialDeriv_const_add_coord]
  simp [one_apply, Pi.single_apply]

variable {c} (hS : Std Φ Z c)
include hS
theorem P_eq (hz : z ∈ Φ.T) : ∃ A : Mat ℂ g, A.det ≠ 0 ∧ Φ.P z = A * NormalizedPeriodMatrix (Z z) := by
  obtain ⟨A, e⟩ := (hS.sieg z hz).2
  obtain ⟨Θ, -, -, hP, -⟩ := f.klein z hz
  refine ⟨A, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun v => ?_)).ne_zero, e⟩
  obtain ⟨x, hx⟩ := Θ.onto v
  exact ⟨NormalizedPeriodMatrix (Z z) *ᵥ rc x, by rw [mulVec_mulVec, ← e, ← hP, hx]⟩
theorem section_coord_mem_convergent (hz : z ∈ Φ.T) (h : Φ.Good io z) (i) : (fun ξ => Φ.sec z ξ i) ∈ GermsWithSeriesIn io (Cv n p) := by
  obtain ⟨R, hR⟩ := Z.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hS.rng.1)
  refine of_congr (ca_nz R (periodMatrix_entry_mem_convergent f hz h) ?_ i) ((f.sec_mem hz).mono fun ξ k => ?_)
  · obtain ⟨A, a, e⟩ := P_eq f hS hz
    rwa [(f.chart.2 z hz).2.1, e, rightBlock_mul_periods]
  · obtain ⟨A, a, e⟩ := P_eq f hS k
    simp only [e, normalize_mul_periods a]
    exact congrFun (LinearMap.congr_fun hR _) i
omit hS

theorem germ (hS : Std Φ Z 0) (hw : w ∈ Φ.T) (hw' : w' ∈ Φ.T) (h : Φ.Good io w) (h' : Φ.Good io w') {φ : Mx g ℤ} {μ : ℕ} (μ0 : μ ≠ 0)
    (hφ : φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g) (ho : Hom Φ w w' φ) : ∃ H : (Fin n → ℂ) → Fin n → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = w' ∧
      (∀ᶠ ξ in nhds 0, H ξ ∈ Φ.T ∧ Hom Φ (Φ.sec w ξ) (H ξ) φ) ∧ ∀ i, (fun ξ => Φ.y (H ξ) i - Φ.y w' i) ∈ GermsWithSeriesIn io (Cv n p) := by
  obtain ⟨R, hR⟩ := Z.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hS.rng.1)
  have hR : ∀ t, R (Z t) = t := LinearMap.congr_fun hR
  have m0 : (μ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 μ0
  have e0 : (φ.map ((↑) : ℤ → ℂ))ᵀ * StandardAlternatingMatrix₂ ℂ g * φ.map (↑) = (μ : ℂ) • StandardAlternatingMatrix₂ ℂ g := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hφ
    rw [map_mul, map_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ] at this
    simp only [RingHom.mapMatrix_apply, symplecticForm_map] at this
    exact this
  simp only [hom_iff] at ho ⊢
  generalize φ.map ((↑) : ℤ → ℂ) = φ at *
  obtain ⟨e1, -, e2⟩ := LevelRing.Z.mul_adj m0 e0
  obtain ⟨ψ, e1⟩ : ∃ ψ : Mx g ℂ, ψ * φ = 1 := ⟨(μ : ℂ)⁻¹ • _, by rw [Matrix.smul_mul, e1, inv_smul_smul₀ m0]⟩
  have e3 : (μ : ℂ) • (ψ * StandardAlternatingMatrix₂ ℂ g * ψᵀ) = StandardAlternatingMatrix₂ ℂ g := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.one_mul, Matrix.mul_assoc,
      ← transpose_mul, e1, transpose_one, Matrix.mul_one]
  obtain ⟨a, ho⟩ := ho
  obtain ⟨A', a', b'⟩ := P_eq f hS hw'
  have e4 : A' * NormalizedPeriodMatrix (Z w') = a * (Φ.P w * ψ) := by
    rw [← Matrix.mul_assoc, ← ho, Matrix.mul_assoc, mul_eq_one_comm.1 e1, Matrix.mul_one, b']
  have e5 := congrArg rt e4
  rw [rightBlock_mul_periods, columnTransform_mul_left] at e5
  have s0 := (f.chart.2 w hw).2.1
  have d0 : (rt (Φ.P (Φ.sec w 0) * ψ)).det ≠ 0 := by
    rw [e5, det_mul] at a'
    rw [s0]; exact right_ne_zero_of_mul a'
  have cQ := mem_mul (N := fun _ => ψ) (periodMatrix_entry_mem_convergent f hw h) fun _ _ => const_mem_convergentGerms _
  have cH := ca_nz R cQ d0
  have aH := analyticAt_pi_iff.2 fun i => (cH i).1
  have H0 : R (nz (Φ.P (Φ.sec w 0) * ψ)) = w' := by
    rw [s0] at d0 ⊢
    rw [nz_eq d0, ← Matrix.mul_assoc, ← e5] at e4
    rw [← normalize_mul_periods a' (nz _), ← e4, normalize_mul_periods a', hR]
  have tH := tend aH H0
  refine ⟨_, aH, H0, ?_, mem_convergentGerms_of_jacobian_ne_zero (u := fun ξ => Φ.y (R (nz (Φ.P (Φ.sec w ξ) * ψ))) - Φ.y w')
    (((f.chart.1 w' hw').comp_of_eq aH H0).sub analyticAt_const) (by rw [H0, sub_self]) (section_coord_mem_convergent f hS hw' h')
    (fun e => of_congr (cH e) ((tH.eventually (eventually_section_coordinate_sub f hw')).mono fun ξ k => (congrFun k e).symm)) (sec_det f hw')⟩
  filter_upwards [tH.eventually (f.dom.1.mem_nhds hw'), f.sec_mem hw,
    (D.analyticAt_matrix_det₄ (M := fun ξ => rt (Φ.P (Φ.sec w ξ) * ψ)) fun _ _ => (cQ _ _).1).continuousAt.eventually_ne d0] with ξ k1 k2 k3
  refine ⟨k1, ?_⟩
  generalize Φ.sec w ξ = τ at *
  obtain ⟨A, -, b⟩ := P_eq f hS k2
  obtain ⟨A₁, -, b₁⟩ := P_eq f hS k1
  have e6 := nz_eq k3
  obtain ⟨t, ht⟩ : nz (Φ.P τ * ψ) ∈ Set.range Z := (hS.rng.2 _).2 ⟨by
    have : (μ : ℂ) • (Φ.P τ * ψ * StandardAlternatingMatrix₂ ℂ g * (Φ.P τ * ψ)ᵀ) = Φ.P τ * StandardAlternatingMatrix₂ ℂ g * (Φ.P τ)ᵀ := by
      conv_rhs => rw [← e3]
      simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    rw [e6, form, show Φ.P τ * StandardAlternatingMatrix₂ ℂ g * (Φ.P τ)ᵀ = 0 by rw [b, form, (hS.sieg τ k2).1.1.eq]; simp, smul_eq_zero_iff_right m0,
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_transpose _ k3.isUnit)).mul_left_eq_zero, ((isUnit_iff_isUnit_det _).2 k3.isUnit).mul_right_eq_zero] at this
    exact (sub_eq_zero.1 this).symm, fun _ _ h => (h rfl).elim⟩
  refine ⟨A₁ * (rt (Φ.P τ * ψ))⁻¹, ?_⟩
  rw [b₁, ← ht, hR, ht, Matrix.mul_assoc, Matrix.mul_assoc, ← nonsing_inv_mul_cancel_left _ (NormalizedPeriodMatrix _) k3.isUnit, ← e6,
    Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_one]

end MumfordTateTateForms.LG.LevelRing.W
