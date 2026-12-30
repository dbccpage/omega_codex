import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.HeckeEigenfunctions
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section integ
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable {Q : QS G} {n : ℕ} {t : GL (Fin (2 * n + 1)) Q.x.K} {c : ℂ} {ω : Q.x.Kˣ →* ℂˣ}

theorem near_one_nhds {ε : ℝ} (hε : 0 < ε) :
    {X : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K | ∀ i j, ‖(X - 1) i j‖ ≤ ε} ∈
      𝓝 (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) := by
  have h1 : ∀ i j, ∀ᶠ M in 𝓝 (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K), ‖(M - 1) i j‖ < ε := by
    intro i j
    have hc : Continuous fun M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K => ‖(M - 1) i j‖ :=
      continuous_norm.comp ((continuous_id.sub continuous_const).matrix_elem i j)
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h1 i j] with M hM i j
    using (hM i j).le

theorem basicFunction_eventually_const (hω : IsUnramifiedLocalCharacter ω) (ht : t.val.IsDiag) (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K)
    (hM : M.det ≠ 0) : ∀ᶠ M' in 𝓝 M, conjugateMaximalCompactTestFunction Q n t c ω M' = conjugateMaximalCompactTestFunction Q n t c ω M := by
  have hq2 : (2 : ℝ) ≤ (Q.x.q : ℝ) := two_le_residueCard_splitPlace (Q := Q)
  set a₀ := ⌈rt t⌉₊
  have ha₀ : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h; linarith [one_le_diagonalRatio t]
  set δ : ℝ := (Q.x.q : ℝ) ^ (-(a₀ : ℤ))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    simp only [δ]; rw [_root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega))
  have hc : Continuous fun M' : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K => M⁻¹ * M' :=
    continuous_const.matrix_mul continuous_id
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hM)
  have hpre := hc.continuousAt.preimage_mem_nhds (x := M) (by rw [h1]; exact near_one_nhds hδ0)
  filter_upwards [hpre] with M' hM'
  have hX : IsPrincipalCongruent (M⁻¹ * M') a₀ := ⟨norm_entry_le_of_sub hδ1.le hM', det_near_one hδ0.le hδ1 hM', hM'⟩
  obtain ⟨κ, hκ, eκ⟩ := exists_mem_KO_val_eq_of_CongO_zero (cong_lvl ht a₀ (Or.inr le_rfl) _ hX)
  refine basicFunction_congr_integralGL hω (one_mem _) hκ ?_
  rw [eκ, Units.val_one, Matrix.one_mul]
  simp only [ConjugatedMatrix₃]
  have e : M' = M * (M⁻¹ * M') := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM),
    Matrix.one_mul]
  conv_lhs => rw [e]
  have e2 : t.val * (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc t.val, e2, Matrix.one_mul]

theorem unitriangular_inv_eq_adjugate (b : QL.Tri (2 * n + 1) → Q.x.K) : (Q.uT b)⁻¹ = (Q.uT b).adjugate := by
  rw [Matrix.inv_def, ArtinGaloisProofs.TwistedLocalTestFunctions.det_unitriangular_splitPlace Q b, Ring.inverse_one, one_smul]

theorem cont_M (g₁ g₂ : Q.x.G (2 * n + 1)) :
    Continuous fun b : QL.Tri (2 * n + 1) → Q.x.K => (g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val := by
  simp only [unitriangular_inv_eq_adjugate]
  exact (continuous_const.matrix_mul ((ArtinGaloisProofs.SplitOrbitalConvergence.continuous_unitriangular (Q := Q)).matrix_adjugate)).matrix_mul continuous_const

theorem cont_integrand (hω : IsUnramifiedLocalCharacter ω) (ht : t.val.IsDiag) (g₁ g₂ : Q.x.G (2 * n + 1)) :
    Continuous fun b : QL.Tri (2 * n + 1) → Q.x.K => conjugateMaximalCompactTestFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) := by
  rw [continuous_iff_continuousAt]
  intro b
  have hdet : ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, ArtinGaloisProofs.TwistedLocalTestFunctions.det_unitriangular_splitPlace Q b]
    simp only [Ring.inverse_one, mul_one]
    have h1 := (Matrix.isUnits_det_units g₁).ne_zero
    have h2 := (Matrix.isUnits_det_units g₂).ne_zero
    simp [Ring.inverse_eq_inv', h1, h2]
  have hev := (cont_M g₁ g₂).continuousAt.eventually (basicFunction_eventually_const (c := c) hω ht _ hdet)
  exact (continuousAt_const (y := conjugateMaximalCompactTestFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val))).congr
    (hev.mono fun b' hb' => hb'.symm)
end integ
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
