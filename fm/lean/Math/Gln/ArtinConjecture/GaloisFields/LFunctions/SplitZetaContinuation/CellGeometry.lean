import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.IntegrandSupport
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DeterminantOnCells
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Level
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.EntryBoundsBallVolumes
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.GaugeRightTranslation

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
variable {n r : ℕ}

def S {r : ℕ} (μ : Fin r → ℤ) : ℕ := ∑ i, (μ i).natAbs

def uU (b : QL.Tri r → Q.x.K) : Q.x.G r :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Q.uT b) (by rw [unitriangular_det_eq_one]; exact one_ne_zero)

theorem val_eq_unitriangular (b : QL.Tri r → Q.x.K) : (uU Q b).val = Q.uT b := rfl

theorem uU_blockTriangular_and_diag_eq_one (b : QL.Tri r → Q.x.K) : (uU Q b).val.BlockTriangular id ∧ ∀ i, (uU Q b).val i i = 1 :=
  ⟨unitriangular_blockTriangular₂ Q b, fun i => by simp [val_eq_unitriangular, QS.uT]⟩

def eL (r : ℕ) : Fin r → Q.y.K := fun i => if i.val + 1 = r then 1 else 0

def XX (n r : ℕ) (p : Fin (n - r - 1) × Fin r → Q.y.K) : Fin (n - r) → Fin r → Q.y.K :=
  fun i => if h : i.val < n - r - 1 then (fun c => p (⟨i.val, h⟩, c)) else eL Q r

def MM (n r : ℕ) (a₁ a₂ : Q.x.G r) (p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K)) :
    Matrix (Fin n) (Fin n) Q.x.K :=
  (Q.lrU n r p.2 * upperLeftBlockEmbed n a₁.val)⁻¹ * Q.sX n r (XX Q n r p.1) * upperLeftBlockEmbed n a₂.val

theorem partialOrbital_eq_integral_prod (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Q.x.G r) :
    Q.SplitPartialOrbitalIntegral n r Φ a₁.val a₂.val (eL Q r) = ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
      ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K), Φ (MM Q n r a₁ a₂ p) *
        conj ((Q.D.ψ (∑ q : QL.Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
        ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) := rfl

theorem norm_det_cell (b : QL.Tri r → Q.x.K) (μ : Fin r → ℤ) {g : Q.x.G r} (hg : g ∈ RamanujanSelberg.KO Q.x.v r) :
    ‖(uU Q b * (DiagonalUniformiserPower Q.D μ * g)).val.det‖ = (Q.x.q : ℝ) ^ (-(∑ i, μ i)) := by
  rw [Units.val_mul, val_eq_unitriangular, det_mul, unitriangular_det_eq_one, one_mul]
  have e : DiagonalUniformiserPower Q.D μ = ArtinGaloisProofs.IntegralExchange.tD Q.D μ := Units.ext rfl
  rw [e]
  exact ArtinGaloisProofs.IntegralExchange.norm_det_torus_mul_compact Q.D μ hg

theorem EB_Dg_and_EB_Dg_inv {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (μ : Fin r → ℤ) :
    EB (DiagonalUniformiserPower D μ).val ((x.q : ℝ) ^ S μ) ∧ EB ((DiagonalUniformiserPower D μ)⁻¹).val ((x.q : ℝ) ^ S μ) := by
  have hq := one_lt_q x
  have key : ∀ ν : Fin r → ℤ, EB (DiagonalUniformiserPower D ν).val ((x.q : ℝ) ^ S ν) := fun ν i j => by
    rw [diagonalUniformiserPower_val, diagonal_apply]
    split_ifs with h
    · rw [norm_uniformizer_zpow₃, ← zpow_natCast]
      refine zpow_le_zpow_right₀ hq.le ?_
      have := Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [S]
      omega
    · rw [norm_zero]; positivity
  refine ⟨key μ, ?_⟩
  have hinv : (DiagonalUniformiserPower D μ)⁻¹ = DiagonalUniformiserPower D (-μ) := inv_eq_of_mul_eq_one_right (by
    rw [← diagonalUniformiserPower_add, add_neg_cancel]
    exact Units.ext (by simp [diagonalUniformiserPower_val]))
  rw [hinv]
  have := key (-μ)
  simpa [S] using this

theorem exists_pow (x : LocalCorrespondence.LF) (R : ℝ) : ∃ L : ℕ, R ≤ (x.q : ℝ) ^ L :=
  let ⟨L, h⟩ := pow_unbounded_of_one_lt R (one_lt_q x)
  ⟨L, h.le⟩

theorem geom {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hrn : r < n) (l : Fin r)
    (hl : l.val + 1 = r) :
    ∃ (N : ℕ) (R : ℝ), 0 ≤ R ∧ ∀ (μ₁ μ₂ : Fin r → ℤ) (k₁ k₂ : RamanujanSelberg.KO Q.x.v r) (b : QL.Tri r → Q.x.K)
      (p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K)),
      Φ (MM Q n r (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)) (DiagonalUniformiserPower Q.D μ₂ * k₂.1) p) ≠ 0 →
      (∀ i, (μ₂ i - μ₁ i).natAbs ≤ N) ∧ -(N : ℤ) ≤ μ₁ l ∧
      b ∈ Metric.closedBall 0 ((Q.x.q : ℝ) ^ (N + 4 * (S μ₁ + S μ₂))) ∧
      p.1 ∈ Metric.closedBall 0 ((Q.y.q : ℝ) ^ (N + 4 * (S μ₁ + S μ₂))) ∧
      p.2 ∈ Metric.closedBall 0 ((Q.x.q : ℝ) ^ (N + 4 * (S μ₁ + S μ₂))) ∧
      ‖Φ (MM Q n r (uU Q b * (DiagonalUniformiserPower Q.D μ₁ * k₁.1)) (DiagonalUniformiserPower Q.D μ₂ * k₂.1) p)‖ ≤ R := by
  obtain ⟨R, hR, hs⟩ := supp Q hΦ hrn
  set δ : ℝ := ‖(2 : Q.x.K) * Q.dv‖ with hδ'
  have hδ : 0 < δ := norm_pos_iff.2 (two_mul_splitDelta_ne_zero Q)
  obtain ⟨N, hN⟩ := exists_pow Q.x (max (R * R) (max (R * R / δ) (R / δ)))
  have hqy : Q.y.q = Q.x.q := ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1
  refine ⟨N, R, zero_le_one.trans hR, fun μ₁ μ₂ k₁ k₂ b p hne => ?_⟩
  obtain ⟨hg, hg', hV, hL, hv⟩ := hs _ _ _ _ hne
  have hq := one_lt_q Q.x
  have hq0 : (0 : ℝ) < Q.x.q := zero_lt_one.trans hq
  set q : ℝ := (Q.x.q : ℝ)
  set D₁ := DiagonalUniformiserPower Q.D μ₁
  set D₂ := DiagonalUniformiserPower Q.D μ₂
  set U := uU Q b
  set a₁ := U * (D₁ * k₁.1)
  set a₂ := D₂ * k₂.1
  obtain ⟨c₁, c₁'⟩ := EB_one_and_EB_inv_one_of_mem_KO k₁.2
  obtain ⟨c₂, c₂'⟩ := EB_one_and_EB_inv_one_of_mem_KO k₂.2
  obtain ⟨t₁, t₁'⟩ := EB_Dg_and_EB_Dg_inv Q.D μ₁
  obtain ⟨t₂, t₂'⟩ := EB_Dg_and_EB_Dg_inv Q.D μ₂
  have R0 : 0 ≤ R := zero_le_one.trans hR
  have RR : R ≤ R * R := le_mul_of_one_le_right R0 hR
  have hRN : R ≤ q ^ N := RR.trans ((le_max_left _ _).trans hN)
  have M1 : EB (k₂.1 * (a₂⁻¹ * a₁) * k₁.1⁻¹).val R := by
    simpa using ((c₂.mul hg' zero_le_one R0).mul c₁' (by simpa using R0) zero_le_one)
  have M2 : EB (k₁.1 * (a₁⁻¹ * a₂) * k₂.1⁻¹).val R := by
    simpa using ((c₁.mul hg zero_le_one R0).mul c₂' (by simpa using R0) zero_le_one)
  have eU : U = D₂ * (k₂.1 * (a₂⁻¹ * a₁) * k₁.1⁻¹) * D₁⁻¹ := by simp only [a₁, a₂]; group
  have eU' : U⁻¹ = D₁ * (k₁.1 * (a₁⁻¹ * a₂) * k₂.1⁻¹) * D₂⁻¹ := by simp only [a₁, a₂]; group
  have bU : EB U.val (q ^ S μ₂ * R * q ^ S μ₁) := by
    rw [eU, Units.val_mul, Units.val_mul]
    exact (t₂.mul M1 (by positivity) R0).mul t₁' (by positivity) (by positivity)
  have bU' : EB (U⁻¹).val (q ^ S μ₁ * R * q ^ S μ₂) := by
    rw [eU', Units.val_mul, Units.val_mul]
    exact (t₁.mul M2 (by positivity) R0).mul t₂' (by positivity) (by positivity)
  have dentry : ∀ (V : Q.x.G r), V.val.BlockTriangular id → (∀ i, V.val i i = 1) → ∀ (μ ν : Fin r → ℤ) (M : Q.x.G r),
      EB M.val R → V = DiagonalUniformiserPower Q.D μ * M * (DiagonalUniformiserPower Q.D ν)⁻¹ → ∀ i, μ i - ν i ≤ N := by
    intro V _ hd μ ν M hM e i
    have e' : V * DiagonalUniformiserPower Q.D ν = DiagonalUniformiserPower Q.D μ * M := by rw [e, inv_mul_cancel_right]
    have := congrArg (fun g : Q.x.G r => g.val i i) e'
    simp only [Units.val_mul, diagonalUniformiserPower_val, Matrix.mul_diagonal, Matrix.diagonal_mul, hd i, one_mul] at this
    have h2 : q ^ (-ν i) ≤ q ^ (-μ i + N) := by
      rw [zpow_add₀ hq0.ne', zpow_natCast]
      calc q ^ (-ν i) = ‖(Q.D.ϖ ^ ν i).val‖ := (norm_uniformizer_zpow₃ Q.D _).symm
        _ = q ^ (-μ i) * ‖M.val i i‖ := by rw [this, norm_mul, norm_uniformizer_zpow₃]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hM i i).trans hRN) (by positivity)
    have := (zpow_le_zpow_iff_right₀ hq).1 h2
    omega
  have hUinv : (U⁻¹).val.BlockTriangular id ∧ ∀ i, (U⁻¹).val i i = 1 := by
    have hu : SymplecticTransfer.UniT U := fun i j hij => ?_
    exact ⟨fun i j hij => by simpa [Matrix.one_apply, (show j ≠ i from (hij : j < i).ne).symm] using hu.inv i j (le_of_lt hij),
      fun i => by simpa using hu.inv i i le_rfl⟩
    rcases hij.lt_or_eq with h | h
    · simpa [Matrix.one_apply, h.ne'] using (uU_blockTriangular_and_diag_eq_one Q b).1 h
    · subst h; simpa using (uU_blockTriangular_and_diag_eq_one Q b).2 j
  have h21 := dentry U (uU_blockTriangular_and_diag_eq_one Q b).1 (uU_blockTriangular_and_diag_eq_one Q b).2 μ₂ μ₁ _ M1 eU
  have h12 := dentry (U⁻¹) hUinv.1 hUinv.2 μ₁ μ₂ _ M2 eU'
  have hLrow : ∀ j, ‖a₁.val l j‖ ≤ R / δ := by
    intro j
    have := hL ⟨n - r - 1, by omega⟩ j
    rw [Matrix.mul_apply, Finset.sum_eq_single l] at this
    · rw [le_div_iff₀ hδ, mul_comm]
      simpa [OrbitPointLowerLeftBlock, XX, eL, hl, norm_mul, hδ'] using this
    · intro c _ hc
      have : c.val + 1 ≠ r := fun h => hc (Fin.ext (by omega))
      simp [OrbitPointLowerLeftBlock, XX, eL, this]
    · simp
  have hlast : -(N : ℤ) ≤ μ₁ l := by
    have e : (a₁ * k₁.1⁻¹) = U * D₁ := by simp only [a₁]; group
    have h1 : ‖(U * D₁).val l l‖ ≤ R / δ := by
      rw [← e, Units.val_mul, Matrix.mul_apply]
      refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by positivity) fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (hLrow j) (c₁' j l) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [Units.val_mul, diagonalUniformiserPower_val, Matrix.mul_diagonal, (uU_blockTriangular_and_diag_eq_one Q b).2 l, one_mul, norm_uniformizer_zpow₃] at h1
    have h2 : q ^ (-μ₁ l) ≤ q ^ (N : ℤ) := by
      rw [zpow_natCast]; exact h1.trans (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    have := (zpow_le_zpow_iff_right₀ hq).1 h2
    omega
  set E := S μ₁ + S μ₂ with hE
  have up : ∀ {c : ℝ} {j : ℕ}, c ≤ q ^ N → j ≤ 4 * E → c * q ^ j ≤ q ^ (N + 4 * E) := by
    intro c j hc hj
    rw [pow_add]
    exact mul_le_mul hc (pow_le_pow_right₀ hq.le hj) (by positivity) (by positivity)
  refine ⟨fun i => ?_, hlast, ?_, ?_, ?_, hv⟩
  · have := h21 i; have := h12 i; omega
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro t
    have := bU t.1.1 t.1.2
    rw [show U.val t.1.1 t.1.2 = b t by simp [U, val_eq_unitriangular, QS.uT, t.2.ne, t.2]] at this
    refine this.trans ?_
    rw [show q ^ S μ₂ * R * q ^ S μ₁ = R * q ^ E by rw [hE, pow_add]; ring]
    exact up hRN (by omega)
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity), hqy]
    intro t
    have e : OrbitPointLowerLeftBlock Q (XX Q n r p.1) = OrbitPointLowerLeftBlock Q (XX Q n r p.1) * a₁.val * (k₁.1⁻¹ * D₁⁻¹ * U⁻¹).val := by
      rw [Matrix.mul_assoc, ← Units.val_mul, show a₁ * (k₁.1⁻¹ * D₁⁻¹ * U⁻¹) = 1 by simp only [a₁]; group,
        Units.val_one, Matrix.mul_one]
    have bX : EB (OrbitPointLowerLeftBlock Q (XX Q n r p.1)) (R * (1 * q ^ S μ₁ * (q ^ S μ₁ * R * q ^ S μ₂))) := by
      rw [e, Units.val_mul, Units.val_mul]
      exact hL.mul ((c₁'.mul t₁' zero_le_one (by positivity)).mul bU' (by positivity) (by positivity)) R0 (by positivity)
    have := bX ⟨t.1.val, by omega⟩ t.2
    simp only [OrbitPointLowerLeftBlock, XX, Matrix.of_apply, t.1.isLt, ↓reduceDIte, norm_mul, ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1] at this
    rw [← norm_mul (2 : Q.x.K), ← hδ'] at this
    have h3 : ‖p.1 t‖ ≤ R * R / δ * q ^ (2 * S μ₁ + S μ₂) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm _ δ]
      exact this.trans (le_of_eq (by rw [pow_add, two_mul, pow_add]; ring))
    exact h3.trans (up (((le_max_left _ _).trans (le_max_right _ _)).trans hN) (by omega))
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro t
    have := hV t.1.1 t.1.2
    rw [show LowerRightUnitriangularBlock Q p.2 t.1.1 t.1.2 = p.2 t by simp [LowerRightUnitriangularBlock, QS.uT, t.2.ne, t.2]] at this
    exact this.trans (hRN.trans (pow_le_pow_right₀ hq.le (Nat.le_add_right _ _)))

end ArtinGaloisProofs.EntryBoundsBallVolumes
