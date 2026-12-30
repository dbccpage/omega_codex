import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF nuH nuR)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
local notation "Γ" => SL (n + 1) K
namespace sl
def D (u : Kˣ) : 𝔾 := blockScalarDiagonal 1 u
theorem D_val (u : Kˣ) : (D u : 𝔾).val = diagonal (Fin.cons u.val 1) := by
  show diagonal _ = _
  congr 1; funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem D_comm (u v : Kˣ) : Commute (D u : 𝔾) (D v) := Units.ext (by
  simp only [Units.val_mul, D_val, diagonal_mul_diagonal, mul_comm])
theorem D_det (u : Kˣ) : GeneralLinearGroup.det (D u : 𝔾) = u := Units.ext (by
  simp [GeneralLinearGroup.val_det_apply, D_val, Fin.prod_univ_succ])
theorem D_one : (D 1 : 𝔾) = 1 := Units.ext (by
  show diagonal _ = _
  simp)
theorem D_cont : Continuous (D : Kˣ → 𝔾) := by
  refine Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (continuous_pi fun i => ?_), Continuous.matrix_diagonal (continuous_pi fun i => ?_)⟩
  · split_ifs
    exacts [Units.continuous_val, continuous_const]
  · split_ifs
    exacts [Units.continuous_coe_inv, continuous_const]
def p (g : 𝔾) : Γ := ⟨g * (D (GeneralLinearGroup.det g))⁻¹, by simp [MonoidHom.mem_ker, D_det]⟩
def p' (g : 𝔾) : Γ := ⟨(D (GeneralLinearGroup.det g))⁻¹ * g, by simp [MonoidHom.mem_ker, D_det]⟩
theorem p_cont : Continuous (p : 𝔾 → Γ) := (continuous_id.mul (D_cont.comp GeneralLinearForms.GodementJacquet.SpecialLinearClosed.det_cont).inv).subtype_mk _
theorem p'_cont : Continuous (p' : 𝔾 → Γ) := ((D_cont.comp GeneralLinearForms.GodementJacquet.SpecialLinearClosed.det_cont).inv.mul continuous_id).subtype_mk _
theorem det_s (s : Γ) : GeneralLinearGroup.det s.1 = 1 := s.2
theorem det_s' (s : Γ) : s.1.val.det = 1 := congrArg Units.val (det_s s)
theorem p_mul (s : Γ) (g : 𝔾) : p (s.1 * g) = s * p g := Subtype.ext (by simp [p, det_s, mul_assoc])
theorem p'_mul (s : Γ) (g : 𝔾) : p' (g * s.1) = p' g * s := Subtype.ext (by simp [p', det_s, mul_assoc])
theorem p_val (s : Γ) : p s.1 = s := Subtype.ext (by simp [p, det_s, D_one])
theorem p_D (s : Γ) (u : Kˣ) : p (s.1 * D u) = s := Subtype.ext (by simp [p, det_s, D_det])
theorem det_D (s : Γ) (u : Kˣ) : (s.1 * D u).val.det = u.val := by
  rw [← GeneralLinearGroup.val_det_apply, map_mul, det_s, D_det, one_mul]
theorem det_l (s : Γ) (g : 𝔾) : (s.1 * g).val.det = g.val.det := by rw [Units.val_mul, det_mul, det_s', one_mul]
theorem det_r (s : Γ) (g : 𝔾) : (g * s.1).val.det = g.val.det := by rw [Units.val_mul, det_mul, det_s', mul_one]
theorem p_conj (g : 𝔾) (u : Kˣ) : p' ((p g).1 * D u) = p ((D u)⁻¹ * g * D u) := Subtype.ext (by
  have : GeneralLinearGroup.det ((D u)⁻¹ * g * D u) = GeneralLinearGroup.det g := by simp
  simp only [p', map_mul, det_s, one_mul, D_det]
  simp only [p, this]
  simp only [mul_assoc, (D_comm _ u).inv_left.eq])
theorem ac (τ : Measure K) (d : ℕ) : τ ≪ dm τ d :=
  withDensity_absolutelyContinuous' measurable_modulus₂.inv.aemeasurable (.of_forall fun t => ENNReal.inv_ne_zero.2 (md_apply_ne_top t))
theorem beta (L : LF τ d Kp) : ∃ β : K → ℝ≥0∞, Measurable β ∧ ∫⁻ t, β t ∂dm τ d = 1 := by
  have := sigmaFinite_mulHaar L
  have := L.haar
  obtain ⟨g, g0, gm, g1⟩ := exists_pos_lintegral_lt_of_sigmaFinite (dm τ d) (ε := ∞) (by simp)
  have gm' : Measurable fun t => (g t : ℝ≥0∞) := gm.coe_nnreal_ennreal
  refine ⟨fun t => (∫⁻ t, g t ∂dm τ d)⁻¹ * g t, gm'.const_mul _, ?_⟩
  rw [lintegral_const_mul _ gm']
  refine ENNReal.inv_mul_cancel (fun h => ?_) g1.ne
  obtain ⟨t, ht⟩ := Filter.Eventually.exists ((ac τ d).ae_le ((lintegral_eq_zero_iff gm').1 h))
  exact (g0 t).ne' (by simpa using ht)
end sl
end GeneralLinearForms.KunzeStein
