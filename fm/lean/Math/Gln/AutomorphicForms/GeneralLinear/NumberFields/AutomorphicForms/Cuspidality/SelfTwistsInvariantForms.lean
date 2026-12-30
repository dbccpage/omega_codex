import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.HodgeStar
open Matrix Finset
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower)
open Equiv (Perm)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
namespace SelfTwistInvariantForms
open Ten Automorphic
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {χ : Γ → ℂ}
theorem unit (h : IsChar 1 χ) (g) : χ g * star (χ g) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', h.norm_eq]; simp
theorem exists_twist (ρ : Param Γ n) (h : IsChar 1 χ) : ∃ σ : Param Γ n, ∀ g, (σ g).val = χ g • (ρ g).val := by
  have mem : ∀ g, χ g • (ρ g).val ∈ unitaryGroup (Fin n) ℂ := fun g => by
    rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, unit h, (ρ g).2.2, one_smul]
  refine ⟨⟨⟨⟨fun g => ⟨_, mem g⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, (h.continuous.smul (continuous_subtype_val.comp ρ.continuous)).subtype_mk _⟩, fun _ => rfl⟩
  · simp [h.map_one]
  · simp [h.map_mul, smul_smul, mul_comm]
theorem exists_bar (ρ : Param Γ n) : ∃ σ : Param Γ n, ∀ g, (σ g).val = (ρ g).valᴴᵀ := by
  have mem : ∀ g, (ρ g).valᴴᵀ ∈ unitaryGroup (Fin n) ℂ := fun g => by
    rw [mem_unitaryGroup_iff, show star (ρ g).valᴴᵀ = (ρ g).valᵀ by ext; simp, ← transpose_mul, show (ρ g).val * (ρ g).valᴴ = 1 from (ρ g).2.2, transpose_one]
  refine ⟨⟨⟨⟨fun g => ⟨_, mem g⟩, Subtype.ext ?_⟩, fun a b => Subtype.ext ?_⟩, (continuous_subtype_val.comp ρ.continuous).matrix_conjTranspose.matrix_transpose.subtype_mk _⟩, fun _ => rfl⟩
  · simp
  · simp
theorem iso (c : St_char) {ρ σ : Param Γ n} (i : Irred (trc ρ)) (h : trc σ = trc ρ) : ∃ U : UnitaryMatrixGroup₂ n, ∀ g, (ρ g).val * U.val = U.val * (σ g).val := by
  obtain ⟨U, hU⟩ := (((c Γ).schur n ρ).2 (((c Γ).schur n ρ).1.1 i)).iso (σ := σ) (congrFun h)
  exact ⟨U⁻¹, fun g => congrArg Subtype.val (by rw [hU]; group : ρ g * U⁻¹ = U⁻¹ * σ g)⟩
theorem twist (c : St_char) (t : St_tensor) {ρ : Param Γ n} (hn : 0 < n) (i : Irred (trc ρ)) (h : Twists (trc ρ)) (b) (hb : b = false → 4 ≤ n) : ¬ Irred (pw b 2 ρ) := fun j => by
  obtain ⟨ξ, x1, x2, x3⟩ := h
  obtain ⟨σ, s⟩ := exists_twist ρ x1
  obtain ⟨U, hU⟩ := iso c i (σ := σ) (funext fun g => by rw [← x3, trc, s, trace_smul, smul_eq_mul, mul_comm]; rfl)
  simp only [s, mul_smul_comm] at hU
  have u1 : U.valᴴ * U.val = 1 := U.2.1
  have u2 : U.val * U.valᴴ = 1 := U.2.2
  have hU' : ∀ g, U.valᴴ * (ρ g).val = ξ g • ((ρ g).val * U.valᴴ) := fun g => by
    have := congrArg (fun X => U.valᴴ * X * U.valᴴ) (hU g)
    simpa only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, u1, one_mul, mul_assoc _ U.val U.valᴴ, u2, mul_one] using this
  obtain ⟨a, ha⟩ := ((t.2 Γ n ρ hn b 2).2.1 j).2 (kron ![U.val, U.valᴴ]) fun g => by
    rw [Commute, SemiconjBy, tensorPower_eq_kronecker, ← map_mul, ← map_mul]
    ext x y
    simp only [kron_apply, Fin.prod_univ_two, Pi.mul_apply, cons_val_zero, cons_val_one, hU, hU', Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨z, hz⟩ := scalar_of_two hn hb U ha
  refine x2 (funext fun g => ?_)
  have e := hU g
  rw [show U.val * (ρ g).val = (ρ g * U).val by simp [hz]] at e
  have := congrArg (fun X => (X * star (ρ g * U).val) ⟨0, hn⟩ ⟨0, hn⟩) e
  simp only [smul_mul_assoc, ← Submonoid.coe_mul, (ρ g * U).2.2] at this
  simpa using this.symm
theorem orth (c : St_char) (t : St_tensor) {ρ : Param Γ n} (hn : 3 ≤ n) (i : Irred (trc ρ)) (h : Pairs ρ χ) (j : Irred (pw false 2 ρ)) :
    ∃ (σ : Param Γ n) (V : UnitaryMatrixGroup₂ n), (∀ g, σ g = V⁻¹ * ρ g * V) ∧ Orth σ χ := by
  obtain ⟨τ, s'⟩ := exists_bar ρ
  obtain ⟨σ, s⟩ := exists_twist τ h.1
  obtain ⟨q, hq⟩ := iso c i (σ := σ) (funext fun g => by rw [← h.2, trc, s, s', trace_smul, trace_transpose, trace_conjTranspose, smul_eq_mul, mul_comm]; rfl)
  have r : ∀ g, (ρ g).val * (ρ g).valᴴ = 1 := fun g => (ρ g).2.2
  have r' : ∀ g, (ρ g).valᴴ * (ρ g).val = 1 := fun g => (ρ g).2.1
  have e : ∀ g, (ρ g).val * q.val * (ρ g).valᵀ = χ g • q.val := fun g => by
    rw [hq, s, s', mul_smul_comm, smul_mul_assoc, mul_assoc, ← transpose_mul, r, transpose_one, mul_one]
  have e' : ∀ g, tensorPower 2 (ρ g).val * vec (q.val - q.valᵀ) = χ g • vec (q.val - q.valᵀ) := fun g => by
    have := congrArg transpose (e g)
    rw [transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc, transpose_smul] at this
    rw [tensorPower_two_mul_vec, mul_sub, sub_mul, e, this, ← smul_sub]; rfl
  have p := proj_vec (M := q.val - q.valᵀ) (by simp)
  have p' := congrArg conjTranspose p
  rw [conjTranspose_mul, proj_conjTranspose] at p'
  obtain ⟨a, ha⟩ := ((t.2 Γ n ρ (by omega) false 2).2.1 j).2 (vec (q.val - q.valᵀ) * (vec (q.val - q.valᵀ))ᴴ) fun g => by
    have := congrArg (fun X => χ g • (Xᴴ * tensorPower 2 (ρ g).val : Matrix _ _ ℂ)) (e' g)
    simp only [conjTranspose_mul, conjTranspose_smul, conjTranspose_tensorPower, Matrix.mul_assoc, ← map_mul, r', map_one, Matrix.mul_one, Matrix.smul_mul, smul_smul, unit h.1, one_smul] at this
    rw [Commute, SemiconjBy, ← Matrix.mul_assoc (tensorPower 2 _), e', Matrix.mul_assoc, ← this, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, p'] at ha
  obtain ⟨R, hR⟩ := takagi q (sub_eq_zero.1 (vec_zero hn ha)).symm
  have u : R.valᴴ * R.val = 1 := R.2.1
  refine ⟨⟨⟨⟨fun g => R⁻¹ * ρ g * R, by simp⟩, fun a b => by simp [mul_assoc]⟩, (continuous_const.mul ρ.continuous).mul continuous_const⟩, R, fun _ => rfl, fun g => ?_⟩
  show R.valᴴ * (ρ g).val * R.val * (R.valᴴ * (ρ g).val * R.val)ᵀ = _
  calc _ = R.valᴴ * ((ρ g).val * (R.val * R.valᵀ) * (ρ g).valᵀ) * R.valᴴᵀ := by simp only [transpose_mul, mul_assoc]
    _ = _ := by rw [hR, e, ← hR, mul_smul_comm, smul_mul_assoc, ← mul_assoc, u, one_mul, ← transpose_mul, u, transpose_one]
theorem smul_tensorPower_mul_hodge {k : ℕ} {U : UnitaryMatrixGroup₂ (k + k)} {z : ℂ} (h : U.val * U.valᵀ = z • 1) : z ^ k • (tensorPower k U.val * hodge k) = U.val.det • (hodge k * tensorPower k U.val) := by
  have u : U.valᴴ * U.val = 1 := U.2.1
  have : U.valᵀ * U.val = z • 1 := by
    simpa only [← mul_assoc, u, one_mul, mul_smul_comm, smul_mul_assoc, mul_one] using congrArg (fun X => U.valᴴ * X * U.val) h
  rw [← smul_mul_assoc U.val.det, ← tensorPower_mul_hodge_mul_transpose, tensorPower_transpose, mul_assoc, ← map_mul, this, tensorPower_smul₂, map_one, mul_smul_comm, mul_one]
end SelfTwistInvariantForms
open Ten SelfTwistInvariantForms

theorem s_form (c : St_char) (t : St_tensor) : St_form := by
  refine ⟨fun k => ⟨proj_hodge, tensorPower_mul_hodge_mul_transpose⟩, fun Γ _ _ n ρ hn i => ⟨fun h => ⟨twist c t hn i h true (by simp), fun h4 => twist c t hn i h false fun _ => h4⟩, fun χ h h3 j => ?_⟩⟩
  obtain ⟨σ, V, e, o⟩ := orth c t h3 i h j
  refine ⟨⟨σ, V, e, o⟩, fun k hk d r => ?_⟩
  obtain rfl : k + k = n := by omega
  have cp : ∀ g, (σ g).val.charpoly = (ρ g).val.charpoly := fun g => by simpa only [inv_inv, e] using Link.ST.roots_conj' (ρ g) V⁻¹
  have pe : pw false k ρ = pw false k σ := funext fun g => by simp only [pw, via, cp]
  obtain ⟨a, ha⟩ := ((t.2 Γ _ σ hn false k).2.1 (pe ▸ r)).2 (hodge k) fun g => by
    have := smul_tensorPower_mul_hodge (o g)
    rw [det_eq_sign_charpoly_coeff, cp, ← det_eq_sign_charpoly_coeff, d] at this
    exact (smul_right_injective _ (pow_ne_zero k (left_ne_zero_of_mul_eq_one (unit h.1 g))) this).symm
  exact hodge_ne (by omega) a (proj_hodge.symm.trans ha)
end GeneralLinearForms.Cuspidal
