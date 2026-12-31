import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeilRepresentation.FourierSchwartzBruhat
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.MeasurableParameterFamily
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k}

theorem dgl_val_eq_diagonal_uniformizer_zpow {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {N : ℕ} (μ : Fin N → ℤ) :
    (cocharacterDiagonal D μ).val = Matrix.diagonal (fun i => ((D.ϖ ^ μ i : x.Kˣ) : x.K)) := rfl

theorem psi_small (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) : ∃ m : ℤ, ∀ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 →
    D.ψ (((D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) = 1 := by
  let φ : AddChar (LocalCorrespondence.lf w).K ℂ := Circle.coeHom.compAddChar D.ψ
  have hφ : Continuous φ := continuous_subtype_val.comp D.cont
  obtain ⟨r, hr, hker⟩ := ArtinGaloisProofs.FourierSchwartzBruhat.ker_ball φ hφ
  have hq : 1 < ((LocalCorrespondence.lf w).q : ℝ) := ArtinGaloisProofs.SplitUnramifiedVector.q1 _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((LocalCorrespondence.lf w).q : ℝ)⁻¹ ^ m < r :=
    exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hq)
  refine ⟨m, fun y hy => ?_⟩
  have h1 : ‖((D.ϖ ^ (m : ℤ) : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y‖ < r := by
    rw [norm_mul, ArtinGaloisProofs.SplitUnramifiedVector.nzp]
    have hp : (0 : ℝ) ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(m : ℤ)) := by positivity
    calc ((LocalCorrespondence.lf w).q : ℝ) ^ (-(m : ℤ)) * ‖y‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (-(m : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hy hp
      _ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹ ^ m := by rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
      _ < r := hm
  have h2 := hker _ h1
  have h3 : ((D.ψ (((D.ϖ ^ (m : ℤ) : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) : Circle) : ℂ) = 1 := h2
  exact Circle.coe_eq_one.mp h3

theorem psi_big (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) : ∃ m : ℤ, ∃ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 ∧
    D.ψ (((D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) ≠ 1 := by
  obtain ⟨a, ha⟩ : ∃ a, D.ψ a ≠ 1 := by
    by_contra h
    push_neg at h
    exact D.ne (DFunLike.ext _ _ fun a => by rw [h a, AddChar.one_apply])
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha (AddChar.map_zero_eq_one _)
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.SplitUnramifiedVector.exists_norm_eq_zpow₂ ha0
  have hq0 : ((LocalCorrespondence.lf w).q : ℝ) ≠ 0 := by have := ArtinGaloisProofs.SplitUnramifiedVector.q1 (LocalCorrespondence.lf w); positivity
  refine ⟨-j, ((D.ϖ ^ j : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * a, ?_, ?_⟩
  · rw [norm_mul, ArtinGaloisProofs.SplitUnramifiedVector.nzp, hj, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  · rwa [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]

theorem cond (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) : ∃ c : ℤ,
    (∀ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 → D.ψ (((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) = 1) ∧
    ∃ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ (LocalCorrespondence.lf w).q ∧ D.ψ (((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) ≠ 1 := by
  classical
  let P : ℤ → Prop := fun m => ∀ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 →
    D.ψ (((D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) = 1
  have hq : 1 < ((LocalCorrespondence.lf w).q : ℝ) := ArtinGaloisProofs.SplitUnramifiedVector.q1 _
  have mono : ∀ m, P m → P (m + 1) := by
    intro m hm y hy
    have e : ((D.ϖ ^ (m + 1) : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y =
        ((D.ϖ ^ m : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * ((D.ϖ : (LocalCorrespondence.lf w).K) * y) := by
      rw [zpow_add_one, Units.val_mul, mul_assoc]
    rw [e]
    apply hm
    rw [norm_mul, ArtinGaloisProofs.SplitUnramifiedVector.npi]
    have : ((LocalCorrespondence.lf w).q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
    calc ((LocalCorrespondence.lf w).q : ℝ)⁻¹ * ‖y‖ ≤ 1 * 1 := mul_le_mul this hy (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have up : ∀ m (d : ℕ), P m → P (m + d) := by
    intro m d hm
    induction d with
    | zero => simpa using hm
    | succ d ih =>
      have := mono _ ih
      rwa [show m + ((d + 1 : ℕ) : ℤ) = m + d + 1 by push_cast; ring]
  obtain ⟨m₁, h₁⟩ := psi_small D
  obtain ⟨m₀, y₀, hy₀, h₀⟩ := psi_big D
  have hlow : ∀ m, P m → m₀ < m := by
    intro m hm
    by_contra hle
    push_neg at hle
    have := up m (m₀ - m).toNat hm
    rw [show m + ((m₀ - m).toNat : ℤ) = m₀ by omega] at this
    exact h₀ (this y₀ hy₀)
  obtain ⟨c, hc, hmin⟩ := Int.exists_least_of_bdd ⟨m₀ + 1, fun m hm => by have := hlow m hm; omega⟩ ⟨m₁, h₁⟩
  refine ⟨c, hc, ?_⟩
  have hn : ¬ P (c - 1) := fun h => by have := hmin _ h; omega
  simp only [P, not_forall] at hn
  obtain ⟨y, hy, hne⟩ := hn
  refine ⟨(D.ϖ : (LocalCorrespondence.lf w).K)⁻¹ * y, ?_, ?_⟩
  · rw [norm_mul, norm_inv, ArtinGaloisProofs.SplitUnramifiedVector.npi, inv_inv]
    calc ((LocalCorrespondence.lf w).q : ℝ) * ‖y‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = ((LocalCorrespondence.lf w).q : ℝ) := mul_one _
  · have e : ((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * ((D.ϖ : (LocalCorrespondence.lf w).K)⁻¹ * y) =
        ((D.ϖ ^ (c - 1) : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y := by
      rw [← mul_assoc, ← Units.val_inv_eq_inv_val, ← Units.val_mul, zpow_sub_one]
    rw [e]
    exact hne

theorem normT_one_of_unramified {N : ℕ} (ψ : AddChar (LocalCorrespondence.lf w).K Circle)
    (h : (∀ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ 1 → ψ a = 1) ∧ ∃ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ (LocalCorrespondence.lf w).q ∧ ψ a ≠ 1) :
    IsDiagonalNormalizingAddChar w ψ (1 : GL (Fin N) (LocalCorrespondence.lf w).K) := by
  refine ⟨by simpa using Matrix.isDiag_one, fun a b _ => ?_⟩
  simpa using h

theorem normT_dgl_neg_mul (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {N : ℕ} (c : ℤ)
    (h1 : ∀ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 → D.ψ (((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) = 1)
    (h2 : ∃ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ (LocalCorrespondence.lf w).q ∧ D.ψ (((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) * y) ≠ 1) :
    IsDiagonalNormalizingAddChar w D.ψ (cocharacterDiagonal D (fun i : Fin N => -((i : ℤ) * c))) := by
  have key : ∀ a b : Fin N, b.val = a.val + 1 →
      (cocharacterDiagonal D (fun i : Fin N => -((i : ℤ) * c))).val a a * ((cocharacterDiagonal D (fun i : Fin N => -((i : ℤ) * c))).val b b)⁻¹ =
        ((D.ϖ ^ c : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) := by
    intro a b hab
    rw [dgl_val_eq_diagonal_uniformizer_zpow, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg,
      ← zpow_add]
    congr 2
    have : ((b : ℕ) : ℤ) = (a : ℕ) + 1 := by exact_mod_cast hab
    rw [this]
    ring
  refine ⟨by rw [dgl_val_eq_diagonal_uniformizer_zpow]; exact Matrix.isDiag_diagonal _, fun a b hab => ?_⟩
  rw [key a b hab]
  exact ⟨h1, h2⟩

theorem exists_t (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ) : ∃ t : GL (Fin N) (LocalCorrespondence.lf w).K, IsDiagonalNormalizingAddChar w D.ψ t ∧
    (((∀ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ 1 → D.ψ a = 1) ∧ ∃ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ (LocalCorrespondence.lf w).q ∧ D.ψ a ≠ 1) → t = 1) := by
  by_cases hU : (∀ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ 1 → D.ψ a = 1) ∧ ∃ a : (LocalCorrespondence.lf w).K, ‖a‖ ≤ (LocalCorrespondence.lf w).q ∧ D.ψ a ≠ 1
  · exact ⟨1, normT_one_of_unramified D.ψ hU, fun _ => rfl⟩
  · obtain ⟨c, h1, h2⟩ := cond D
    exact ⟨_, normT_dgl_neg_mul D (N := N) c h1 h2, fun h => absurd h hU⟩

end ArtinGaloisProofs.MeasurableParameterFamily
