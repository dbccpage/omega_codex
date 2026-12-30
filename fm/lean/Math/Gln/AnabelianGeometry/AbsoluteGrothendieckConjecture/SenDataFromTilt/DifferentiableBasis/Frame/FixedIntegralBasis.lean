import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GaloisDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.TwistedCocycle

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem nullColMatrix_norm_le_one_of_norm_sub_one_le {I : Type} [Nonempty I] {a : nullColMatrix ℂ_[p] I} (h : ‖a - 1‖ ≤ 1) :
    ‖a‖ ≤ 1 := by
  have e : a = (a - 1) + 1 := by abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by simp))

theorem nullColMatrix_norm_leftInv_le_one {I : Type} [Nonempty I] {a a' : nullColMatrix ℂ_[p] I} (h : ‖a - 1‖ < 1)
    (ha : a' * a = 1) : ‖a'‖ ≤ 1 := by
  have e : a' = 1 - a' * (a - 1) := by
    rw [mul_sub, ha, mul_one]; abel
  by_contra hlt
  push_neg at hlt
  have h1 : ‖a'‖ ≤ max 1 ‖a' * (a - 1)‖ := by
    calc ‖a'‖ = ‖1 - a' * (a - 1)‖ := by rw [← e]
      _ ≤ max ‖(1 : nullColMatrix ℂ_[p] I)‖ ‖a' * (a - 1)‖ := by
          have := IsUltrametricDist.norm_add_le_max (1 : nullColMatrix ℂ_[p] I) (-(a' * (a - 1)))
          rwa [← sub_eq_add_neg, norm_neg] at this
      _ = max 1 ‖a' * (a - 1)‖ := by rw [norm_one]
  have h2 : ‖a' * (a - 1)‖ < ‖a'‖ := by
    calc ‖a' * (a - 1)‖ ≤ ‖a'‖ * ‖a - 1‖ := norm_mul_le _ _
      _ < ‖a'‖ * 1 := mul_lt_mul_of_pos_left h (by linarith)
      _ = ‖a'‖ := mul_one _
  rcases le_max_iff.mp h1 with h3 | h3 <;> linarith

theorem exists_integral_fixed_basis : existsIntegralFixedBasis p := by
  intro hT1C I _ H H' V g0 Bt Bt'' d Q b ep _hH hV _hH' hH'H hg0 hTr
  obtain ⟨hBt, hBt'', hBB, hB''B, hBt1, hBt''1, h7, h8, -⟩ := hTr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set bt : nullColMatrix ℂ_[p] I := ⟨Bt, hBt⟩ with hbt
  set bpp : nullColMatrix ℂ_[p] I := ⟨Bt'', hBt''⟩ with hbpp
  have hbb : bt * bpp = 1 := Subtype.ext hBB
  have hbb' : bpp * bt = 1 := Subtype.ext hB''B
  set W := twistedCocycleElem H V hV bt bpp with hW
  set M := H' ⊓ cyclotomicCharKer p with hM
  have hMH : ∀ σ ∈ M, σ ∈ H := fun σ hσ => hH'H (Subgroup.mem_inf.mp hσ).1
  have hWhittaker_value_on_shell : ∀ σ ∈ H, (W σ).1 = tsumMatrixMul Bt'' (tsumMatrixMul (V σ) (fun i j => σ • Bt i j)) := by
    intro σ hσ
    show (bpp * (cocycleRingElem H V hV σ * entrywiseGaloisRingHom σ bt)).1 = _
    rw [nullColMatrix_val_mul, nullColMatrix_val_mul, cocycleRingElem_val hV hσ, entrywiseGaloisRingHom_val]
  have hWle : ∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ ‖cyclotomicCharValue p g0 - 1‖ → ‖W σ - 1‖ ≤ (p : ℝ)⁻¹ := by
    intro σ hσ hle
    rw [nullColMatrix_norm_eq, nullColMatrix_val_sub, hWhittaker_value_on_shell σ (hH'H hσ), nullColMatrix_val_one]
    exact h7 σ hσ hle
  have hWM : ∀ σ ∈ M, ‖W σ - 1‖ ≤ (p : ℝ)⁻¹ := by
    intro σ hσ
    refine hWle σ (Subgroup.mem_inf.mp hσ).1 ?_
    have h1 : inertiaCyclotomicChar p σ = 1 := (Subgroup.mem_inf.mp hσ).2
    have : cyclotomicCharValue p σ = 1 := by simp [cyclotomicCharValue, h1]
    rw [this, sub_self, norm_zero]; exact norm_nonneg _
  have hε : (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ)⁻¹ = (p : ℝ) ^ ((1 / 16 : ℝ) - 1) := by
    rw [Real.rpow_sub hp0, Real.rpow_one]; ring
  have hεlt : (p : ℝ) ^ (1 / 16 : ℝ) * (p : ℝ)⁻¹ < 1 := by
    rw [hε]; exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  obtain ⟨B1, B1', hB1, hB1', h11, h11', hB1n, hWB⟩ := almostEtaleDescentCp_holds hT1C I H'
    (fun σ => (W σ).1) (p : ℝ)⁻¹ (1 / 16) _hH'
    (fun σ _ => (W σ).2)
    (fun σ hσ τ hτ => by
      have e := twistedCocycleElem_mul hV hbb (hMH σ hσ) (hMH τ hτ)
      have := congrArg Subtype.val e
      rw [nullColMatrix_val_mul, entrywiseGaloisRingHom_val] at this
      exact this)
    (by
      refine (h8.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [hWhittaker_value_on_shell τ (hMH τ hτ)])
    (fun σ hσ => by
      have := hWM σ hσ
      rwa [nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one] at this)
    (by positivity) (by norm_num) hεlt
  set b1 : nullColMatrix ℂ_[p] I := ⟨B1, hB1⟩ with hb1
  set b1' : nullColMatrix ℂ_[p] I := ⟨B1', hB1'⟩ with hb1'
  have h1b : b1 * b1' = 1 := Subtype.ext h11
  have h1b' : b1' * b1 = 1 := Subtype.ext h11'
  have hb1n : ‖b1 - 1‖ ≤ (p : ℝ) ^ ((1 / 16 : ℝ) - 1) := by
    rw [← hε, nullColMatrix_norm_eq, nullColMatrix_val_sub, nullColMatrix_val_one]; exact hB1n
  have hb1lt : ‖b1 - 1‖ < 1 :=
    lt_of_le_of_lt hb1n (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num))
  have hWb : ∀ σ ∈ M, W σ = b1 * entrywiseGaloisRingHom σ b1' := by
    intro σ hσ
    apply Subtype.ext
    rw [nullColMatrix_val_mul, entrywiseGaloisRingHom_val]
    exact hWB σ hσ
  have hbtn : ‖bt‖ ≤ 1 := nullColMatrix_norm_le_one_of_norm_sub_one_le (by rw [nullColMatrix_norm_eq]; exact hBt1.le)
  have hbppn : ‖bpp‖ ≤ 1 := nullColMatrix_norm_le_one_of_norm_sub_one_le (by rw [nullColMatrix_norm_eq]; exact hBt''1.le)
  have hb1n1 : ‖b1‖ ≤ 1 := nullColMatrix_norm_le_one_of_norm_sub_one_le hb1lt.le
  have hb1'n : ‖b1'‖ ≤ 1 := nullColMatrix_norm_leftInv_le_one hb1lt h1b'
  set f0 : nullColMatrix ℂ_[p] I := bt * b1 with hf0
  set f0' : nullColMatrix ℂ_[p] I := b1' * bpp with hf0'
  have hf0f0' : f0 * f0' = 1 := by
    rw [hf0, hf0', mul_assoc, ← mul_assoc b1, h1b, one_mul, hbb]
  have hf0'f0 : f0' * f0 = 1 := by
    rw [hf0, hf0', mul_assoc, ← mul_assoc bpp, hbb', one_mul, h1b']
  have hf0n : ‖f0‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg bt, norm_nonneg b1])
  have hf0'n : ‖f0'‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg b1', norm_nonneg bpp])
  refine ⟨f0.1, f0'.1, f0.2, f0'.2, congrArg Subtype.val hf0f0', congrArg Subtype.val hf0'f0,
    fun i k => (nullColMatrix_norm_entry_le f0 i k).trans hf0n, fun i k => (nullColMatrix_norm_entry_le f0' i k).trans hf0'n,
    ?_, ?_⟩
  · intro τ hτ
    have hτH := hMH τ hτ
    have key : cocycleRingElem H V hV τ * entrywiseGaloisRingHom τ f0 = f0 := by
      have e1 : bpp * (cocycleRingElem H V hV τ * entrywiseGaloisRingHom τ bt) = b1 * entrywiseGaloisRingHom τ b1' := hWb τ hτ
      have e2 : cocycleRingElem H V hV τ * entrywiseGaloisRingHom τ bt = bt * (b1 * entrywiseGaloisRingHom τ b1') := by
        rw [← e1, ← mul_assoc, hbb, one_mul]
      rw [hf0, map_mul, ← mul_assoc, e2, mul_assoc, mul_assoc, ← map_mul, h1b', map_one,
        mul_one]
    have := congrArg Subtype.val key
    rw [nullColMatrix_val_mul, cocycleRingElem_val hV hτH, entrywiseGaloisRingHom_val] at this
    exact this
  · have hg0H := hH'H hg0
    have hWg0 : ‖W g0 - 1‖ ≤ (p : ℝ)⁻¹ := hWle g0 hg0 le_rfl
    set f := entrywiseGaloisRingHom (I := I) g0 with hfdef
    have e : f0' * (cocycleRingElem H V hV g0 * f f0) - 1 =
        b1' * (W g0 - 1) * f b1 + b1' * (f (b1 - 1) - (b1 - 1)) := by
      rw [hW]
      unfold twistedCocycleElem
      rw [hf0, hf0', map_mul, map_sub, map_one]
      rw [show b1' * (bpp * (cocycleRingElem H V hV g0 * f bt) - 1) * f b1 +
          b1' * (f b1 - 1 - (b1 - 1)) =
          b1' * bpp * (cocycleRingElem H V hV g0 * f bt) * f b1 - b1' * b1 by noncomm_ring]
      rw [h1b']
      noncomm_ring
    have hU : cocycleRingElem H V hV g0 = ⟨V g0, (hV.1 g0 hg0H).1⟩ :=
      Subtype.ext (cocycleRingElem_val hV hg0H)
    have hval : matrixSupNorm (tsumMatrixMul f0'.1 (tsumMatrixMul (V g0) (fun i k => g0 • f0.1 i k)) - infiniteIdentityMatrix) =
        ‖f0' * (cocycleRingElem H V hV g0 * f f0) - 1‖ := by
      rw [hU]; rfl
    rw [hval, e]
    have hpe : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ ((1 / 16 : ℝ) - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖b1' * (W g0 - 1) * f b1‖ ≤ ‖b1'‖ * ‖W g0 - 1‖ * ‖f b1‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * (p : ℝ)⁻¹ * 1 := by
            rw [hfdef, entrywiseGaloisRingHom_norm]
            gcongr
        _ ≤ _ := by rw [one_mul, mul_one]; exact hpe
    · calc ‖b1' * (f (b1 - 1) - (b1 - 1))‖ ≤ ‖b1'‖ * ‖f (b1 - 1) - (b1 - 1)‖ := norm_mul_le _ _
        _ ≤ 1 * ‖b1 - 1‖ := by
            refine mul_le_mul hb1'n ?_ (norm_nonneg _) zero_le_one
            have := IsUltrametricDist.norm_add_le_max (f (b1 - 1)) (-(b1 - 1))
            rw [← sub_eq_add_neg, norm_neg, hfdef, entrywiseGaloisRingHom_norm] at this
            exact this.trans (max_le le_rfl le_rfl)
        _ ≤ _ := by rw [one_mul]; exact hb1n

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
