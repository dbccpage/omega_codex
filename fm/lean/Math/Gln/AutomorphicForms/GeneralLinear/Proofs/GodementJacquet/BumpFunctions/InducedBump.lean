import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.SignCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.ClosedCells
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.SizeFunction

open Matrix Topology Complex Filter
open scoped Pointwise Classical

namespace GeneralLinearForms.GodementJacquet.BigCellBumpFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : GeneralLinearForms.ReductionTheory.St_mat → GeneralLinearForms.ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → GeneralLinearForms.ConverseTheoremPreliminaries.St_r1 → GeneralLinearForms.GodementJacquet.St_ext → GeneralLinearForms.GodementJacquet.BigCellOpenSmoothComponents → GeneralLinearForms.GodementJacquet.St_bump := by
  intro hM _ _ _ hlu n c
  obtain ⟨O, τ, ζ, hO, hτ, hζ, hdec, hchar⟩ := hlu n
  have hU := hM ℝ n
  have uni_mul : ∀ a b : GL (Fin n) ℝ, Uni a → Uni b → Uni (a * b) := fun a b ha hb =>
    ((hU.z0 (a * b)).2.1).mpr ((hU.zs 0).2.1 a b ((hU.z0 a).2.1.mp ha) ((hU.z0 b).2.1.mp hb))
  have uni_inv : ∀ a : GL (Fin n) ℝ, Uni a → Uni a⁻¹ := fun a ha =>
    ((hU.z0 a⁻¹).2.1).mpr ((hU.zs 0).2.2 a ((hU.z0 a).2.1.mp ha))
  have uni_one : Uni (1 : GL (Fin n) ℝ) := ((hU.z0 1).2.1).mpr (hU.zs 0).1
  set w : GL (Fin n) ℝ := wl n with hw
  set η : ℝ := 1 / (4 * (n : ℝ) ^ 2 + 4) with hη
  have hη0 : 0 < η := by positivity
  let chs : Fin n → ℝ → ℂ := fun i => ch (c i).1 ((c i).2 + (((n : ℝ) - 1) / 2 - i.val : ℝ))
  let F : Mx n ℝ → ℂ := fun x => if x ∈ O then (∏ i, chs i (τ x i)) * (bp η (ζ x) : ℂ) else 0
  have hF : ∀ y z t, Uni y → Uni z →
      F (y * dg t * w * z).val = (∏ i, chs i (t i).val) * (bp η z.val : ℂ) := by
    intro y z t hy hz
    have h := hchar y z t hy hz
    simp only [F]
    rw [if_pos (by exact h.1), h.2.1, h.2.2]
  have hF0 : ∀ x, x ∉ O → F x = 0 := fun x hx => by simp only [F]; rw [if_neg hx]
  have hdecG : ∀ g : GL (Fin n) ℝ, g.val ∈ O → ∃ y z t, Uni y ∧ Uni z ∧ g = y * dg t * w * z := by
    intro g hg
    obtain ⟨y, z, t, hy, hz, he⟩ := hdec g.val hg
    exact ⟨y, z, t, hy, hz, Units.ext he⟩
  have hτne : ∀ x ∈ O, ∀ i, τ x i ≠ 0 := by
    intro x hx i
    obtain ⟨y, z, t, hy, hz, he⟩ := hdec x hx
    have h := (hchar y z t hy hz).2.1
    rw [← he] at h
    have h' : τ x = fun i => (t i).val := h
    rw [h']; exact (t i).ne_zero
  have dg_inv : ∀ t : Fin n → ℝˣ, (dg t)⁻¹ = dg t⁻¹ := by
    intro t
    rw [inv_eq_iff_mul_eq_one, real_diagonalUnit_mul, mul_inv_cancel, real_diagonalUnit_one]
  let f : GL (Fin n) ℝ → ℂ := fun g => F g.val
  have fwz : ∀ z, Uni z → f (w * z) = (bp η z.val : ℂ) := by
    intro z hz
    have e : w * z = 1 * dg 1 * w * z := by rw [real_diagonalUnit_one]; group
    show F (w * z).val = _
    rw [e, hF 1 z 1 uni_one hz]
    simp [chs, signCharacter_one]
  intro _
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro y t g hy
    have hprod : (∏ i : Fin n, realQuasiCharacter₂ (c i) (t i) * ((‖((t i : ℝˣ) : ℝ)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)) =
        ∏ i, chs i (t i).val := Finset.prod_congr rfl fun i _ => character_mul_norm_rpow_eq_signCharacter (c i) _ (t i)
    rw [hprod]
    by_cases hg : g.val ∈ O
    · obtain ⟨y', z', t', hy', hz', rfl⟩ := hdecG g hg
      have e : y * dg t * (y' * dg t' * w * z') = (y * (dg t * y' * (dg t)⁻¹)) * dg (t * t') * w * z' := by
        rw [← real_diagonalUnit_mul]; group
      show F (y * dg t * (y' * dg t' * w * z')).val = _ * F (y' * dg t' * w * z').val
      rw [e, hF _ _ _ (uni_mul _ _ hy (uni_conj t hy')) hz', hF _ _ _ hy' hz']
      have : ∀ i, chs i ((t * t') i).val = chs i (t i).val * chs i (t' i).val := fun i => by
        rw [Pi.mul_apply, Units.val_mul]; exact signCharacter_mul _ _ (t i).ne_zero (t' i).ne_zero
      simp only [this, Finset.prod_mul_distrib]
      ring
    · have hn : (y * dg t * g).val ∉ O := by
        intro h
        obtain ⟨y'', z'', t'', hy'', hz'', he⟩ := hdecG _ h
        apply hg
        have e1 : g = (dg t)⁻¹ * y⁻¹ * (y * dg t * g) := by group
        rw [he] at e1
        have e2 : (dg t)⁻¹ * y⁻¹ * (y'' * dg t'' * w * z'') =
            (dg t⁻¹ * (y⁻¹ * y'') * (dg t⁻¹)⁻¹) * dg (t⁻¹ * t'') * w * z'' := by
          rw [← real_diagonalUnit_mul, ← dg_inv]; group
        rw [e1, e2]
        exact (hchar _ _ _ (uni_conj _ (uni_mul _ _ (uni_inv _ hy) hy'')) hz'').1
      show F (y * dg t * g).val = _ * F g.val
      rw [hF0 _ hn, hF0 _ hg, mul_zero]
  ·
    intro g
    refine ⟨fun x : Mx n ℝ => F (of.symm (g.val * of x)), ?_, fun h => rfl⟩
    have hFD : ContDiffOn ℝ (⊤ : ℕ∞) F {x : Mx n ℝ | (of x).det ≠ 0} := by
      intro x hx
      apply ContDiffAt.contDiffWithinAt
      by_cases hxO : x ∈ O
      · have hev : F =ᶠ[𝓝 x] fun x' => (∏ i, chs i (τ x' i)) * (bp η (ζ x') : ℂ) := by
          filter_upwards [hO.mem_nhds hxO] with x' hx'
          simp only [F]; rw [if_pos hx']
        apply ContDiffAt.congr_of_eventuallyEq _ hev
        have hτx : ContDiffAt ℝ (⊤ : ℕ∞) τ x := hτ.contDiffAt (hO.mem_nhds hxO)
        have hζx : ContDiffAt ℝ (⊤ : ℕ∞) ζ x := hζ.contDiffAt (hO.mem_nhds hxO)
        apply ContDiffAt.mul
        · apply contDiffAt_prod
          intro i _
          exact (contDiffAt_signCharacter _ _ (hτne x hxO i)).comp x (contDiffAt_pi.mp hτx i)
        · exact ofRealCLM.contDiff.contDiffAt.comp x ((contDiff_bp₂ η).contDiffAt.comp x hζx)
      · have h0 : IsUnit (of x) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
        set S := (UpperTriangularSet₂ (n := n)) * ((fun z => w * z) '' UnipotentNeighbourhood (n := n) η) with hSdef
        have hS : IsClosed S := cell_closed w η hη0.le
        have hx0 : uu x ∉ S := by
          intro hS'
          obtain ⟨b, hb, wz, ⟨z, hz, rfl⟩, he⟩ := Set.mem_mul.mp hS'
          obtain ⟨y, t, hy, rfl⟩ := tri_dec hb
          apply hxO
          have h1 := (hchar y z t hy hz.1).1
          have e : y * dg t * w * z = uu x := by rw [← he]; group
          rw [e, real_unitOfMatrix_val h0] at h1
          exact h1
        apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [eventually_out S hS h0 hx0] with x' hx'
        by_contra hne
        have hx'O : x' ∈ O := by
          by_contra h; exact hne (hF0 x' h)
        obtain ⟨y, z, t, hy, hz, he⟩ := hdec x' hx'O
        have hbp : bp η z.val ≠ 0 := by
          intro hb
          apply hne
          have := hF y z t hy hz
          rw [← he] at this
          rw [show F x' = F (of x') from rfl, this, hb, ofReal_zero, mul_zero]
        apply hx'
        have hu : IsUnit (of x') := by rw [he]; exact (y * dg t * w * z).isUnit
        have e : uu x' = y * dg t * (w * z) := by
          apply Units.ext; rw [real_unitOfMatrix_val hu, he, mul_assoc]
        rw [e]
        refine Set.mem_mul.mpr ⟨y * dg t, ?_, w * z, ⟨z, ⟨hz, fun a b => (abs_sub_one_lt_of_bp_ne_zero hη0 hbp a b).le⟩, rfl⟩, rfl⟩
        intro a b hba
        rw [Units.val_mul]
        change (y.val * diagonal fun i => ((t i : ℝˣ) : ℝ)) a b = 0
        rw [mul_diagonal, hy a b hba.le, if_neg (ne_of_gt hba), zero_mul]
    apply hFD.comp
    · apply ContDiff.contDiffOn
      rw [contDiff_pi]; intro a
      rw [contDiff_pi]; intro b
      show ContDiff ℝ (⊤ : ℕ∞) fun x : Mx n ℝ => ∑ k, g.val a k * x k b
      apply ContDiff.sum; intro k _
      exact contDiff_const.mul ((contDiff_apply ℝ ℝ b).comp (contDiff_apply ℝ (Fin n → ℝ) k))
    · intro x hx
      have hg : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
      show (of (of.symm (g.val * of x))).det ≠ 0
      rw [Equiv.apply_symm_apply, det_mul]
      exact mul_ne_zero hg hx
  ·
    refine ⟨max 2 ((n.factorial : ℝ) * 2 ^ n), fun z hz hne => ?_⟩
    have hzU : Uni z := hz.1
    rw [fwz z hzU] at hne
    have hbp : bp η z.val ≠ 0 := fun h => hne (by rw [h, ofReal_zero])
    have h3 : η ≤ 1 := by
      rw [hη, div_le_one (by positivity)]; nlinarith
    have hent : ∀ a b, ‖z.val a b‖ ≤ 2 := by
      intro a b
      have h1 := abs_sub_one_lt_of_bp_ne_zero hη0 hbp a b
      have h2 : |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp
      rw [Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub (z.val a b) ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
      linarith
    intro a b
    refine ⟨(hent a b).trans (le_max_left _ _), ?_⟩
    rw [GeneralLinearForms.GodementJacquet.BigCellBumpFunction.uni_inv hzU, adjugate_apply]
    refine le_trans ?_ (le_max_right _ _)
    apply GeneralLinearForms.GodementJacquet.ZetaIntegrability.det_bd
    intro i j
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact hent i j
  ·
    have e : w = 1 * dg 1 * w * 1 := by rw [real_diagonalUnit_one]; group
    show F w.val = 1
    rw [e, hF 1 1 1 uni_one uni_one]
    simp [chs, signCharacter_one, bump_one₂]
  ·
    intro z hz
    rw [fwz z hz]
    by_cases h0 : bp η z.val = 0
    · rw [h0]; simp
    set s := sup 0 z with hsdef
    have hs : |s| ≤ 1 / 4 := by
      have hterm : ∀ a b : Fin n, |(if 0 ≤ a.val ∧ a.val + 1 = b.val then z.val a b else 0)| ≤ η := by
        intro a b
        split_ifs with hab
        · have hne : a ≠ b := by intro h; rw [h] at hab; omega
          have := abs_sub_one_lt_of_bp_ne_zero hη0 h0 a b
          rw [one_apply_ne hne, sub_zero] at this
          exact this.le
        · simp [hη0.le]
      calc |s| ≤ ∑ a : Fin n, |∑ b : Fin n, (if 0 ≤ a.val ∧ a.val + 1 = b.val then z.val a b else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, η :=
            Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun b _ => hterm a b)
        _ = (n : ℝ) * ((n : ℝ) * η) := by simp
        _ ≤ 1 / 4 := by
            rw [hη]
            rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hre : (exp (-(2 * Real.pi * I * (s : ℂ))) * (bp η z.val : ℂ)).re = Real.cos (2 * Real.pi * s) * bp η z.val := by
      rw [mul_comm, re_ofReal_mul, exp_re]
      have h1 : (-(2 * Real.pi * I * (s : ℂ))).re = 0 := by simp
      have h2 : (-(2 * Real.pi * I * (s : ℂ))).im = -(2 * Real.pi * s) := by simp
      rw [h1, h2, Real.exp_zero, one_mul, Real.cos_neg]; ring
    rw [hre]
    apply mul_nonneg _ (zero_le_bp _ _)
    apply Real.cos_nonneg_of_mem_Icc
    have := abs_le.mp hs
    constructor <;> nlinarith [Real.pi_pos]

end GeneralLinearForms.GodementJacquet.BigCellBumpFunction
