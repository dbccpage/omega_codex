import Gln.ArtinConjecture.GaloisFields.LFunctions.MomentBounds.Moments
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem ηP_eq (x : ℝ) : ArtinGalois.A9.ηP W i x = twoPointCutoff 1 (x * ArtinGalois.A9.lX W i + 1) := by
  funext ν
  simp only [ArtinGalois.A9.ηP, twoPointCutoff, η₀]
  rw [show 1 - (ν - x * ArtinGalois.A9.lX W i) = x * ArtinGalois.A9.lX W i + 1 - ν by ring]

theorem ηlo_eq : ArtinGalois.A9.ηlo W i =
    twoPointCutoff ((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1) (ArtinGalois.A9.lX W i / 20 + 1) := by
  funext ν
  simp only [ArtinGalois.A9.ηlo, twoPointCutoff, η₀]
  rw [show 1 - (ν - ArtinGalois.A9.lX W i / 20) = ArtinGalois.A9.lX W i / 20 + 1 - ν by ring, ← add_assoc]

theorem ηhi_eq : ArtinGalois.A9.ηhi W i = twoPointCutoff (-(ArtinGalois.A9.lX W i / 20)) (aa B * ArtinGalois.A9.lX W i + 2) := by
  funext ν
  simp only [ArtinGalois.A9.ηhi, twoPointCutoff, η₀, st_symm]
  rw [show 1 - (ν - aa B * ArtinGalois.A9.lX W i - 1) = aa B * ArtinGalois.A9.lX W i + 2 - ν by ring, ← sub_eq_add_neg, mul_comm]

theorem twiceDiffBoundedCut_of_test {h : ℕ} {η : ℝ → ℂ} (ht : Test h 2 1 η) : TwiceDiffBoundedCut 1 (-(h : ℝ)) h η where
  cd := by simpa using ht.1
  supp := ht.2.1
  le := by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  bd ν := ⟨by simpa using ht.2.2 0 (by norm_num) ν, ht.2.2 2 le_rfl ν⟩

theorem Y_T1 (hW : W.Ax c) {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {ψ : Option B.Form}
    (hψ : ψ ∈ Y) (hc : cd B ψ ≤ W.T i) : T1 W c i (off W.S (dt B ψ)) := by
  rcases hY with e | e <;> subst e
  · obtain ⟨π, rfl, hr⟩ := hψ
    refine Or.inr (Or.inr ⟨π, ⟨hr, hc.trans ?_⟩, rfl⟩)
    simpa [TowerWithFamilies.H] using Real.rpow_le_rpow_of_exponent_le (x := W.T i) (by linarith [hW.T1 i]) hW.A1.2.1
  · obtain rfl : ψ = none := hψ
    exact Or.inl rfl

theorem consts (B : Base) : 2 ≤ (aa B : ℝ) ∧ 0 < δ₁ B ∧ δ₁ B * (10 * (A₁ B : ℝ)) = 1 ∧
    0 < ε₁ B ∧ ε₁ B ≤ 1 ∧ δ₁ B = 200 * ε₁ B ∧ (A₁ B : ℝ) = 5 * aa B + 5 := by
  have ha : 2 ≤ (aa B : ℝ) := by exact_mod_cast (show 2 ≤ aa B by unfold aa; omega)
  have hA : (A₁ B : ℝ) = 5 * aa B + 5 := by unfold A₁; push_cast; ring
  have hd : δ₁ B * (10 * (A₁ B : ℝ)) = 1 := by
    unfold δ₁; rw [one_div, inv_mul_cancel₀]; rw [hA]; positivity
  have hd0 : 0 < δ₁ B := by unfold δ₁; rw [hA]; positivity
  refine ⟨ha, hd0, hd, by unfold ε₁; positivity, ?_, by unfold ε₁; ring, hA⟩
  unfold ε₁; nlinarith

structure Big (W : TowerWithFamilies B) (i : W.Fam) (R : ℝ) : Prop where
  T2 : 2 ≤ W.T i
  one : 1 ≤ W.𝓛 i
  le : W.𝓛 i ≤ R

variable {R : ℝ} (b : Big W i R)
include b

theorem Big.facts : 1 ≤ R ∧ 1 ≤ (W.N : ℝ) ∧ 0 < W.ι i ∧ W.ι i ≤ 1 ∧ 1 ≤ ArtinGalois.A9.lX W i ∧
    W.ι i * ArtinGalois.A9.lX W i = W.N ∧ ArtinGalois.A9.σ W * ArtinGalois.A9.lX W i = δ₁ B * W.𝓛 i ∧
    ArtinGalois.A9.lX W i ≤ W.N * R ∧ 0 < W.T i ∧ 0 < W.X i ∧ 0 ≤ ArtinGalois.A9.σ W ∧ ArtinGalois.A9.σ W ≤ 1 ∧
    1 / W.ι i ≤ R ∧ ArtinGalois.A9.lX W i = W.N * W.𝓛 i := by
  have hT : 0 < W.T i := by linarith [b.T2]
  have hN : (1 : ℝ) ≤ W.N := by exact_mod_cast (show 1 ≤ W.N by unfold TowerWithFamilies.N; omega)
  have e : ArtinGalois.A9.lX W i = W.N * W.𝓛 i := by
    simp [ArtinGalois.A9.lX, TowerWithFamilies.X, TowerWithFamilies.𝓛, Real.log_pow]
  obtain ⟨-, hd0, hd, -, -, -, hA⟩ := consts B
  have hd1 : δ₁ B ≤ 1 := by nlinarith
  have hσ : ArtinGalois.A9.σ W = δ₁ B / W.N := rfl
  have h1 := b.one
  refine ⟨h1.trans b.le, hN, ?_, ?_, ?_, ?_, ?_, ?_, hT, pow_pos hT _, ?_, ?_, ?_, e⟩
  · unfold TowerWithFamilies.ι; positivity
  · unfold TowerWithFamilies.ι; rw [div_le_one (by linarith)]; exact h1
  · rw [e]; exact one_le_mul_of_one_le_of_one_le hN h1
  · rw [e, TowerWithFamilies.ι]; field_simp
  · rw [e, hσ]; field_simp
  · rw [e]; exact mul_le_mul_of_nonneg_left b.le (by linarith)
  · rw [hσ]; positivity
  · rw [hσ, div_le_one (by linarith)]; linarith
  · unfold TowerWithFamilies.ι; rw [one_div_one_div]; exact b.le

theorem Big.cutoff_size_bounds {x : ℝ} (hx0 : 0 ≤ x) {a : ℝ} (hx : x ≤ a) :
    (x * ArtinGalois.A9.lX W i + 1 - -1) ≤ (a * W.N + 2) * R ∧
    Real.exp ((W.ι i - ArtinGalois.A9.σ W) * -1) + Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (x * ArtinGalois.A9.lX W i + 1)) ≤
      2 * Real.exp (a * W.N + 2) := by
  obtain ⟨hR, hN, hι, hι1, hl, hιl, hσl, hlR, hT, hX, hσ, hσ1, -, -⟩ := b.facts
  have ha : 0 ≤ a := hx0.trans hx
  constructor
  · nlinarith [mul_le_mul hx hlR (by linarith) ha]
  · rw [two_mul]
    refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)
    · nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ W.N)]
    · nlinarith [mul_nonneg hσ (mul_nonneg hx0 (by linarith : 0 ≤ ArtinGalois.A9.lX W i)),
        mul_le_mul_of_nonneg_right hx (by linarith : (0 : ℝ) ≤ W.N)]

theorem Big.low_cutoff_bound : (ArtinGalois.A9.lX W i / 20 + 1 - -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) ≤
      ((2 * aa B + 4) * W.N + 2) * R ∧
    Real.exp ((W.ι i - ArtinGalois.A9.σ W) * -((2 * aa B + 3) * ArtinGalois.A9.lX W i + 1)) +
      Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (ArtinGalois.A9.lX W i / 20 + 1)) ≤
      2 * Real.exp (W.N + 1) * W.T i ^ (1 / 20 : ℝ) := by
  obtain ⟨hR, hN, hι, hι1, hl, hιl, hσl, hlR, hT, hX, hσ, hσ1, -, -⟩ := b.facts
  obtain ⟨ha, hd0, hd, -, -, -, hA⟩ := consts B
  have hL : 0 ≤ W.𝓛 i := zero_le_one.trans b.one
  constructor
  · nlinarith
  · rw [mul_assoc (2 : ℝ) (Real.exp _), Real.rpow_def_of_pos hT, ← Real.exp_add,
      show Real.log (W.T i) = W.𝓛 i from rfl]
    refine (add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_)).trans_eq (two_mul _).symm
    · have h1 : δ₁ B * (2 * aa B + 3) ≤ 1 / 20 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hL]
    · nlinarith

theorem Big.high_cutoff_bound (norms_le_uniformBound : (W.N : ℝ) ≤ δ₁ B * W.𝓛 i) :
    (aa B * ArtinGalois.A9.lX W i + 2 - ArtinGalois.A9.lX W i / 20) ≤ ((2 * aa B + 4) * W.N + 2) * R ∧
    Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (ArtinGalois.A9.lX W i / 20)) +
      Real.exp ((W.ι i - ArtinGalois.A9.σ W) * (aa B * ArtinGalois.A9.lX W i + 2)) ≤
      2 * Real.exp (W.N + 1) * W.T i ^ (-10 * ε₁ B) := by
  obtain ⟨hR, hN, hι, hι1, hl, hιl, hσl, hlR, hT, hX, hσ, hσ1, -, -⟩ := b.facts
  obtain ⟨ha, hd0, hd, -, -, h200, hA⟩ := consts B
  have hL : 0 ≤ W.𝓛 i := zero_le_one.trans b.one
  have hle : W.ι i - ArtinGalois.A9.σ W ≤ 0 := by
    by_contra h
    nlinarith [mul_pos (not_le.1 h) (by linarith : 0 < ArtinGalois.A9.lX W i)]
  constructor
  · nlinarith
  · rw [mul_assoc, two_mul, Real.rpow_def_of_pos hT, ← Real.exp_add,
      show Real.log (W.T i) = W.𝓛 i from rfl]
    have h1 : (W.ι i - ArtinGalois.A9.σ W) * (ArtinGalois.A9.lX W i / 20) ≤ W.N + 1 + W.𝓛 i * (-10 * ε₁ B) := by
      nlinarith
    refine add_le_add (Real.exp_le_exp.2 h1) (Real.exp_le_exp.2 (le_trans ?_ h1))
    exact mul_le_mul_of_nonpos_left (by nlinarith) hle

end ArtinGaloisProofs.CutoffMomentBound
