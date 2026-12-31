import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.TraceBoundLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Invariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap_lim {X K A P : ℝ} (hP : 1 < P) (hK : 0 < K)
    (h : ∀ i : ℕ, X ≤ K + A * (P ^ i)⁻¹) : X ≤ 2 * K := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (|A| / K) hP
  have hPi : 0 < P ^ i := pow_pos (by linarith) i
  have h1 : A * (P ^ i)⁻¹ ≤ K := by
    rw [← div_eq_mul_inv, div_le_iff₀ hPi]
    have h2 := (div_lt_iff₀ hK).mp hi
    rw [mul_comm] at h2
    linarith [le_abs_self A]
  linarith [h i]

theorem ap_step {tr q t : ℚ_[p]} {e B b : ℝ} (h1 : ‖tr - q ^ 2 * t‖ ≤ e ^ 3 * B)
    (h2 : ‖tr‖ ≤ b) (hq : ‖q‖ = e) : e ^ 2 * ‖t‖ ≤ b + e ^ 3 * B := by
  have h3 := norm_sub_le tr (tr - q ^ 2 * t)
  rw [sub_sub_cancel, norm_mul, norm_pow, hq] at h3
  linarith

theorem ap_alg {a u B P : ℝ} (n h k j i : ℕ) (hP : 1 < P) (hu : 0 < u)
    (hm : (u / P ^ (n + k + (j + i))) ^ 2 * a ≤
      (P ^ (n * h + (2 * (j + i) + 4)))⁻¹ + (u / P ^ (n + k + (j + i))) ^ 3 * B) :
    a * P ^ (n * h) ≤ P ^ (2 * n + 2 * k) / u ^ 2 +
      (P ^ (n * h) * (u / P ^ (n + k + j)) * B) * (P ^ i)⁻¹ := by
  have hP0 : 0 < P := by linarith
  have hc : 0 ≤ P ^ (n * h) * P ^ (2 * (n + k + (j + i))) / u ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hm hc
  have e1 : a * P ^ (n * h) = P ^ (n * h) * P ^ (2 * (n + k + (j + i))) / u ^ 2 *
      ((u / P ^ (n + k + (j + i))) ^ 2 * a) := by
    field_simp
    ring
  have e2 : P ^ (n * h) * P ^ (2 * (n + k + (j + i))) / u ^ 2 *
      ((P ^ (n * h + (2 * (j + i) + 4)))⁻¹ + (u / P ^ (n + k + (j + i))) ^ 3 * B) =
      P ^ (2 * n + 2 * k) / (u ^ 2 * P ^ 4) +
        (P ^ (n * h) * (u / P ^ (n + k + j)) * B) * (P ^ i)⁻¹ := by
    field_simp
    ring
  have e3 : P ^ (2 * n + 2 * k) / (u ^ 2 * P ^ 4) ≤ P ^ (2 * n + 2 * k) / u ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ hP.le
    nlinarith [sq_nonneg u]
  rw [e1]
  linarith [hmul, e2, e3]

theorem traceBoundOfPresentation_of_traceBoundAtLevel (hEig : tracesAgainstPullback p) (hLvl : traceBoundAtLevel p) (hD1 : D1_Cut p)
    (hC1 : C1_Cut p) (hLev : levelSubgroupIsKernel p) : traceBoundOfPresentation p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin V hV hPS
  obtain ⟨h, π, r, x, hCo, hx, k, hall⟩ := hPS
  have hφ : Continuous φ := hCA.1.1
  have hE : IsExp p E := hCA.1.2.2.1
  obtain ⟨-, -, hnorm, -⟩ := AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p E hE
  have hP1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hu0 : 0 < ‖E 1 - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hE.2.2.2)
  obtain ⟨C0, hC0⟩ := pow_unbounded_of_one_lt (2 / ‖E 1 - 1‖ ^ 2) hP1
  refine ⟨2 * k + C0, fun n d hd f hf => ?_⟩
  obtain ⟨hKV, hTV, Z, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hall n
  have hPSn : hasModulePresentationAtLevel p φ E m V h π r x k n Z Ψ := ⟨hKV, hTV, h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨hNN, hNS, hNo, hidx⟩ := hLev F V h π hV hCo n
  have hNset : ((LevelKernelClosure p n V : Subgroup F) : Set F) = NN p n V := Set.ext fun y => hNS y
  have hNopen : IsOpen ((LevelKernelClosure p n V : Subgroup F) : Set F) := by rw [hNset]; exact hNo
  have hπ := hCo.1
  have hsub : ∀ y, y ∈ LevelKernelClosure p n V → y ∈ V := fun y hy => ((hNN y).1 ((hNS y).1 hy)).1
  have hdN : d ∈ Subgroup.normalizer ((LevelKernelClosure p n V : Subgroup F) : Set F) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    show g ∈ LevelKernelClosure p n V ↔ d * g * d⁻¹ ∈ LevelKernelClosure p n V
    rw [hNS, hNS, hNN, hNN]
    constructor
    · rintro ⟨hg, hg0⟩
      have hm : d * g * d⁻¹ ∈ V := V.mul_mem (V.mul_mem hd hg) (V.inv_mem hd)
      exact ⟨hm, by rw [ap_bar_conj p hπ n hd hg, hg0]⟩
    · rintro ⟨hg, hg0⟩
      have hg' : g ∈ V := by
        have := V.mul_mem (V.mul_mem (V.inv_mem hd) hg) hd
        simpa [mul_assoc] using this
      exact ⟨hg', by rw [← ap_bar_conj p hπ n hd hg', hg0]⟩
  have hf' : IsInd p f {y | d⁻¹ * y ∈ LevelKernelClosure p n V} := by
    intro y
    have := hf y
    simp only [Set.mem_ofPred_eq] at this ⊢
    rw [hNS]
    exact this
  obtain ⟨j, W, D, hK, hT, hDs, hDu⟩ := existsAdmissibleLevel_of_weightEndomorphism p hD1 F φ E hCA _ hNopen
  obtain ⟨c, hc, -⟩ := hC1 F _ hNopen d hdN
  have hQ := hPin _ hNopen d hdN j W D c hK hDs hc f hf'
  have hTN : Keeps (φ ^ p ^ (n + k) : MulAut F) (LevelKernelClosure p n V) := by
    intro y
    constructor
    · intro hy
      have hyV : y ∈ V := (hKV y).1 (hsub _ hy)
      have h0 : y⁻¹ * (φ ^ p ^ (n + k) : MulAut F) y ∈ LevelKernelClosure p n V := (hNS _).2 (hTV y hyV)
      have := (LevelKernelClosure p n V).mul_mem hy ((LevelKernelClosure p n V).inv_mem h0)
      simpa [mul_assoc] using this
    · intro hy
      have hyV : y ∈ V := hsub _ hy
      have h0 : y⁻¹ * (φ ^ p ^ (n + k) : MulAut F) y ∈ LevelKernelClosure p n V := (hNS _).2 (hTV y hyV)
      have := (LevelKernelClosure p n V).mul_mem hy h0
      simpa using this
  have hkeep : ∀ i : ℕ, Keeps (φ ^ p ^ (n + k + i) : MulAut F) (LevelKernelClosure p n V) := by
    intro i
    rw [pow_add p (n + k) i, pow_mul]
    exact keeps_mulAut_pow₂ _ _ hTN _
  let Φ : ℕ → Module.End ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)) := fun i =>
    AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.padicHomsPullback p (LevelKernelClosure p n V) (φ ^ p ^ (n + k + i) : MulAut F) (continuous_mulAut_pow₄ φ hφ _) (hkeep i)
  have hΦ : ∀ (i : ℕ) (lam : ContinuousPadicHoms p (LevelKernelClosure p n V)) (x y : LevelKernelClosure p n V),
      (y : F) = (φ ^ p ^ (n + k + i) : MulAut F) (x : F) →
      (Φ i lam : LevelKernelClosure p n V → ℚ_[p]) x = (lam : LevelKernelClosure p n V → ℚ_[p]) y := by
    intro i lam x y hxy
    exact congrArg (lam : LevelKernelClosure p n V → ℚ_[p]) (Subtype.ext hxy.symm : (⟨_, (hkeep i x).2 x.2⟩ : LevelKernelClosure p n V) = y)
  have hL := fun i : ℕ =>
    hLvl F φ E m V h π r x k n Z Ψ hφ hE hV hCo hx hPSn d hd c hc i (Φ i) (hΦ i)
  have hFD := (hL 0).1
  obtain ⟨B, hB⟩ := hEig F φ E m (LevelKernelClosure p n V) j D d c hFD hE hT hDs hDu hdN hc
  have key : ∀ i : ℕ,
      ‖LinearMap.trace ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)) (D * (D - (m : ℚ_[p]) • 1) * c)‖ *
          (p : ℝ) ^ (n * h) ≤
        (p : ℝ) ^ (2 * n + 2 * k) / ‖E 1 - 1‖ ^ 2 +
          ((p : ℝ) ^ (n * h) * (‖E 1 - 1‖ / (p : ℝ) ^ (n + k + j)) * B) * ((p : ℝ) ^ i)⁻¹ := by
    intro i
    have hle : j ≤ n + k + (j + i) := by omega
    have e1 := hB (n + k + (j + i)) hle (Φ (j + i)) (hΦ (j + i))
    have e2 := (hL (j + i)).2
    have he : ‖E ((p : ℤ_[p]) ^ (n + k + (j + i))) - 1‖ =
        ‖E 1 - 1‖ / (p : ℝ) ^ (n + k + (j + i)) := by
      rw [hnorm, PadicInt.norm_p_pow, zpow_neg, zpow_natCast]
      ring
    rw [zpow_neg, zpow_natCast] at e2
    have hm := ap_step p e1 e2 (PadicInt.norm_def).symm
    rw [he] at hm
    exact ap_alg n h k j i hP1 hu0 hm
  have hK0 : 0 < (p : ℝ) ^ (2 * n + 2 * k) / ‖E 1 - 1‖ ^ 2 := by positivity
  have hX := ap_lim hP1 hK0 key
  have hVi : (V.index : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (index_ne_zero_of_isOpen₂ V hV)
  have hnormQ : ‖(V.index : ℂ_[p]) * Q f‖ =
      ‖LinearMap.trace ℚ_[p] (ContinuousPadicHoms p (LevelKernelClosure p n V)) (D * (D - (m : ℚ_[p]) • 1) * c)‖ *
        (p : ℝ) ^ (n * h) := by
    rw [hQ, hidx, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), ← map_mul, norm_algebraMap']
    push_cast
    have hp0 : (p : ℚ_[p]) ^ (n * h) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Fact.out : p.Prime).ne_zero)
    rw [show ∀ t : ℚ_[p], (V.index : ℚ_[p]) * (t / ((V.index : ℚ_[p]) * (p : ℚ_[p]) ^ (n * h))) =
        t / (p : ℚ_[p]) ^ (n * h) from fun t => by field_simp]
    rw [norm_div, Padic.norm_p_pow, zpow_neg, zpow_natCast, div_inv_eq_mul]
  rw [hnormQ]
  calc _ ≤ 2 * ((p : ℝ) ^ (2 * n + 2 * k) / ‖E 1 - 1‖ ^ 2) := hX
    _ = (p : ℝ) ^ (2 * n + 2 * k) * (2 / ‖E 1 - 1‖ ^ 2) := by ring
    _ ≤ (p : ℝ) ^ (2 * n + 2 * k) * (p : ℝ) ^ C0 :=
        mul_le_mul_of_nonneg_left hC0.le (by positivity)
    _ = (p : ℝ) ^ (2 * n + (2 * k + C0)) := by ring

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
