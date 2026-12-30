import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.GeometricData

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime] {h : ℕ}

theorem ringAutOnVector_vectorSeries_eval (ps : RingAut ℂ_[q]) (hn : ∀ x, ‖ps x‖ = ‖x‖) (a : ℕ → (Fin h → ℂ_[q]))
    (t : ℂ_[q]) : RingAutOnVector ps (L6_ev a t) = L6_ev (fun n => RingAutOnVector ps (a n)) (ps t) := by
  have hc : Continuous ps := (AddMonoidHomClass.isometry_of_norm ps hn).continuous
  have hn' : ∀ x, ‖ps.symm x‖ = ‖x‖ := fun x => by
    rw [← hn (ps.symm x), RingEquiv.apply_symm_apply]
  have hc' : Continuous ps.symm := (AddMonoidHomClass.isometry_of_norm ps.symm hn').continuous
  let Φ : (Fin h → ℂ_[q]) ≃+ (Fin h → ℂ_[q]) := AddEquiv.piCongrRight (fun _ => ps.toAddEquiv)
  have hΦ : Continuous Φ := continuous_pi fun j => hc.comp (continuous_apply j)
  have hΦ' : Continuous Φ.symm := continuous_pi fun j => hc'.comp (continuous_apply j)
  have key := Function.LeftInverse.map_tsum (L := SummationFilter.unconditional ℕ) (fun n => t ^ n • a n) hΦ hΦ'
    (fun x => Φ.symm_apply_apply x)
  unfold L6_ev
  change Φ (∑' n, t ^ n • a n) = _
  rw [key]
  congr 1
  funext n j
  simp [Φ, RingAutOnVector, map_mul, map_pow]

theorem summable_pow_smul_iff_of_norm_eq (a : ℕ → (Fin h → ℂ_[q])) {s s' : ℂ_[q]} (hs : ‖s‖ = ‖s'‖) :
    Summable (fun n => s ^ n • a n) ↔ Summable (fun n => s' ^ n • a n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero (f := fun n => s ^ n • a n),
    tendsto_zero_iff_norm_tendsto_zero (f := fun n => s' ^ n • a n)]
  simp only [norm_smul, norm_pow, hs]

theorem vectorSeries_eval_mulVec (B : Matrix (Fin h) (Fin h) ℂ_[q]) (a : ℕ → (Fin h → ℂ_[q]))
    (s : ℂ_[q]) (hs : Summable fun n => s ^ n • a n) :
    L6_ev (fun n => B *ᵥ a n) s = B *ᵥ L6_ev a s := by
  unfold L6_ev
  have hcB : Continuous (Matrix.mulVecLin B) :=
    Continuous.matrix_mulVec continuous_const continuous_id
  rw [← Matrix.mulVecLin_apply, hs.map_tsum (Matrix.mulVecLin B) hcB]
  congr 1
  funext n
  simp


theorem isometryEquivarianceOfCoeffAction_holds : PadicSections.Y.IsometryEquivarianceOfCoeffAction := by
  intro q _ h d c hZ hn hQ hu hv hu0 hA i e he
  have hfix : ∀ j, c.ps (PadicIntToPadicComplex₇ (e j)) = PadicIntToPadicComplex₇ (e j) := fun j => by
    simp only [PadicIntToPadicComplex₇, RingHom.comp_apply]; exact hQ _
  have hom' : (fun j => PadicIntToPadicComplex₇ ((c.A *ᵥ e) j)) = c.A.map PadicIntToPadicComplex₇ *ᵥ (fun j => PadicIntToPadicComplex₇ (e j)) := by
    funext j; exact RingHom.map_mulVec PadicIntToPadicComplex₇ c.A e j
  have hdot : ∀ x : Fin h → ℂ_[q], c.ps ((fun j => PadicIntToPadicComplex₇ (e j)) ⬝ᵥ x) =
      (fun j => PadicIntToPadicComplex₇ (e j)) ⬝ᵥ RingAutOnVector c.ps x := fun x => by
    simp only [dotProduct, map_sum, map_mul, hfix, RingAutOnVector]
  have hBB' := hA _ he
  obtain ⟨hzt, hz0, -, -⟩ := hZ.2 i _ he
  obtain ⟨-, -, -, huniq⟩ := hZ.2 i _ hBB'
  have hpst : c.ps (c.z i (fun j => PadicIntToPadicComplex₇ (e j))) =
      c.z i (c.A.map PadicIntToPadicComplex₇ *ᵥ (fun j => PadicIntToPadicComplex₇ (e j))) := by
    apply huniq
    · rw [hn]; exact hzt
    · by_cases hs : Summable (fun n => c.ps (c.z i (fun j => PadicIntToPadicComplex₇ (e j))) ^ n • c.v i n)
      · have h1 := congrArg c.ps hz0
        rw [hdot, ringAutOnVector_vectorSeries_eval c.ps hn, map_zero] at h1
        simp_rw [hv] at h1
        rw [vectorSeries_eval_mulVec _ _ _ hs, dotProduct_mulVec, vecMul_transpose] at h1
        exact h1
      · simp [L6_ev, tsum_eq_zero_of_not_summable hs]
  have huB : ∀ n, RingAutOnVector c.ps (c.u i n) = (c.A.map PadicIntToPadicComplex₇)ᵀ *ᵥ c.u i n := by
    intro n
    cases n with
    | zero => exact hu0 i
    | succ n =>
      rw [hu i n]
      have h2 : RingAutOnVector c.ps ((((n + 1 : ℕ) : ℂ_[q]))⁻¹ • c.v i n) =
          (((n + 1 : ℕ) : ℂ_[q]))⁻¹ • RingAutOnVector c.ps (c.v i n) := by
        funext j; simp [RingAutOnVector, map_inv₀]
      rw [h2, hv, Matrix.mulVec_smul]
  unfold FormSeriesDotProduct
  rw [hom', ← hpst, hdot]
  by_cases hs : Summable (fun n => c.z i (fun j => PadicIntToPadicComplex₇ (e j)) ^ n • c.u i n)
  · have hs' := (summable_pow_smul_iff_of_norm_eq (c.u i) (hn (c.z i (fun j => PadicIntToPadicComplex₇ (e j))))).2 hs
    rw [ringAutOnVector_vectorSeries_eval c.ps hn]
    simp_rw [huB]
    rw [vectorSeries_eval_mulVec _ _ _ hs', dotProduct_mulVec, vecMul_transpose]
  · have hs' : ¬ Summable (fun n => c.ps (c.z i (fun j => PadicIntToPadicComplex₇ (e j))) ^ n • c.u i n) :=
      fun h' => hs ((summable_pow_smul_iff_of_norm_eq (c.u i) (hn _)).1 h')
    have h0 : L6_ev (c.u i) (c.z i (fun j => PadicIntToPadicComplex₇ (e j))) = 0 :=
      tsum_eq_zero_of_not_summable hs
    have h0' : L6_ev (c.u i) (c.ps (c.z i (fun j => PadicIntToPadicComplex₇ (e j)))) = 0 :=
      tsum_eq_zero_of_not_summable hs'
    have h00 : RingAutOnVector c.ps (0 : Fin h → ℂ_[q]) = 0 := by
      funext j; simp [RingAutOnVector]
    rw [h0, h0', h00]
    simp

end Y
end PadicSections
