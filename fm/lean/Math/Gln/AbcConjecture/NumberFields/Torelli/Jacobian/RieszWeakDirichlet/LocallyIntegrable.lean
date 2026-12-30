import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.Abel.LocallyIntegrable

open Complex MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate ContDiff

theorem locallyIntegrableOn_pull {S : Surf} {a : S.C → ℂ}
    (h : ∀ b, S.IsSmoothEverywhere 0 1 b → S.AreaIntegrable fun P => a P * b P) {ψ : ℂ → S.C} {U : Set ℂ}
    (hψ : S.Param ψ U) : LocallyIntegrableOn (S.pull 1 0 a ψ) U := by
  intro z0 hz0
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hψ.isOpen z0 hz0
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by positivity, by ring⟩
  have h2U : ball z0 (2 * r) ⊆ U :=
    (ball_subset_ball (by linarith : 2 * r ≤ ε)).trans hεU
  have hψ2 : S.Param ψ (ball z0 (2 * r)) := hψ.mono isOpen_ball h2U
  have hO : IsOpen (ψ '' ball z0 (2 * r)) := hψ2.isOpen_image
  have hKc : IsCompact (ψ '' closedBall z0 r) :=
    (isCompact_closedBall z0 r).image_of_continuousOn
      (hψ.cont.mono ((closedBall_subset_ball (by linarith)).trans h2U))
  have hKO : ψ '' closedBall z0 r ⊆ ψ '' ball z0 (2 * r) :=
    image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨χ, hχs, -, hχ1, hχO⟩ := Surf.exists_bump hKc.isClosed hO hKO
  classical
  let β0 : S.C → ℂ := fun P => if P ∈ ψ '' ball z0 (2 * r) then
    (conj (S.jac ψ (Function.invFunOn ψ (ball z0 (2 * r)) P)))⁻¹ else 0
  have hβ0 : ∀ z ∈ ball z0 (2 * r), β0 (ψ z) = (conj (S.jac ψ z))⁻¹ := by
    intro z hz
    simp only [β0, mem_image_of_mem ψ hz, ↓reduceIte, hψ2.inj.leftInvOn_invFunOn hz]
  have hpull0 : ∀ z ∈ ball z0 (2 * r), S.pull 0 1 β0 ψ z = 1 := by
    intro z hz
    simp only [Surf.pull, hβ0 z hz, zpow_zero, zpow_one, mul_one]
    exact inv_mul_cancel₀ ((map_ne_zero _).2 (hψ2.jac_ne hz))
  let β : S.C → ℂ := fun P => (χ P : ℂ) * β0 P
  have hβs : S.IsSmoothEverywhere 0 1 β := by
    intro P
    by_cases hP : P ∈ ψ '' ball z0 (2 * r)
    · obtain ⟨z, hz, rfl⟩ := hP
      have h0 : S.SmoothAt 0 1 β0 (ψ z) := by
        rw [hψ2.smoothAt_iff hz]
        filter_upwards [isOpen_ball.mem_nhds hz] with u hu
        have e : S.pull 0 1 β0 ψ =ᶠ[𝓝 u] fun _ => (1 : ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds hu] with v hv
          exact hpull0 v hv
        exact contDiffAt_const.congr_of_eventuallyEq e
      exact (hχs (ψ z)).fun_mul h0
    · have hPt : P ∉ tsupport χ := fun h' => hP (hχO h')
      have hz : χ =ᶠ[𝓝 P] 0 := notMem_tsupport_iff_eventuallyEq.1 hPt
      refine (Surf.SmoothAt.zero (S := S) (P := P) (p := 0) (q := 1)).congr ?_
      filter_upwards [hz] with Q hQ
      simp [β, hQ]
  have hI := h β hβs
  have hV : ball z0 r ⊆ U := (ball_subset_ball (by linarith)).trans h2U
  have hInt : IntegrableOn (S.pull 1 1 (fun P => a P * β P) ψ) (ball z0 r) :=
    (hψ.integrableOn_iff measurableSet_ball hV _).1 (Integrable.integrableOn hI)
  refine ⟨ball z0 r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z0 hr),
    hInt.congr_fun ?_ measurableSet_ball⟩
  intro z hz
  have hz2 : z ∈ ball z0 (2 * r) := ball_subset_ball (by linarith) hz
  have hχz : χ (ψ z) = 1 :=
    hχ1.self_of_nhdsSet (ψ z) (mem_image_of_mem ψ (ball_subset_closedBall hz))
  have hj : conj (S.jac ψ z) ≠ 0 := (map_ne_zero _).2 (hψ2.jac_ne hz2)
  simp only [Surf.pull, β, hχz, hβ0 z hz2, zpow_one, zpow_zero, mul_one, Complex.ofReal_one,
    one_mul]
  field_simp

end AbcNumberFields.Torelli.Abel.LocallyIntegrable
