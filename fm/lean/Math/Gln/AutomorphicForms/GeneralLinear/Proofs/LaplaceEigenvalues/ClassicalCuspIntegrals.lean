import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.ClassicalCuspIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassicalCuspIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues GeneralLinearForms.Proofs₂.ClassicalCuspIntegral

variable {n i : ℕ}

theorem exM (hB : AdeleComponentProperties ℚ) (N : ℕ) (hN : N ≠ 0) : ∃ M : (Ad ℚ)ˣ, ∀ v, pv v M.val = N := by
  refine ⟨Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom (Units.mk0 (N : ℚ) (Nat.cast_ne_zero.2 hN)), fun v => ?_⟩
  have := (hB.alg (N : ℚ)).2.1 v
  simpa using this

theorem fin' [AdeleTopologyProperties ℚ] (hI : TwistsAndSmoothing.RealBoxMeanFormula) (N : ℕ) (hN : N ≠ 0)
    (b₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) (hb : ∀ b, b = b₀) (h : (Blk n i → ℝ) → ℂ)
    (F : (Blk n i → Ad ℚ) → ℂ) (hc : Continuous F) (hp : Per F)
    (hv : ∀ x z : Blk n i → Ad ℚ, (∀ j, pinf (z j) = 0 ∧ IsIntegralAdele₂ (z j)) → F (x + N • z) = F x) (h0 : avg F = 0)
    (ht : ∀ t : Blk n i → Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ) → ℝ, F (fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) = h (fun p => t p b₀)) :
    ∫ x in Set.Icc (0 : Blk n i → ℝ) fun _ => (N : ℝ), h x = 0 := by
  have h1 := hI ℚ (Blk n i) F N hN hc hp hv
  simp only [ht] at h1
  rw [cv b₀ hb h N, h0, mul_zero] at h1
  exact h1

theorem main : ConverseTheoremPreliminaries.St_base → TwistsAndSmoothing.RealBoxMeanFormula → ClassicalMaassForms.St_q0 → ClassicalMaassForms.RationalIntegralBasisUnipotent → ClassicalFunctionCuspidality := by
  intro hb hI hq hp _ n τ e F M y N hN hc hCu hlev hy hCj σ i hi hi' g
  obtain ⟨s, b₀, hs, hb0, hu⟩ := hp τ e
  have hB := hb.bas ℚ
  have hC := hb.cmp ℚ n
  obtain ⟨M', hM'⟩ := exM hB N hN
  obtain ⟨κ, hκd⟩ : ∃ κ : G ℚ n, κ = (specialLinearIntToAdelic σ)⁻¹ * infinitePlaceEmbedding _ e (integralToRealGL σ) := ⟨_, rfl⟩
  have hκ : gr τ κ = 1 := by rw [hκd, map_mul, map_inv, realComponent_integral_matrix hq τ e, ((hq n τ e).1 _).1, inv_mul_cancel]
  have hcom : ∀ x, Commute κ (infinitePlaceEmbedding _ e x) := fun x => (hq n τ e).2.2.2.2.1 κ x hκ
  obtain ⟨g', hg'⟩ : ∃ g' : G ℚ n, g' = κ * infinitePlaceEmbedding _ e g * y := ⟨_, rfl⟩
  have hinv : ∀ γ : GL (Fin n) ℚ, ∀ x, F (rat γ * x) = F x := fun γ x => hCu.1 γ x fun a b h => absurd a.2 (not_lt.2 h)
  have c1 : Continuous fun z : Blk n i → Ad ℚ => F (uni z * g') := hc.comp (BlockUnipotentElements.cont_uni.mul continuous_const)
  have c2 : Per fun z : Blk n i → Ad ℚ => F (uni z * g') := by
    intro ξ x
    show F (uni (ra ξ + x) * g') = F (uni x * g')
    rw [BlockUnipotentElements.uni_add, show uni (ra ξ) = rat (uni ξ) from BlockUnipotentElements.uni_rat ξ, mul_assoc]
    exact hinv _ _
  have c0 : avg (fun z : Blk n i → Ad ℚ => F (uni z * g')) = 0 := hCu.2 i hi hi' g'
  have c3 : ∀ x z : Blk n i → Ad ℚ, (∀ j, pinf (z j) = 0 ∧ IsIntegralAdele₂ (z j)) → F (uni (x + N • z) * g') = F (uni x * g') := by
    intro x z hz
    have hn := near_conj_blockUnipotent_smul hB hC N M' hM' σ z hz
    obtain ⟨w, hw⟩ : ∃ w : G ℚ n, w = specialLinearIntToAdelic σ * uni (N • z) * (specialLinearIntToAdelic σ)⁻¹ := ⟨_, rfl⟩
    rw [← hw] at hn
    have hw1 : glInfiniteComponent w = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hn.1))
    have hwr : gr τ w = 1 := ((hq n τ e).2.2.2.1 w).2 hw1
    have hwc : ∀ x, Commute w (infinitePlaceEmbedding _ e x) := fun x => (hq n τ e).2.2.2.2.1 w x hwr
    have hN' : Near Set.univ 0 M (y⁻¹ * w * y) := hCj w hw1 fun v => by
      have := hn.2.2 v
      rwa [hM' v] at this
    have h3 : infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g * w = w * (infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g) := by
      rw [← map_mul]; exact ((hwc _).eq).symm
    have e2 : uni (N • z) * (κ * infinitePlaceEmbedding _ e g) = κ * infinitePlaceEmbedding _ e g * w := by
      rw [hκd]
      calc uni (N • z) * ((specialLinearIntToAdelic σ)⁻¹ * infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g)
          = (specialLinearIntToAdelic σ)⁻¹ * (specialLinearIntToAdelic σ * uni (N • z) * (specialLinearIntToAdelic σ)⁻¹ * (infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g)) := by group
        _ = (specialLinearIntToAdelic σ)⁻¹ * (infinitePlaceEmbedding _ e (integralToRealGL σ) * infinitePlaceEmbedding _ e g * w) := by rw [h3, hw]
        _ = _ := by group
    have e1 : uni (x + N • z) * g' = uni x * g' * (y⁻¹ * w * y) := by
      rw [BlockUnipotentElements.uni_add, hg']
      calc uni x * uni (N • z) * (κ * infinitePlaceEmbedding _ e g * y) = uni x * (uni (N • z) * (κ * infinitePlaceEmbedding _ e g)) * y := by group
        _ = uni x * (κ * infinitePlaceEmbedding _ e g * w) * y := by rw [e2]
        _ = _ := by group
    rw [e1]
    exact hlev _ _ hN'
  have val : ∀ x : Blk n i → ℝ, F (infinitePlaceEmbedding _ e (uni x) * g') = F (infinitePlaceEmbedding _ e (integralToRealGL σ * uni x * g) * y) := by
    intro x
    have e3 : infinitePlaceEmbedding _ e (uni x) * g' = rat (SpecialLinearGroup.mapGL ℚ σ)⁻¹ * (infinitePlaceEmbedding _ e (integralToRealGL σ * uni x * g) * y) := by
      rw [hg', map_mul, map_mul, map_inv]
      calc infinitePlaceEmbedding _ e (uni x) * (κ * infinitePlaceEmbedding _ e g * y) = (infinitePlaceEmbedding _ e (uni x) * κ) * infinitePlaceEmbedding _ e g * y := by group
        _ = (κ * infinitePlaceEmbedding _ e (uni x)) * infinitePlaceEmbedding _ e g * y := by rw [(hcom _).eq]
        _ = _ := by rw [hκd]; group
    rw [e3]
    exact hinv _ _
  rcases hs with rfl | rfl
  · refine fin' hI N hN b₀ hb0 (fun x => F (infinitePlaceEmbedding _ e (integralToRealGL σ * uni x * g) * y)) _ c1 c2 c3 c0 fun t => ?_
    show F (uni _ * g') = _
    rw [hu n i t, val]
    simp only [one_mul]
  · refine fin' hI N hN b₀ hb0 (fun x => F (infinitePlaceEmbedding _ e (integralToRealGL σ * uni x * g) * y)) (fun z => F (uni (-z) * g')) (c1.comp continuous_neg) ?_ ?_ ?_ fun t => ?_
    · intro ξ x
      have h5 : F (uni (ra (-ξ) + -x) * g') = F (uni (-x) * g') := c2 (-ξ) (-x)
      show F (uni (-(ra ξ + x)) * g') = F (uni (-x) * g')
      rw [← h5]
      congr 3
      ext p; simp [ra, add_comm]
    · intro x z hz
      have := c3 (-x) (-z) fun j => ⟨by simp [(hz j).1], fun v => by simpa using (hz j).2 v⟩
      show F (uni (-(x + N • z)) * g') = F (uni (-x) * g')
      rw [← this, smul_neg, neg_add]
    · rw [← c0]
      exact avg_neg (hb.avg ℚ (Blk n i)) _ c1 c2
    · have e1 : (-fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) = fun p => (infiniteInclusion (TwistsAndSmoothing.pt ((-t) p)) : Ad ℚ) := by
        ext p : 1
        simp [TwistsAndSmoothing.pt, map_neg]
      show F (uni (-fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p))) * g') = _
      rw [e1, hu n i (-t), val]
      simp

end GeneralLinearForms.Proofs₂.ClassicalCuspIntegrals
