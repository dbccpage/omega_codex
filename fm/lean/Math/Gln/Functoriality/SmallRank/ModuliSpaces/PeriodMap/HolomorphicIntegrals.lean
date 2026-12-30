import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.SeveralComplexVariables.HolomorphicIsSmooth
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.CentralDegrees
section
open Metric Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSmoothness
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem hol_contDiffOn {f : V → F} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  have : FiniteDimensional ℂ (Fin (Module.finrank ℂ V) → ℂ) := inferInstance
  let φ : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU' : IsOpen (φ.symm ⁻¹' U) := hU.preimage φ.symm.continuous
  have h1 : DifferentiableOn ℂ (f ∘ φ.symm) (φ.symm ⁻¹' U) :=
    hf.comp φ.symm.differentiable.differentiableOn (fun _ h => h)
  have h2 := Complex.contDiffOn_infty_of_differentiableOn_pi hU' h1
  have h3 : ContDiffOn ℂ ∞ ((f ∘ φ.symm) ∘ φ) (φ ⁻¹' (φ.symm ⁻¹' U)) :=
    h2.comp φ.contDiff.contDiffOn (fun _ h => h)
  refine (h3.congr fun x _ => by simp).mono fun x hx => ?_
  simpa using hx

theorem line_zero {f : V → F} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : f =ᶠ[𝓝 0] 0)
    {u : V} (hu : u ∈ ball (0 : V) R) : f u = 0 := by
  let c : ℂ → V := fun t => t • u
  have hc : Continuous c := by fun_prop
  have hcd : Differentiable ℂ c := by fun_prop
  by_cases hu0 : u = 0
  · subst hu0; exact h0.self_of_nhds
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have huR : ‖u‖ < R := by simpa using hu
  let S : Set ℂ := ball 0 (R / ‖u‖)
  have hS : IsOpen S := isOpen_ball
  have hSc : ∀ t ∈ S, c t ∈ ball (0 : V) R := fun t ht => by
    have h1 : ‖t‖ < R / ‖u‖ := by simpa [S] using ht
    have h2 : ‖t‖ * ‖u‖ < R := (lt_div_iff₀ hn).1 h1
    simpa [c, norm_smul] using h2
  have hd : DifferentiableOn ℂ (f ∘ c) S := hf.comp hcd.differentiableOn hSc
  have han : AnalyticOnNhd ℂ (f ∘ c) S := hd.analyticOnNhd hS
  have h1S : (1 : ℂ) ∈ S := by
    have : 1 < R / ‖u‖ := (one_lt_div hn).2 huR
    simpa [S] using this
  have h0S : (0 : ℂ) ∈ S := mem_ball_self (lt_trans one_pos ((one_lt_div hn).2 huR))
  have hz : (f ∘ c) =ᶠ[𝓝 0] 0 := by
    have : Tendsto c (𝓝 0) (𝓝 0) := by
      have := hc.tendsto 0
      simpa [c] using this
    exact this.eventually h0
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected h0S hz h1S
  simpa [c] using this

variable {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [CompleteSpace G]

theorem diff_integral {H : P × ℂ → G} {D : Set (P × ℂ)} (hD : IsOpen D) (hH : DifferentiableOn ℂ H D)
    {W : Set P} (hW : IsOpen W) (hWD : ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, (q, (t : ℂ)) ∈ D) :
    DifferentiableOn ℂ (fun q => ∫ t in (0 : ℝ)..1, H (q, (t : ℂ))) W := by
  intro q₀ hq₀
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hq₀)
  have hC : ContDiffOn ℂ ∞ H D := hol_contDiffOn hD hH
  have hfd : ContinuousOn (fderiv ℂ H) D := hC.continuousOn_fderiv_of_isOpen hD (by simp)
  let K : Set (P × ℂ) := closedBall q₀ ε ×ˢ ((fun t : ℝ => (t : ℂ)) '' Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_closedBall q₀ ε).prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hKD : K ⊆ D := by
    rintro ⟨q, _⟩ ⟨h1, t, ht, rfl⟩
    exact hWD q (hb h1) t ht
  obtain ⟨C, hCb⟩ := hK.exists_bound_of_continuousOn (hfd.mono hKD)
  let J : P →L[ℂ] P × ℂ := ContinuousLinearMap.inl ℂ P ℂ
  let F' : P → ℝ → P →L[ℂ] G := fun x t => (fderiv ℂ H (x, (t : ℂ))).comp J
  have hcont : ∀ x ∈ W, ContinuousOn (fun t : ℝ => H (x, (t : ℂ))) (Icc 0 1) := fun x hx =>
    hH.continuousOn.comp (by fun_prop) fun t ht => hWD x hx t ht
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hmeasS : MeasurableSet (Ι (0 : ℝ) 1) := measurableSet_uIoc
  have hdiff : ∀ x ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun x => H (x, (t : ℂ))) (F' x t) x :=
    fun x hx t ht => by
      have h1 : HasFDerivAt H (fderiv ℂ H (x, (t : ℂ))) (x, (t : ℂ)) :=
        (hH.differentiableAt (hD.mem_nhds (hWD x hx t ht))).hasFDerivAt
      exact h1.comp x (hasFDerivAt_prodMk_left x (t : ℂ))
  have := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := volume)
    (a := (0 : ℝ)) (b := 1) (F := fun x t => H (x, (t : ℂ))) (F' := F') (x₀ := q₀)
    (bound := fun _ => C * ‖J‖) (s := ball q₀ ε) (ball_mem_nhds q₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
  · exact this.differentiableAt.differentiableWithinAt
  · filter_upwards [hW.mem_nhds hq₀] with x hx
    exact ((hcont x hx).mono hsub).aestronglyMeasurable hmeasS
  · exact (hcont q₀ hq₀).intervalIntegrable_of_Icc zero_le_one
  · have : ContinuousOn (F' q₀) (Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => fderiv ℂ H (q₀, (t : ℂ))) (Icc 0 1) :=
        hfd.comp (by fun_prop) fun t ht => hWD q₀ hq₀ t ht
      exact h1.clm_comp continuousOn_const
    exact (this.mono hsub).aestronglyMeasurable hmeasS
  · refine Eventually.of_forall fun t ht x hx => ?_
    have hm : (x, (t : ℂ)) ∈ K := ⟨ball_subset_closedBall hx, t, hsub ht, rfl⟩
    calc ‖F' x t‖ ≤ ‖fderiv ℂ H (x, (t : ℂ))‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ‖J‖ := by gcongr; exact hCb _ hm
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht x hx => hdiff x (hb (ball_subset_closedBall hx)) t (hsub ht)
end UnitarySimilitudeShimura.HolomorphicSmoothness
end
end
section
open Metric Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSmoothness
variable {n g : ℕ}
variable (Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ)

def UncurriedGroupLaw : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) → (Fin g → ℂ) := fun p => Gm p.1 p.2.1 p.2.2
def J3 : (Fin g → ℂ) →L[ℂ] (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) :=
  (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ((Fin g → ℂ) × (Fin g → ℂ))).comp (ContinuousLinearMap.inr ℂ (Fin g → ℂ) (Fin g → ℂ))
def GroupLawDerivAtOrigin (q : (Fin n → ℂ) × (Fin g → ℂ)) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) :=
  ContinuousLinearMap.comp (fderiv ℂ (UncurriedGroupLaw Gm) ((q.1, q.2, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ))) J3
def GroupLawDerivInverse (q : (Fin n → ℂ) × (Fin g → ℂ)) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := Ring.inverse (GroupLawDerivAtOrigin Gm q)
def RayIntegralLogarithm (q : (Fin n → ℂ) × (Fin g → ℂ)) : (Fin g → ℂ) := ∫ t in (0 : ℝ)..1, GroupLawDerivInverse Gm (q.1, (t : ℂ) • q.2) q.2

variable {Gm} {r ρ : ℝ}
abbrev D3 (r ρ : ℝ) : Set ((Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) := ball 0 r ×ˢ (ball 0 ρ ×ˢ ball 0 ρ)
abbrev D2 (r ρ : ℝ) : Set ((Fin n → ℂ) × (Fin g → ℂ)) := ball 0 r ×ˢ ball 0 ρ

theorem isOpen_tripleDomain : IsOpen (D3 (n := n) (g := g) r ρ) := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
theorem isOpen_D2 : IsOpen (D2 (n := n) (g := g) r ρ) := isOpen_ball.prod isOpen_ball

theorem hasFDerivAt_Gm_Ah (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ) {q : (Fin n → ℂ) × (Fin g → ℂ)} (hq : q ∈ D2 r ρ) :
    HasFDerivAt (Gm q.1 q.2) (GroupLawDerivAtOrigin Gm q) 0 := by
  have hm : (q.1, q.2, (0 : (Fin g → ℂ))) ∈ D3 (n := n) (g := g) r ρ := ⟨hq.1, hq.2, mem_ball_self hρ⟩
  have h1 := (hN.differentiableAt (isOpen_tripleDomain.mem_nhds hm)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : (Fin g → ℂ) => ((q.1, q.2, w) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ))) (J3 (n := n) (g := g)) 0 := by
    have := (J3 (n := n) (g := g)).hasFDerivAt (x := (0 : (Fin g → ℂ)))
    have h3 := this.const_add ((q.1, q.2, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ))
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [J3]
  exact h1.comp (0 : (Fin g → ℂ)) h2

theorem differentiableOn_Ah (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ) :
    DifferentiableOn ℂ (GroupLawDerivAtOrigin Gm) (D2 r ρ) := by
  have hC : ContDiffOn ℂ ∞ (UncurriedGroupLaw Gm) (D3 r ρ) := hol_contDiffOn isOpen_tripleDomain hN
  have h1 : ContDiffOn ℂ 1 (fderiv ℂ (UncurriedGroupLaw Gm)) (D3 r ρ) :=
    hC.fderiv_of_isOpen isOpen_tripleDomain (WithTop.coe_le_coe.2 le_top)
  have h2 : DifferentiableOn ℂ (fderiv ℂ (UncurriedGroupLaw Gm)) (D3 r ρ) := h1.differentiableOn (by simp)
  have h3 : DifferentiableOn ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => fderiv ℂ (UncurriedGroupLaw Gm) (q.1, q.2, (0 : (Fin g → ℂ)))) (D2 r ρ) :=
    h2.comp (by fun_prop) fun q hq => ⟨hq.1, hq.2, mem_ball_self hρ⟩
  exact h3.clm_comp (differentiableOn_const _)

theorem Ah_zero_eq_one (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ)
    (h0 : ∀ z ∈ ball (0 : (Fin n → ℂ)) r, ∀ w ∈ ball (0 : (Fin g → ℂ)) ρ, Gm z 0 w = w) {z : (Fin n → ℂ)} (hz : z ∈ ball (0 : (Fin n → ℂ)) r) :
    GroupLawDerivAtOrigin Gm (z, (0 : (Fin g → ℂ))) = 1 := by
  have h1 := hasFDerivAt_Gm_Ah hN hρ (q := (z, (0 : (Fin g → ℂ)))) ⟨hz, mem_ball_self hρ⟩
  have h2 : HasFDerivAt (Gm z 0) (1 : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
    refine (hasFDerivAt_id (𝕜 := ℂ) (0 : (Fin g → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : (Fin g → ℂ)) hρ] with w hw using h0 z hz w hw
  exact h1.unique h2

theorem exists_unit (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hr : 0 < r) (hρ : 0 < ρ)
    (h0 : ∀ z ∈ ball (0 : (Fin n → ℂ)) r, ∀ w ∈ ball (0 : (Fin g → ℂ)) ρ, Gm z 0 w = w) :
    ∃ r₀ ρ₀, 0 < r₀ ∧ 0 < ρ₀ ∧ r₀ ≤ r ∧ ρ₀ ≤ ρ ∧ ∀ q ∈ D2 (n := n) (g := g) r₀ ρ₀, IsUnit (GroupLawDerivAtOrigin Gm q) := by
  have hc : ContinuousAt (GroupLawDerivAtOrigin Gm) ((0, 0) : (Fin n → ℂ) × (Fin g → ℂ)) :=
    ((differentiableOn_Ah hN hρ).differentiableAt (isOpen_D2.mem_nhds
      ⟨mem_ball_self hr, mem_ball_self hρ⟩)).continuousAt
  have h1 : GroupLawDerivAtOrigin Gm ((0, 0) : (Fin n → ℂ) × (Fin g → ℂ)) = 1 := Ah_zero_eq_one hN hρ h0 (mem_ball_self hr)
  have h2 : ∀ᶠ q in 𝓝 ((0, 0) : (Fin n → ℂ) × (Fin g → ℂ)), IsUnit (GroupLawDerivAtOrigin Gm q) := by
    refine hc.eventually ?_
    rw [h1]
    exact (Units.isOpen (R := (Fin g → ℂ) →L[ℂ] (Fin g → ℂ))).mem_nhds ⟨1, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min r ε, min ρ ε, lt_min hr hε, lt_min hρ hε, min_le_left _ _, min_le_left _ _, fun q hq => ?_⟩
  refine hb q ?_
  rw [← ball_prod_same]
  exact ⟨ball_subset_ball (min_le_right _ _) hq.1, ball_subset_ball (min_le_right _ _) hq.2⟩

section log
variable {r₀ ρ₀ : ℝ}

theorem differentiableOn_Om (hr : r₀ ≤ r) (hρ' : ρ₀ ≤ ρ) (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ)
    (hu : ∀ q ∈ D2 (n := n) (g := g) r₀ ρ₀, IsUnit (GroupLawDerivAtOrigin Gm q)) :
    DifferentiableOn ℂ (GroupLawDerivInverse Gm) (D2 r₀ ρ₀) := fun q hq => by
  have h1 : DifferentiableAt ℂ (GroupLawDerivAtOrigin Gm) q := (differentiableOn_Ah hN hρ).differentiableAt (isOpen_D2.mem_nhds
    ⟨ball_subset_ball hr hq.1, ball_subset_ball hρ' hq.2⟩)
  exact ((differentiableAt_inverse (hu q hq)).comp q h1).differentiableWithinAt

theorem smul_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : (Fin g → ℂ)} (hv : v ∈ ball (0 : (Fin g → ℂ)) ρ₀) :
    (t : ℂ) • v ∈ ball (0 : (Fin g → ℂ)) ρ₀ := by
  have h1 : ‖v‖ < ρ₀ := by simpa using hv
  have h2 : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  simp only [mem_ball_zero_iff, norm_smul]
  calc ‖(t : ℂ)‖ * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
    _ < ρ₀ := by simpa using h1

theorem differentiableOn_groupLawLogarithm (hOm : DifferentiableOn ℂ (GroupLawDerivInverse Gm) (D2 r₀ ρ₀)) : DifferentiableOn ℂ (RayIntegralLogarithm Gm) (D2 r₀ ρ₀) := by
  let H : ((Fin n → ℂ) × (Fin g → ℂ)) × ℂ → (Fin g → ℂ) := fun p => GroupLawDerivInverse Gm (p.1.1, p.2 • p.1.2) p.1.2
  let D : Set (((Fin n → ℂ) × (Fin g → ℂ)) × ℂ) := {p | p.1.1 ∈ ball (0 : (Fin n → ℂ)) r₀ ∧ p.1.2 ∈ ball (0 : (Fin g → ℂ)) ρ₀ ∧ p.2 • p.1.2 ∈ ball (0 : (Fin g → ℂ)) ρ₀}
  have hD : IsOpen D := by
    refine (isOpen_ball.preimage (by fun_prop)).inter ((isOpen_ball.preimage (by fun_prop)).inter
      (isOpen_ball.preimage (by fun_prop)))
  have hH : DifferentiableOn ℂ H D := by
    have h1 : DifferentiableOn ℂ (fun p : ((Fin n → ℂ) × (Fin g → ℂ)) × ℂ => GroupLawDerivInverse Gm (p.1.1, p.2 • p.1.2)) D :=
      hOm.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2.2⟩
    exact h1.clm_apply (by fun_prop)
  exact diff_integral (H := H) hD hH (isOpen_D2) fun q hq t ht => ⟨hq.1, hq.2, smul_mem ht hq.2⟩
end log
end UnitarySimilitudeShimura.HolomorphicSmoothness
end
end
section
open Metric Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSmoothness
variable {n g : ℕ}
variable {Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ}

structure IsFib (Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ) (ρ : ℝ) (z : Fin n → ℂ)
    (δ : ℝ) (Ez : (Fin g → ℂ) → Fin g → ℂ) : Prop where
  pos : 0 < δ
  diff : DifferentiableOn ℂ Ez (ball 0 δ)
  zero : Ez 0 = 0
  der : HasFDerivAt Ez (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0
  mem : ∀ w ∈ ball (0 : Fin g → ℂ) δ, Ez w ∈ ball (0 : Fin g → ℂ) ρ
  hom : ∀ w w', w ∈ ball (0 : Fin g → ℂ) δ → w' ∈ ball (0 : Fin g → ℂ) δ →
    w + w' ∈ ball (0 : Fin g → ℂ) δ → Ez (w + w') = Gm z (Ez w) (Ez w')

variable {r ρ r₀ ρ₀ δ : ℝ} {z : Fin n → ℂ} {Ez : (Fin g → ℂ) → Fin g → ℂ}

theorem fib_der (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ) (hz : z ∈ ball (0 : (Fin n → ℂ)) r)
    (H : IsFib Gm ρ z δ Ez) {w : (Fin g → ℂ)} (hw : w ∈ ball (0 : (Fin g → ℂ)) δ) :
    HasFDerivAt Ez (GroupLawDerivAtOrigin Gm (z, Ez w)) w := by
  have hA := hasFDerivAt_Gm_Ah hN hρ (q := (z, Ez w)) ⟨hz, H.mem w hw⟩
  have h0 : HasFDerivAt (Gm z (Ez w)) (GroupLawDerivAtOrigin Gm (z, Ez w)) (Ez 0) := by rw [H.zero]; exact hA
  have h1 := h0.comp (0 : (Fin g → ℂ)) H.der
  have h2 : HasFDerivAt (fun h => Ez (w + h)) (GroupLawDerivAtOrigin Gm (z, Ez w)) 0 := by
    refine (h1.congr_fderiv (by ext; simp)).congr_of_eventuallyEq ?_
    have hc : Tendsto (fun h : (Fin g → ℂ) => w + h) (𝓝 0) (𝓝 w) := by
      have : Continuous (fun h : (Fin g → ℂ) => w + h) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ball_mem_nhds (0 : (Fin g → ℂ)) H.pos, hc.eventually (isOpen_ball.mem_nhds hw)] with h h1 h2
    exact H.hom w h hw h1 h2
  have h3 : HasFDerivAt (fun x : (Fin g → ℂ) => x - w) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) w :=
    (hasFDerivAt_id w).sub_const w
  have h2' : HasFDerivAt (fun h => Ez (w + h)) (GroupLawDerivAtOrigin Gm (z, Ez w)) ((fun x : (Fin g → ℂ) => x - w) w) := by
    simpa using h2
  have h4 := HasFDerivAt.comp (g := fun h => Ez (w + h)) (f := fun x : (Fin g → ℂ) => x - w) w h2' h3
  refine (h4.congr_fderiv (by ext; simp)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp

theorem fib_log (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hρ : 0 < ρ)
    (h0 : ∀ z ∈ ball (0 : (Fin n → ℂ)) r, ∀ w ∈ ball (0 : (Fin g → ℂ)) ρ, Gm z 0 w = w)
    (hr : r₀ ≤ r) (hρ' : ρ₀ ≤ ρ) (hρ₀ : 0 < ρ₀)
    (hu : ∀ q ∈ D2 (n := n) (g := g) r₀ ρ₀, IsUnit (GroupLawDerivAtOrigin Gm q))
    (hz : z ∈ ball (0 : (Fin n → ℂ)) r₀) (H : IsFib Gm ρ z δ Ez) :
    (∀ᶠ w in 𝓝 (0 : (Fin g → ℂ)), RayIntegralLogarithm Gm (z, Ez w) = w) ∧
      HasFDerivAt (fun v => RayIntegralLogarithm Gm (z, v)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 := by
  have hzr := ball_subset_ball hr hz
  have hC : ContDiffAt ℂ 1 Ez 0 :=
    ((hol_contDiffOn isOpen_ball H.diff).contDiffAt (ball_mem_nhds 0 H.pos)).of_le
      (by exact_mod_cast le_top)
  have hE : HasFDerivAt Ez ((ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := H.der
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph Ez hE h10
  have hs : (0 : (Fin g → ℂ)) ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hE h10
  have ht : (0 : (Fin g → ℂ)) ∈ e.target := by
    have := hC.image_mem_toOpenPartialHomeomorph_target hE h10
    rwa [H.zero] at this
  have heq : ∀ x, e x = Ez x := fun _ => rfl
  have hL0 : e.symm 0 = 0 := by
    have := e.left_inv hs
    rwa [heq, H.zero] at this
  have hOm := differentiableOn_Om (Gm := Gm) hr hρ' hN hρ hu
  have hev : ∀ᶠ v in 𝓝 (0 : (Fin g → ℂ)), v ∈ e.target ∧ e.symm v ∈ ball (0 : (Fin g → ℂ)) δ ∧ v ∈ ball (0 : (Fin g → ℂ)) ρ₀ := by
    refine (e.open_target.eventually_mem ht).and (Eventually.and ?_ (ball_mem_nhds _ hρ₀))
    refine (e.continuousAt_symm ht).eventually ?_
    rw [hL0]
    exact ball_mem_nhds _ H.pos
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hLd : ∀ v ∈ ball (0 : (Fin g → ℂ)) η, HasFDerivAt e.symm (GroupLawDerivInverse Gm (z, v)) v := fun v hv => by
    obtain ⟨hvt, hvL, hvρ⟩ := hb v hv
    have hEL : Ez (e.symm v) = v := e.right_inv hvt
    have hf := fib_der hN hρ hzr H hvL
    rw [hEL] at hf
    obtain ⟨u, hu2⟩ := hu (z, v) ⟨hz, hvρ⟩
    let f' : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) := ContinuousLinearEquiv.unitsEquiv ℂ (Fin g → ℂ) u
    have hcoe : (f' : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) = GroupLawDerivAtOrigin Gm (z, v) := by
      rw [← hu2]; ext x; rfl
    rw [← hcoe] at hf
    have h1 := HasFDerivAt.of_local_left_inverse (e.continuousAt_symm hvt) hf
      ((e.open_target.eventually_mem hvt).mono fun y hy => e.right_inv hy)
    refine h1.congr_fderiv ?_
    have : GroupLawDerivInverse Gm (z, v) = ((u⁻¹ : ((Fin g → ℂ) →L[ℂ] (Fin g → ℂ))ˣ) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) := by
      rw [GroupLawDerivInverse, ← hu2, Ring.inverse_unit]
    rw [this]
    ext1 x
    apply f'.injective
    change f' (f'.symm x) = (u : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) (((u⁻¹ : ((Fin g → ℂ) →L[ℂ] (Fin g → ℂ))ˣ) : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) x)
    rw [ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearMap.mul_apply, Units.mul_inv]
    rfl
  have hint : ∀ v ∈ ball (0 : (Fin g → ℂ)) η, RayIntegralLogarithm Gm (z, v) = e.symm v := fun v hv => by
    have hvρ := (hb v hv).2.2
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => e.symm ((t : ℂ) • v)) (GroupLawDerivInverse Gm (z, (t : ℂ) • v) v) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := (hLd _ (smul_mem ht hv)).restrictScalars ℝ
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • v) v t := by
        have := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const v
        simpa using this
      exact h1.comp_hasDerivAt t h2
    have hcont : ContinuousOn (fun t : ℝ => GroupLawDerivInverse Gm (z, (t : ℂ) • v) v) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have h1 : ContinuousOn (fun t : ℝ => GroupLawDerivInverse Gm (z, (t : ℂ) • v)) (Icc 0 1) :=
        hOm.continuousOn.comp (by fun_prop) fun t ht => ⟨hz, smul_mem ht hvρ⟩
      exact h1.clm_apply continuousOn_const
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, hL0, sub_zero] at this
    exact this
  constructor
  · have hcEz : ContinuousAt Ez 0 := H.der.continuousAt
    have h1 : ∀ᶠ w in 𝓝 (0 : (Fin g → ℂ)), Ez w ∈ ball (0 : (Fin g → ℂ)) η := by
      refine hcEz.eventually ?_
      rw [H.zero]
      exact ball_mem_nhds _ hη
    filter_upwards [e.open_source.eventually_mem hs, h1] with w hw1 hw2
    rw [hint _ hw2]
    exact e.left_inv hw1
  · have h1 := hLd 0 (mem_ball_self hη)
    have h2 : GroupLawDerivInverse Gm (z, (0 : (Fin g → ℂ))) = ContinuousLinearMap.id ℂ (Fin g → ℂ) := by
      rw [GroupLawDerivInverse, Ah_zero_eq_one hN hρ h0 hzr, Ring.inverse_one]; rfl
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : (Fin g → ℂ)) hη] with v hv using hint v hv
end UnitarySimilitudeShimura.HolomorphicSmoothness
end
end
section
open Metric Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSmoothness
variable {n g : ℕ}
variable {Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ}

theorem Lg_zero_eq_zero (z : (Fin n → ℂ)) : RayIntegralLogarithm Gm (z, (0 : (Fin g → ℂ))) = 0 := by simp [RayIntegralLogarithm]

def Phi (Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ) : (Fin n → ℂ) × (Fin g → ℂ) → (Fin n → ℂ) × (Fin g → ℂ) :=
  fun p => (p.1, RayIntegralLogarithm Gm p)

theorem Phi_der {L : ((Fin n → ℂ) × (Fin g → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin g → ℂ))} (hL : HasFDerivAt (Phi Gm) L 0)
    (h1 : HasFDerivAt (fun v => RayIntegralLogarithm Gm ((0 : (Fin n → ℂ)), v)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0) :
    L = ContinuousLinearMap.id ℂ ((Fin n → ℂ) × (Fin g → ℂ)) := by
  have ha : HasFDerivAt (fun z : (Fin n → ℂ) => ((z, (0 : (Fin g → ℂ))) : (Fin n → ℂ) × (Fin g → ℂ))) (ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin g → ℂ)) 0 :=
    hasFDerivAt_prodMk_left 0 0
  have hb : HasFDerivAt (fun v : (Fin g → ℂ) => (((0 : (Fin n → ℂ)), v) : (Fin n → ℂ) × (Fin g → ℂ))) (ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin g → ℂ)) 0 :=
    hasFDerivAt_prodMk_right 0 0
  have hL' : HasFDerivAt (Phi Gm) L (((0 : (Fin n → ℂ)), (0 : (Fin g → ℂ))) : (Fin n → ℂ) × (Fin g → ℂ)) := hL
  have h2 := hL'.comp (0 : (Fin n → ℂ)) ha
  have h3 : HasFDerivAt ((Phi Gm) ∘ fun z : (Fin n → ℂ) => ((z, (0 : (Fin g → ℂ))) : (Fin n → ℂ) × (Fin g → ℂ)))
      (ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin g → ℂ)) 0 := by
    refine ha.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [Phi, Lg_zero_eq_zero]
  have h4 := h2.unique h3
  have h5 := hL'.comp (0 : (Fin g → ℂ)) hb
  have h6 : HasFDerivAt ((Phi Gm) ∘ fun v : (Fin g → ℂ) => (((0 : (Fin n → ℂ)), v) : (Fin n → ℂ) × (Fin g → ℂ)))
      (ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin g → ℂ)) 0 := by
    have := (hasFDerivAt_const (0 : (Fin n → ℂ)) (0 : (Fin g → ℂ)) (𝕜 := ℂ)).prodMk h1
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext x <;> simp
    · simp [Phi]
  have h7 := h5.unique h6
  ext1
  · rw [h4]; rfl
  · rw [h7]; rfl
end UnitarySimilitudeShimura.HolomorphicSmoothness
end
end
section
open Metric Set Filter Topology MeasureTheory
open scoped ContDiff Interval
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSmoothness
variable {n g : ℕ}
variable {Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ}

theorem exists_uniform_exp_log {r ρ : ℝ} (hN : DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r ρ)) (hr : 0 < r) (hρ : 0 < ρ)
    (h0 : ∀ z ∈ ball (0 : (Fin n → ℂ)) r, ∀ w ∈ ball (0 : (Fin g → ℂ)) ρ, Gm z 0 w = w)
    (hF : ∀ z ∈ ball (0 : (Fin n → ℂ)) r, ∃ δ Ez, IsFib Gm ρ z δ Ez) :
    ∃ (r₁ ρ₁ ρ₂ ρ₃ : ℝ) (Ex Lo : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ)), 0 < r₁ ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧ 0 < ρ₃ ∧ r₁ ≤ r ∧ ρ₁ ≤ ρ ∧
      DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Ex p.1 p.2) (D2 r₁ ρ₂) ∧
      DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Lo p.1 p.2) (D2 r₁ ρ₁) ∧
      (∀ z ∈ ball (0 : (Fin n → ℂ)) r₁, ∀ w ∈ ball (0 : (Fin g → ℂ)) ρ₂, Ex z w ∈ ball (0 : (Fin g → ℂ)) ρ₁ ∧ Lo z (Ex z w) = w) ∧
      (∀ z ∈ ball (0 : (Fin n → ℂ)) r₁, ∀ v ∈ ball (0 : (Fin g → ℂ)) ρ₃, v ∈ ball (0 : (Fin g → ℂ)) ρ₁ ∧ Lo z v ∈ ball (0 : (Fin g → ℂ)) ρ₂ ∧
        Ex z (Lo z v) = v) ∧
      (∀ z ∈ ball (0 : (Fin n → ℂ)) r₁, ∀ δ Ez, IsFib Gm ρ z δ Ez → Ex z =ᶠ[𝓝 0] Ez) ∧
      ∀ z ∈ ball (0 : (Fin n → ℂ)) r₁, ∀ w ∈ ball (0 : (Fin g → ℂ)) (ρ₂ / 2), ∀ w' ∈ ball (0 : (Fin g → ℂ)) (ρ₂ / 2),
        Ex z (w + w') = Gm z (Ex z w) (Ex z w') := by
  obtain ⟨r₀, ρ₀, hr₀, hρ₀, hrr, hρρ, hu⟩ := exists_unit hN hr hρ h0
  have hOm := differentiableOn_Om (Gm := Gm) hrr hρρ hN hρ hu
  have hLg := differentiableOn_groupLawLogarithm hOm
  have hmem0 : ((0, 0) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ D2 (n := n) (g := g) r₀ ρ₀ := ⟨mem_ball_self hr₀, mem_ball_self hρ₀⟩
  have hPd : DifferentiableOn ℂ (Phi Gm) (D2 r₀ ρ₀) :=
    differentiableOn_fst.prodMk hLg
  have hC : ContDiffAt ℂ 1 (Phi Gm) 0 :=
    ((hol_contDiffOn isOpen_D2 hPd).contDiffAt (isOpen_D2.mem_nhds hmem0)).of_le
      (by exact_mod_cast le_top)
  have hL0 : HasFDerivAt (Phi Gm) (fderiv ℂ (Phi Gm) 0) 0 :=
    (hC.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨δ₀, E₀, H₀⟩ := hF 0 (mem_ball_self hr)
  have hid := Phi_der hL0 (fib_log hN hρ h0 hrr hρρ hρ₀ hu (mem_ball_self hr₀) H₀).2
  have hE : HasFDerivAt (Phi Gm) ((ContinuousLinearEquiv.refl ℂ ((Fin n → ℂ) × (Fin g → ℂ)) : ((Fin n → ℂ) × (Fin g → ℂ)) ≃L[ℂ] ((Fin n → ℂ) × (Fin g → ℂ))) :
      ((Fin n → ℂ) × (Fin g → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin g → ℂ))) 0 := by
    rw [hid] at hL0; exact hL0
  have h10 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hC.toOpenPartialHomeomorph (Phi Gm) hE h10
  have heq : ∀ x, e x = Phi Gm x := fun _ => rfl
  have hs : (0 : (Fin n → ℂ) × (Fin g → ℂ)) ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hE h10
  have hΦ0 : Phi Gm 0 = 0 := by
    change ((0 : (Fin n → ℂ)), RayIntegralLogarithm Gm ((0 : (Fin n → ℂ)), (0 : (Fin g → ℂ)))) = 0
    rw [Lg_zero_eq_zero]; rfl
  have ht : (0 : (Fin n → ℂ) × (Fin g → ℂ)) ∈ e.target := by
    have := hC.image_mem_toOpenPartialHomeomorph_target hE h10
    rwa [hΦ0] at this
  have hd : ContDiffAt ℂ 1 e.symm 0 := by
    have := hC.to_localInverse hE h10
    rwa [hΦ0] at this
  have hsym0 : e.symm 0 = 0 := by
    have := e.left_inv hs
    rwa [heq, hΦ0] at this
  have ev1 : ∀ᶠ q in 𝓝 (0 : (Fin n → ℂ) × (Fin g → ℂ)), q ∈ e.source := e.open_source.eventually_mem hs
  obtain ⟨ε₁, hε₁, hb1⟩ := Metric.eventually_nhds_iff_ball.1 ev1
  set a₁ := min ε₁ (min r₀ ρ₀) with ha₁
  have ha₁p : 0 < a₁ := lt_min hε₁ (lt_min hr₀ hρ₀)
  have ev2 : ∀ᶠ y in 𝓝 (0 : (Fin n → ℂ) × (Fin g → ℂ)), y ∈ e.target ∧ ContDiffAt ℂ 1 e.symm y ∧
      e.symm y ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a₁ := by
    refine (e.open_target.eventually_mem ht).and ((hd.eventually (by simp)).and ?_)
    refine (e.continuousAt_symm ht).eventually ?_
    rw [hsym0]
    exact ball_mem_nhds _ ha₁p
  obtain ⟨ε₂, hε₂, hb2⟩ := Metric.eventually_nhds_iff_ball.1 ev2
  set a₂ := min ε₂ a₁ with ha₂
  have ha₂p : 0 < a₂ := lt_min hε₂ ha₁p
  have hΦc : ContinuousAt (Phi Gm) 0 := hL0.continuousAt
  have ev3 : ∀ᶠ q in 𝓝 (0 : (Fin n → ℂ) × (Fin g → ℂ)), Phi Gm q ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a₂ := by
    refine hΦc.eventually ?_
    rw [hΦ0]
    exact ball_mem_nhds _ ha₂p
  obtain ⟨ε₃, hε₃, hb3⟩ := Metric.eventually_nhds_iff_ball.1 ev3
  set a₃ := min ε₃ a₂ with ha₃
  have ha₃p : 0 < a₃ := lt_min hε₃ ha₂p
  have h32 : a₃ ≤ a₂ := min_le_right _ _
  have h21 : a₂ ≤ a₁ := min_le_right _ _
  have h1r : a₁ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have h1ρ : a₁ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsrc : ∀ q ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a₁, q ∈ e.source := fun q hq =>
    hb1 q (ball_subset_ball (min_le_left _ _) hq)
  have hpair' : ∀ (a : ℝ) (z : (Fin n → ℂ)) (w : (Fin g → ℂ)), z ∈ ball (0 : (Fin n → ℂ)) a → w ∈ ball (0 : (Fin g → ℂ)) a →
      ((z, w) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a := fun a z w hz hw => by
    have : ((z, w) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ ball ((0 : (Fin n → ℂ)), (0 : (Fin g → ℂ))) a := by
      rw [← ball_prod_same]; exact ⟨hz, hw⟩
    exact this
  have hun : ∀ (a : ℝ) (q : (Fin n → ℂ) × (Fin g → ℂ)), q ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a →
      q.1 ∈ ball (0 : (Fin n → ℂ)) a ∧ q.2 ∈ ball (0 : (Fin g → ℂ)) a := fun a q hq => by
    have h : q ∈ ball ((0 : (Fin n → ℂ)), (0 : (Fin g → ℂ))) a := hq
    rw [← ball_prod_same] at h
    exact h
  let Ex : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) := fun z w => (e.symm (z, w)).2
  have hy : ∀ z ∈ ball (0 : (Fin n → ℂ)) a₂, ∀ w ∈ ball (0 : (Fin g → ℂ)) a₂, e.symm (z, w) = (z, Ex z w) ∧
      RayIntegralLogarithm Gm (z, Ex z w) = w ∧ Ex z w ∈ ball (0 : (Fin g → ℂ)) a₁ := fun z hz w hw => by
    obtain ⟨h1, -, h3⟩ := hb2 _ (ball_subset_ball (min_le_left _ _) (hpair' _ _ _ hz hw))
    have h4 : Phi Gm (e.symm (z, w)) = (z, w) := e.right_inv h1
    have h5 : (e.symm (z, w)).1 = z := congrArg Prod.fst h4
    have h6 : e.symm (z, w) = (z, Ex z w) := Prod.ext h5 rfl
    have h7 : RayIntegralLogarithm Gm (e.symm (z, w)) = w := congrArg Prod.snd h4
    rw [h6] at h7
    refine ⟨h6, h7, ?_⟩
    have h8 := (hun _ _ h3).2
    rw [h6] at h8
    exact h8
  have hD1 : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Ex p.1 p.2) (D2 a₃ a₂) := fun p hp => by
    have hp' : p ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) ε₂ := ball_subset_ball (min_le_left _ _)
      (hpair' _ _ _ (ball_subset_ball h32 hp.1) hp.2)
    have : DifferentiableAt ℂ e.symm p := (hb2 p hp').2.1.differentiableAt (by simp)
    exact (differentiableAt_snd.comp p this).differentiableWithinAt
  have exists_place_above₆ : ∀ z ∈ ball (0 : (Fin n → ℂ)) a₃, ∀ δ Ez, IsFib Gm ρ z δ Ez → Ex z =ᶠ[𝓝 0] Ez :=
    fun z hz δ Ez H => by
      have hz1 : z ∈ ball (0 : (Fin n → ℂ)) a₁ := ball_subset_ball (h32.trans h21) hz
      have hl := (fib_log hN hρ h0 hrr hρρ hρ₀ hu (ball_subset_ball h1r hz1) H).1
      have hc : ∀ᶠ w in 𝓝 (0 : (Fin g → ℂ)), Ez w ∈ ball (0 : (Fin g → ℂ)) a₁ := by
        refine H.der.continuousAt.eventually ?_
        rw [H.zero]
        exact ball_mem_nhds _ ha₁p
      filter_upwards [hl, hc] with w h1 h2
      have h3 := e.left_inv (hsrc _ (hpair' _ _ _ hz1 h2))
      have h4 : e ((z, Ez w) : (Fin n → ℂ) × (Fin g → ℂ)) = (z, w) := by
        rw [heq]; exact Prod.ext rfl h1
      rw [h4] at h3
      exact congrArg Prod.snd h3
  refine ⟨a₃, a₁, a₂, a₃, Ex, fun z v => RayIntegralLogarithm Gm (z, v), ha₃p, ha₁p, ha₂p, ha₃p,
    ?_, ?_, hD1, ?_, ?_, ?_, exists_place_above₆, ?_⟩
  · exact (h32.trans (h21.trans h1r)).trans hrr
  · exact h1ρ.trans hρρ
  · refine hLg.mono fun p hp => ⟨ball_subset_ball (h32.trans (h21.trans h1r)) hp.1,
      ball_subset_ball h1ρ hp.2⟩
  · intro z hz w hw
    obtain ⟨-, h2, h3⟩ := hy z (ball_subset_ball h32 hz) w hw
    exact ⟨h3, h2⟩
  · intro z hz v hv
    have hq : ((z, v) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ)) a₃ := hpair' _ _ _ hz hv
    have h1 := hb3 _ (ball_subset_ball (min_le_left _ _) hq)
    have h2 : ((z, v) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ e.source := hsrc _ (ball_subset_ball (h32.trans h21) hq)
    have h3 : Phi Gm ((z, v) : (Fin n → ℂ) × (Fin g → ℂ)) = (z, RayIntegralLogarithm Gm (z, v)) := rfl
    rw [h3] at h1
    refine ⟨ball_subset_ball (h32.trans h21) hv, (hun _ _ h1).2, ?_⟩
    have h4 := e.left_inv h2
    rw [heq, h3] at h4
    exact congrArg Prod.snd h4
  · intro z hz w hw w' hw'
    have hz2 := ball_subset_ball h32 hz
    have hhalf : ball (0 : (Fin g → ℂ)) (a₂ / 2) ⊆ ball (0 : (Fin g → ℂ)) a₂ := ball_subset_ball (by linarith)
    have hExd : DifferentiableOn ℂ (Ex z) (ball 0 a₂) :=
      (hD1.comp (f := fun w : (Fin g → ℂ) => (z, w)) (by fun_prop) fun w hw => ⟨hz, hw⟩)
    let f : (Fin g → ℂ) × (Fin g → ℂ) → (Fin g → ℂ) := fun p => Ex z (p.1 + p.2) - Gm z (Ex z p.1) (Ex z p.2)
    have hadd : ∀ p ∈ ball (0 : (Fin g → ℂ) × (Fin g → ℂ)) (a₂ / 2), p.1 ∈ ball (0 : (Fin g → ℂ)) (a₂ / 2) ∧
        p.2 ∈ ball (0 : (Fin g → ℂ)) (a₂ / 2) ∧ p.1 + p.2 ∈ ball (0 : (Fin g → ℂ)) a₂ := fun p hp => by
      have hp' : p ∈ ball ((0 : (Fin g → ℂ)), (0 : (Fin g → ℂ))) (a₂ / 2) := hp
      rw [← ball_prod_same] at hp'
      refine ⟨hp'.1, hp'.2, ?_⟩
      have h1 : ‖p.1‖ < a₂ / 2 := by simpa using hp'.1
      have h2 : ‖p.2‖ < a₂ / 2 := by simpa using hp'.2
      simp only [mem_ball_zero_iff]
      linarith [norm_add_le p.1 p.2]
    have hfd : DifferentiableOn ℂ f (ball 0 (a₂ / 2)) := by
      refine DifferentiableOn.sub ?_ ?_
      · exact hExd.comp (by fun_prop) fun p hp => (hadd p hp).2.2
      · have h1 : DifferentiableOn ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => ((z, Ex z p.1, Ex z p.2) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)))
            (ball 0 (a₂ / 2)) := by
          refine (differentiableOn_const z).prodMk (DifferentiableOn.prodMk ?_ ?_)
          · exact hExd.comp (by fun_prop) fun p hp => hhalf (hadd p hp).1
          · exact hExd.comp (by fun_prop) fun p hp => hhalf (hadd p hp).2.1
        refine hN.comp h1 fun p hp => ?_
        have hz0 := ball_subset_ball (h32.trans (h21.trans h1r)) hz
        have hs1 := (hy z hz2 _ (hhalf (hadd p hp).1)).2.2
        have hs2 := (hy z hz2 _ (hhalf (hadd p hp).2.1)).2.2
        exact ⟨ball_subset_ball hrr hz0, ball_subset_ball (h1ρ.trans hρρ) hs1,
          ball_subset_ball (h1ρ.trans hρρ) hs2⟩
    obtain ⟨δ, Ez, H⟩ := hF z (ball_subset_ball ((h32.trans (h21.trans h1r)).trans hrr) hz)
    have hE1 := exists_place_above₆ z hz δ Ez H
    have hf0 : f =ᶠ[𝓝 0] 0 := by
      have c1 : Tendsto (fun p : (Fin g → ℂ) × (Fin g → ℂ) => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
      have c2 : Tendsto (fun p : (Fin g → ℂ) × (Fin g → ℂ) => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
      have c3 : Tendsto (fun p : (Fin g → ℂ) × (Fin g → ℂ) => p.1 + p.2) (𝓝 0) (𝓝 0) :=
        (continuous_fst.add continuous_snd).tendsto' _ _ (by simp)
      have hδ := ball_mem_nhds (0 : (Fin g → ℂ)) H.pos
      filter_upwards [c1.eventually hE1, c2.eventually hE1, c3.eventually hE1,
        c1.eventually hδ, c2.eventually hδ, c3.eventually hδ] with p h1 h2 h3 h4 h5 h6
      simp only [f, h1, h2, h3, Pi.zero_apply]
      rw [H.hom _ _ h4 h5 h6, sub_self]
    have hm : ((w, w') : (Fin g → ℂ) × (Fin g → ℂ)) ∈ ball (0 : (Fin g → ℂ) × (Fin g → ℂ)) (a₂ / 2) := by
      have : ((w, w') : (Fin g → ℂ) × (Fin g → ℂ)) ∈ ball ((0 : (Fin g → ℂ)), (0 : (Fin g → ℂ))) (a₂ / 2) := by
        rw [← ball_prod_same]; exact ⟨hw, hw'⟩
      exact this
    exact sub_eq_zero.1 (line_zero hfd hf0 hm)
end UnitarySimilitudeShimura.HolomorphicSmoothness
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V}

theorem app_mem {a : ℝ} {z : Fin n → ℂ} {w : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) a)
    (hw : w ∈ ball (0 : Fin g → ℂ) a) : Fin.append w z ∈ ball (0 : Fin (g + n) → ℂ) a := by
  have ha : 0 < a := by
    have : 0 ≤ ‖w‖ := norm_nonneg _
    have h2 : ‖w‖ < a := by simpa using hw
    linarith
  simp only [mem_ball_zero_iff] at hz hw ⊢
  rw [pi_norm_lt_iff ha]
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm w k) hw
  · rw [Fin.append_right]; exact lt_of_le_of_lt (norm_le_pi_norm z k) hz

theorem app_diff : Differentiable ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (Fin.append p.2 p.1 : Fin (g + n) → ℂ)) := by
  refine differentiable_pi.2 fun i => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Fin.append_left]
    fun_prop
  · simp only [Fin.append_right]
    fun_prop

theorem app_zero : (Fin.append (0 : Fin g → ℂ) (0 : Fin n → ℂ) : Fin (g + n) → ℂ) = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp

structure RC {σ₀ : T →ₐ[ℂ] ℂ} (c : Chart T n σ₀) (X : AbS T g) (x₀ : Sp ℂ ⟶ X.A) where
  V : X.A.Opens
  hV : IsAffineOpen V
  hx : pt x₀ ∈ V
  s : Fin g → Γ(X.A, V)
  a : ℝ
  pos : 0 < a
  le : a ≤ c.r
  ψ : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ X.A)
  hol : IsHol (ball 0 a ×ˢ ball 0 a) (fun p : (Fin n → ℂ) × (Fin g → ℂ) => ψ p.1 p.2)
  ovr : ∀ z ∈ ball (0 : Fin n → ℂ) a, ∀ w ∈ ball (0 : Fin g → ℂ) a, ψ z w ≫ X.f = spm (c.σ z).toRingHom
  mem : ∀ z ∈ ball (0 : Fin n → ℂ) a, ∀ w ∈ ball (0 : Fin g → ℂ) a, pt (ψ z w) ∈ V
  crd : ∀ z ∈ ball (0 : Fin n → ℂ) a, ∀ w ∈ ball (0 : Fin g → ℂ) a, ∀ k,
    ev (ψ z w) V (s k) = ev x₀ V (s k) + w k
  ctr : ψ 0 0 = x₀
  nhd : ∀ ρ' : ℝ, 0 < ρ' → ∃ (S : Finset Γ(X.A, V)) (ε : ℝ), 0 < ε ∧ ∀ z ∈ ball (0 : Fin n → ℂ) a,
    ∀ x : Sp ℂ ⟶ X.A, x ≫ X.f = spm (c.σ z).toRingHom → pt x ∈ V →
      (∀ φ ∈ S, ‖ev x V φ - ev x₀ V φ‖ < ε) → ∃ w ∈ ball (0 : Fin g → ℂ) (min ρ' a), ψ z w = x

theorem over_pi {x : Sp ℂ ⟶ X.A} {σ : T →ₐ[ℂ] ℂ} (h : x ≫ X.f = spm σ.toRingHom) : x ≫ structureMapSpecComplex X = 𝟙 _ := by
  have h1 : σ.toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := by ext c; simp
  rw [← Category.assoc, h, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1, CommRingCat.ofHom_id, Spec.map_id]

theorem smooth_pi [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] :
    SmoothOfRelativeDimension (g + n) (structureMapSpecComplex X) := by
  haveI := UnitaryShimuraModels.SpecialisationDegrees.smooth_X X
  haveI : SmoothOfRelativeDimension n (spm (algebraMap ℂ T)) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance)
  infer_instance

theorem rel_chart [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (σ₀ : T →ₐ[ℂ] ℂ)
    (D₀ : FibreFrameUniformisation X d b σ₀.toRingHom) (c : Chart T n σ₀) (t : Fin n → T) (ht : PeriodChartCalculus.SeparatesTangentVectors σ₀ t)
    (hc : ∀ z ∈ ball (0 : Fin n → ℂ) c.r, ∀ i, c.σ z (t i) = σ₀ (t i) + z i) :
    ∃ R : RC c X (D₀.ex 0), ∀ w, (∀ k, fderiv ℂ (fun w' => ev (D₀.ex w') R.V (R.s k)) 0 w = 0) → w = 0 := by
  haveI := smooth_pi (n := n) (X := X)
  obtain ⟨V, hV, hx, hS⟩ := smooth_top (structureMapSpecComplex X) (m := g + n) (pt (D₀.ex 0))
  obtain ⟨s, hs⟩ := pick (fun β : Γ(X.A, V) => (fderiv ℂ (fun w => ev (D₀.ex w) V β) 0).toLinearMap)
    (fun w h => D₀.sep hV hx w h)
  let s' : Fin g → Γ(X.A, V) := s
  have hs' : ∀ w, (∀ k, fderiv ℂ (fun w' => ev (D₀.ex w') V (s' k)) 0 w = 0) → w = 0 := hs
  let u : Fin (g + n) → Γ(X.A, V) := Fin.append s' fun i => toSec X.f V (t i)
  have hul : ∀ k, u (Fin.castAdd n k) = s' k := fun k => by simp [u]
  have hur : ∀ i, u (Fin.natAdd g i) = toSec X.f V (t i) := fun i => by simp [u]
  have h₀ := over_pi (D₀.ex_over 0)
  obtain ⟨r₀, ψ', hr₀, hhol, hov, hcrd, hψ0, hnhd⟩ := abs_chart (structureMapSpecComplex X) hV hS (D₀.ex 0) h₀ hx u
    fun τ h1 h2 h3 β => snd_eq_zero_of_snd_generators_eq_zero σ₀ D₀ hV hx s' hs' t ht τ h1 h2 (fun k => by
      have := h3 (Fin.castAdd n k); rwa [hul] at this) (fun i => by
      have := h3 (Fin.natAdd g i); rwa [hur] at this) β
  have hev₀ : ∀ i, ev (D₀.ex 0) V (toSec X.f V (t i)) = σ₀ (t i) := fun i =>
    ev_toSec X.f σ₀.toRingHom _ (D₀.ex_over 0) hx (t i)
  obtain ⟨S₀, ε₀, hε₀, hS₀⟩ := c.nhd c.r c.pos
  have hset : {y | y ∈ ball (0 : Fin (g + n) → ℂ) r₀ ∧ pt (ψ' y) ∈ V} = ball 0 r₀ := by
    ext y; exact ⟨fun h => h.1, fun h => ⟨h, (hov y h).2⟩⟩
  have hcont : ∀ a : T, ContinuousAt (fun y => ev (ψ' y) V (toSec X.f V a)) 0 := fun a => by
    have h1 := (hhol V (toSec X.f V a)).2
    rw [hset] at h1
    exact (h1.differentiableAt (ball_mem_nhds _ hr₀)).continuousAt
  have hev : ∀ᶠ y in 𝓝 (0 : Fin (g + n) → ℂ), ∀ a ∈ S₀, ‖ev (ψ' y) V (toSec X.f V a) - σ₀ a‖ < ε₀ := by
    rw [Filter.eventually_all_finset]
    intro a _
    have h1 : ev (ψ' 0) V (toSec X.f V a) = σ₀ a := by
      rw [hψ0]; exact ev_toSec X.f σ₀.toRingHom _ (D₀.ex_over 0) hx a
    have h2 := (hcont a).sub (continuousAt_const (y := σ₀ a))
    have h4 := h2.tendsto.eventually (ball_mem_nhds _ hε₀)
    filter_upwards [h4] with y hy
    simp only [Pi.sub_apply, h1, sub_self, dist_zero_right] at hy
    exact hy
  obtain ⟨r₂, hr₂, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set a := min r₂ (min r₀ c.r) with ha'
  have ha : 0 < a := lt_min hr₂ (lt_min hr₀ c.pos)
  have ha2 : a ≤ r₂ := min_le_left _ _
  have ha0 : a ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hac : a ≤ c.r := (min_le_right _ _).trans (min_le_right _ _)
  let ψ : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ X.A) := fun z w => ψ' (Fin.append w z)
  have hbase : ∀ z ∈ ball (0 : Fin n → ℂ) a, ∀ w ∈ ball (0 : Fin g → ℂ) a, ∀ q : T,
      ev (ψ z w) V (toSec X.f V q) = c.σ z q := fun z hz w hw q => by
    have hy := app_mem hz hw
    have hy2 := ball_subset_ball ha2 hy
    have hy0 := ball_subset_ball ha0 hy
    obtain ⟨h₁, hyV⟩ := hov _ hy0
    let σ' : T →ₐ[ℂ] ℂ := { (evHom _ hyV).comp (toSec X.f V) with
      commutes' := fun q => by
        change evHom _ hyV (toSec X.f V (algebraMap ℂ T q)) = q
        rw [← toSec_pi, evHom_apply, ev_sec (structureMapSpecComplex X) h₁ hyV] }
    have hσ' : ∀ q, σ' q = ev (ψ z w) V (toSec X.f V q) := fun q => evHom_apply _ hyV _
    obtain ⟨z', hz', e⟩ := hS₀ σ' fun q hq => by
      rw [hσ']; exact hb _ hy2 q hq
    have hz'' : z' ∈ ball (0 : Fin n → ℂ) c.r := by simpa using hz'
    have hzz : z' = z := by
      funext i
      have h1 := hc z' hz'' i
      rw [e, hσ'] at h1
      have h2 := hcrd _ hy0 (Fin.natAdd g i)
      rw [hur, hev₀, Fin.append_right] at h2
      have h3 : ev (ψ z w) V (toSec X.f V (t i)) = σ₀ (t i) + z i := h2
      rw [h3] at h1
      exact (add_left_cancel h1).symm
    subst hzz
    rw [e, hσ']
  refine ⟨⟨V, hV, hx, s', a, ha, hac, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩, hs'⟩
  · exact hhol.precomp (isOpen_ball.prod isOpen_ball) app_diff.differentiableOn
      fun p hp => ball_subset_ball ha0 (app_mem hp.1 hp.2)
  · intro z hz w hw
    exact over_of_ev X.f _ _ (hov _ (ball_subset_ball ha0 (app_mem hz hw))).2 (hbase z hz w hw)
  · intro z hz w hw
    exact (hov _ (ball_subset_ball ha0 (app_mem hz hw))).2
  · intro z hz w hw k
    have h2 := hcrd _ (ball_subset_ball ha0 (app_mem hz hw)) (Fin.castAdd n k)
    rw [hul, Fin.append_left] at h2
    exact h2
  · change ψ' (Fin.append 0 0) = _
    rw [app_zero, hψ0]
  · intro ρ' hρ'
    obtain ⟨S, ε, hε, hS'⟩ := hnhd (min ρ' a) (lt_min hρ' ha)
    refine ⟨S, ε, hε, fun z hz x hx₁ hx₂ hx₃ => ?_⟩
    obtain ⟨y, hy, e⟩ := hS' x (over_pi hx₁) hx₂ hx₃
    have hyr : y ∈ ball (0 : Fin (g + n) → ℂ) r₀ := ball_subset_ball (min_le_left _ _) hy
    have hym : y ∈ ball (0 : Fin (g + n) → ℂ) (min ρ' a) := ball_subset_ball (min_le_right _ _) hy
    have htail : ∀ i, y (Fin.natAdd g i) = z i := fun i => by
      have a1 := hcrd y hyr (Fin.natAdd g i)
      rw [e, hur, hev₀, ev_toSec X.f _ x hx₁ hx₂ (t i)] at a1
      have a2 := hc z (ball_subset_ball hac hz) i
      change c.σ z (t i) = _ at a1
      rw [a2] at a1
      exact (add_left_cancel a1).symm
    let w : Fin g → ℂ := fun k => y (Fin.castAdd n k)
    have hw : w ∈ ball (0 : Fin g → ℂ) (min ρ' a) := by
      have h1 : ‖y‖ < min ρ' a := by simpa using hym
      simp only [mem_ball_zero_iff]
      rw [pi_norm_lt_iff (lt_min hρ' ha)]
      exact fun k => lt_of_le_of_lt (norm_le_pi_norm y _) h1
    have hyw : y = Fin.append w z := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right, htail]
    refine ⟨w, hw, ?_⟩
    change ψ' (Fin.append w z) = x
    rw [← hyw, e]
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {T : Type} [CommRing T]

def SquareZeroToDualNumber (σ : T →+* ℂ) : Ex T T →+* DualNumber ℂ where
  toFun x := TrivSqZeroExt.inl (σ x.a) + TrivSqZeroExt.inr (σ x.m)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp [mul_comm, mul_add, add_comm]
  map_add' x y := by ext <;> simp

@[simp] theorem fst_Ue_eq (σ : T →+* ℂ) (x : Ex T T) : (SquareZeroToDualNumber σ x).fst = σ x.a := by simp [SquareZeroToDualNumber]
@[simp] theorem snd_Ue_eq (σ : T →+* ℂ) (x : Ex T T) : (SquareZeroToDualNumber σ x).snd = σ x.m := by simp [SquareZeroToDualNumber]

def sectionEpsilonPart {W : SmallScheme₄} (x : Sp (DualNumber ℂ) ⟶ W) (U : W.Opens) (s : Γ(W, U)) : ℂ :=
  open Classical in if h : ⊤ ≤ x ⁻¹ᵁ U then (evalAt x U h s).snd else 0

theorem sectionEpsilonPart_eq {W : SmallScheme₄} {x : Sp (DualNumber ℂ) ⟶ W} {U : W.Opens} (s : Γ(W, U)) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    sectionEpsilonPart x U s = (evalAt x U h s).snd := dif_pos h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem evalAt_top_spectrumMap {R A : Type} [CommRing R] [CommRing A] (u : R →+* A) (t : Γ(Sp R, ⊤))
    (h : ⊤ ≤ (spm u) ⁻¹ᵁ (⊤ : (Sp R).Opens)) :
    evalAt (spm u) ⊤ h t = u ((Scheme.ΓSpecIso (CommRingCat.of R)).hom t) := by
  have h3 : ⊤ ≤ (𝟙 (Sp R)) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  have h4 := evalAt_spm_comp u (𝟙 (Sp R)) ⊤ h3 (by simpa using h) t
  simp only [Category.comp_id] at h4
  rw [h4]
  rfl

theorem dual_hol {W : SmallScheme₄} (y : Sp (Ex T T) ⟶ W) {U : W.Opens} (s : Γ(W, U)) {D : Set E} (hD : IsOpen D)
    (σ : E → (T →+* ℂ)) (hσ : ∀ a, DifferentiableOn ℂ (fun z => σ z a) D) {z₀ : E} (hz₀ : z₀ ∈ D)
    (h0 : ⊤ ≤ (spm (SquareZeroToDualNumber (σ z₀)) ≫ y) ⁻¹ᵁ U) :
    ∃ O : Set E, IsOpen O ∧ z₀ ∈ O ∧ O ⊆ D ∧ (∀ z ∈ O, ⊤ ≤ (spm (SquareZeroToDualNumber (σ z)) ≫ y) ⁻¹ᵁ U) ∧
      DifferentiableOn ℂ (fun z => sectionEpsilonPart (spm (SquareZeroToDualNumber (σ z)) ≫ y) U s) O := by
  classical
  let o : E → (Sp ℂ ⟶ Sp (Ex T T)) := fun z => spm dualNumberReductionRingHom ≫ spm (SquareZeroToDualNumber (σ z))
  have ho : ∀ z, o z = spm (dualNumberReductionRingHom.comp (SquareZeroToDualNumber (σ z))) := fun z => by
    simp only [o, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hmem : pt (o z₀) ∈ y ⁻¹ᵁ U := h0 (x := (spm dualNumberReductionRingHom) (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨f', hle, hf'⟩ := (isAffineOpen_top (Sp (Ex T T))).exists_basicOpen_le ⟨pt (o z₀), hmem⟩ trivial
  have hloc := (isAffineOpen_top (Sp (Ex T T))).isLocalization_basicOpen f'
  let s' := y.appLE U ((Sp (Ex T T)).basicOpen f') hle s
  obtain ⟨k, a', hka⟩ := IsLocalization.Away.surj f' s'
  let f : Ex T T := (Scheme.ΓSpecIso (CommRingCat.of (Ex T T))).hom f'
  let a : Ex T T := (Scheme.ΓSpecIso (CommRingCat.of (Ex T T))).hom a'
  have hbas : ∀ z, pt (o z) ∈ (Sp (Ex T T)).basicOpen f' ↔ σ z f.a ≠ 0 := fun z => by
    rw [mem_basicOpen (pt_top _), ho, ev_id]
    simp [f]
  let O : Set E := D ∩ (fun z => σ z f.a) ⁻¹' {0}ᶜ
  have hO : IsOpen O := (hσ f.a).continuousOn.isOpen_inter_preimage hD isOpen_compl_singleton
  have hOD : O ⊆ D := Set.inter_subset_left
  have hne : ∀ z ∈ O, σ z f.a ≠ 0 := fun z hz => hz.2
  have h1 : ∀ z ∈ O, ⊤ ≤ (spm (SquareZeroToDualNumber (σ z))) ⁻¹ᵁ ((Sp (Ex T T)).basicOpen f') := fun z hz =>
    top_red (x := spm (SquareZeroToDualNumber (σ z))) (o := o z) rfl ((mem_iff _ _).2 ((hbas z).2 (hne z hz)))
  have h2 : ∀ z ∈ O, ⊤ ≤ (spm (SquareZeroToDualNumber (σ z)) ≫ y) ⁻¹ᵁ U := fun z hz p hp => hle (h1 z hz hp)
  refine ⟨O, hO, ⟨hz₀, (hbas z₀).1 hf'⟩, hOD, h2, ?_⟩
  have hmain : ∀ z (hz : z ∈ O), ∃ Xz : DualNumber ℂ, sectionEpsilonPart (spm (SquareZeroToDualNumber (σ z)) ≫ y) U s = Xz.snd ∧
      Xz * SquareZeroToDualNumber (σ z) (f ^ k) = SquareZeroToDualNumber (σ z) a := fun z hz => by
    refine ⟨evalAt _ U (h2 z hz) s, sectionEpsilonPart_eq s (h2 z hz), ?_⟩
    have e1 := evalAt_comp (spm (SquareZeroToDualNumber (σ z))) y hle (h1 z hz) (h2 z hz) s
    rw [e1]
    have e2 := congrArg (evalAt (spm (SquareZeroToDualNumber (σ z))) _ (h1 z hz)) hka
    rw [evalAt_mul, evalAt_pow] at e2
    have e3 : ∀ t : Γ(Sp (Ex T T), ⊤), evalAt (spm (SquareZeroToDualNumber (σ z))) _ (h1 z hz)
        (algebraMap Γ(Sp (Ex T T), ⊤) Γ(Sp (Ex T T), (Sp (Ex T T)).basicOpen f') t) =
        SquareZeroToDualNumber (σ z) ((Scheme.ΓSpecIso (CommRingCat.of (Ex T T))).hom t) := fun t => by
      rw [RingHom.algebraMap_toAlgebra]
      refine (evalAt_res _ ((Sp (Ex T T)).basicOpen_le f') (h1 z hz) le_top t).trans ?_
      exact evalAt_top_spectrumMap _ _ _
    rw [e3, e3] at e2
    rw [map_pow]
    exact e2
  let p : Ex T T := f ^ k
  have hp : ∀ z ∈ O, σ z p.a ≠ 0 := fun z hz => by
    have e1 : σ z p.a = dualNumberReductionRingHom (SquareZeroToDualNumber (σ z) p) := (fst_Ue_eq _ _).symm
    have e2 : dualNumberReductionRingHom (SquareZeroToDualNumber (σ z) f) = σ z f.a := fst_Ue_eq _ _
    rw [e1, map_pow, map_pow, e2]
    exact pow_ne_zero _ (hne z hz)
  have hd : ∀ t, DifferentiableOn ℂ (fun z => σ z t) O := fun t => (hσ t).mono hOD
  have hI : DifferentiableOn ℂ (fun z => (σ z p.a)⁻¹) O := fun z hz =>
    (hd p.a z hz).fun_inv (hp z hz)
  have hF : DifferentiableOn ℂ (fun z => (σ z a.m - (σ z a.a * (σ z p.a)⁻¹) * σ z p.m) * (σ z p.a)⁻¹) O :=
    ((hd a.m).sub (((hd a.a).mul hI).mul (hd p.m))).mul hI
  refine hF.congr fun z hz => ?_
  obtain ⟨Xz, e, h⟩ := hmain z hz
  have h3 : Xz.fst * σ z p.a = σ z a.a := by
    have := congrArg TrivSqZeroExt.fst h
    rw [TrivSqZeroExt.fst_mul, fst_Ue_eq, fst_Ue_eq] at this
    exact this
  have h4 : Xz.fst * σ z p.m + σ z p.a * Xz.snd = σ z a.m := by
    have := congrArg TrivSqZeroExt.snd h
    rw [snd_mul', snd_Ue_eq, fst_Ue_eq, snd_Ue_eq] at this
    exact this
  have h5 := hp z hz
  rw [e, ← h3, ← h4]
  field_simp
  ring
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V}

def yj (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (j : Fin g) : Sp (Ex T T) ⟶ X.A :=
  (tS d T (1 ⊗ₜ b j)).1

theorem tanPt_eq (σ : T →+* ℂ) (j : Fin g) : tanPt σ d b j = spm (SquareZeroToDualNumber σ) ≫ yj d b j := by
  letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
  have h1 := map_ev_tangentPoint d T (T := DualNumber ℂ) dualNumberIdeal_mul_self e0 (b j)
  have h2 : (Lie.ev T T dualNumberIdeal_mul_self e0 : Ex T T →ₐ[T] DualNumber ℂ).toRingHom = SquareZeroToDualNumber σ := by
    refine RingHom.ext fun x => ?_
    change Ex.lift T (LinearMap.toSpanSingleton T (DualNumber ℂ) (e0 : DualNumber ℂ)) _ x = _
    rw [Ex.lift_apply]
    have e1 : algebraMap T (DualNumber ℂ) x.a = TrivSqZeroExt.inl (σ x.a) := rfl
    have e2 : LinearMap.toSpanSingleton T (DualNumber ℂ) (e0 : DualNumber ℂ) x.m =
        TrivSqZeroExt.inr (σ x.m) := by
      rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def]
      change TrivSqZeroExt.inl (σ x.m) * DualNumber.eps = _
      ext <;> simp
    rw [e1, e2]
    rfl
  have h3 := congrArg Subtype.val h1
  rw [map_val, h2] at h3
  exact h3.symm

variable [Algebra ℂ T]

theorem base_hol {σ₀ : T →ₐ[ℂ] ℂ} (c : Chart T n σ₀) :
    IsHol (ball 0 c.r) (fun z => spm (c.σ z).toRingHom) := by
  refine hol_of_aff (spm (algebraMap ℂ T)) isOpen_ball (fun z _ => ?_) (isAffineOpen_top (Sp T))
    (fun z _ => pt_top _) fun s => ?_
  · have h1 : (c.σ z).toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := by ext x; simp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h1, CommRingCat.ofHom_id, Spec.map_id]
  · simp only [ev_id]
    exact c.hol _

theorem zero_pt {t : Sp ℂ ⟶ Sp T} : (0 : X.Pt t).1 = t ≫ (0 : X.Pt (𝟙 (Sp T))).1 := by
  have h : t ≫ 𝟙 (Sp T) = t := Category.comp_id _
  have := map_zero (Pt.res X t h)
  exact (congrArg Subtype.val this).symm

theorem unit_hol {σ₀ : T →ₐ[ℂ] ℂ} (c : Chart T n σ₀) :
    IsHol (ball 0 c.r) (fun z => (0 : X.Pt (spm (c.σ z).toRingHom)).1) :=
  ((base_hol c).comp (0 : X.Pt (𝟙 (Sp T))).1).congr fun z _ => zero_pt
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}

theorem clm_single {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (L : (Fin g → ℂ) →L[ℂ] F)
    (v : Fin g → ℂ) : L v = ∑ j, v j • L (Pi.single j 1) := by
  have h : v = ∑ j, v j • (Pi.single j (1 : ℂ) : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [h]
  simp [map_sum]

def ChartUnitSection (c : Chart T n σ₀) (X : AbS T g) (z : Fin n → ℂ) : Sp ℂ ⟶ X.A := (0 : X.Pt (spm (c.σ z).toRingHom)).1

def oz (R : RC c X x₀) (z : Fin n → ℂ) : Fin g → ℂ := fun k => ev (ChartUnitSection c X z) R.V (R.s k) - ev x₀ R.V (R.s k)

def LieFrameEntry (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) (z : Fin n → ℂ) (k j : Fin g) : ℂ :=
  sectionEpsilonPart (tanPt (c.σ z).toRingHom d b j) R.V (R.s k)

def Cl (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) (z : Fin n → ℂ) :
    (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) :=
  ContinuousLinearMap.pi fun k => ∑ j, LieFrameEntry d b R z k j • (ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ)

theorem Cl_apply (R : RC c X x₀) (z : Fin n → ℂ) (v : Fin g → ℂ) (k : Fin g) :
    Cl d b R z v k = ∑ j, LieFrameEntry d b R z k j * v j := by
  simp [Cl]

variable (Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom)

theorem Dz_ex_zero_eq_Uz (z : Fin n → ℂ) : (Dz z).ex 0 = ChartUnitSection c X z := (Dz z).ex_zero

theorem hasFDerivAt_exp_lieFrameMatrix (R : RC c X x₀) {z : Fin n → ℂ} (hz : pt (ChartUnitSection c X z) ∈ R.V) :
    HasFDerivAt (fun w k => ev ((Dz z).ex w) R.V (R.s k)) (Cl d b R z) 0 := by
  rw [← Dz_ex_zero_eq_Uz Dz] at hz
  have htop : ∀ j, ⊤ ≤ (tanPt (c.σ z).toRingHom d b j) ⁻¹ᵁ R.V := fun j =>
    top_red ((Dz z).tan_red j) ((mem_iff _ _).2 hz)
  refine hasFDerivAt_pi'.2 fun k => ?_
  have hd := fun j => ((Dz z).ex_der (R.s k) hz j (htop j)).2
  have h0 : DifferentiableAt ℂ (fun w => ev ((Dz z).ex w) R.V (R.s k)) 0 := by
    have hr : spm dualNumberReductionRingHom ≫ ((tv (Dz z).d' 0).1 ≫ (Dz z).gA) = (Dz z).ex 0 := by
      rw [← Category.assoc, spm_fstR_comp_tau_eq_E_zero (Dz z).hU (Dz z).d' (e0 ⊗ₜ 0)]; rfl
    exact ((Dz z).tan_eval 0 (R.s k) hz (top_red hr ((mem_iff _ _).2 hz))).1
  refine h0.hasFDerivAt.congr_fderiv ?_
  ext1 v
  rw [clm_single]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Cl_apply, hd, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LieFrameEntry, sectionEpsilonPart_eq _ (htop j), mul_comm]

theorem frame (R : RC c X x₀) (hx : x₀ = (Dz 0).ex 0)
    (hsep : ∀ w, (∀ k, fderiv ℂ (fun w' => ev ((Dz 0).ex w') R.V (R.s k)) 0 w = 0) → w = 0) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ R.a ∧ (∀ z ∈ ball (0 : Fin n → ℂ) r₁, pt (ChartUnitSection c X z) ∈ R.V) ∧
      DifferentiableOn ℂ (oz R) (ball 0 r₁) ∧ DifferentiableOn ℂ (Cl d b R) (ball 0 r₁) ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) r₁, IsUnit (Cl d b R z) := by
  have hU0 : pt (ChartUnitSection c X 0) ∈ R.V := by
    rw [← Dz_ex_zero_eq_Uz Dz, ← hx]; exact R.hx
  have hUh := (unit_hol (X := X) c) R.V
  have hm0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) c.r := mem_ball_self c.pos
  have hent : ∀ k j, ∃ O : Set (Fin n → ℂ), IsOpen O ∧ (0 : Fin n → ℂ) ∈ O ∧ O ⊆ ball 0 c.r ∧
      DifferentiableOn ℂ (fun z => LieFrameEntry d b R z k j) O := fun k j => by
    have h0 : ⊤ ≤ (spm (SquareZeroToDualNumber (c.σ 0).toRingHom) ≫ yj d b j) ⁻¹ᵁ R.V := by
      rw [← tanPt_eq]
      refine top_red ((Dz 0).tan_red j) ((mem_iff _ _).2 ?_)
      rw [Dz_ex_zero_eq_Uz Dz]; exact hU0
    obtain ⟨O, hO, h1, h2, -, h4⟩ := dual_hol (yj d b j) (R.s k) isOpen_ball
      (fun z => (c.σ z).toRingHom) (fun a => c.hol a) hm0 h0
    refine ⟨O, hO, h1, h2, ?_⟩
    simpa only [LieFrameEntry, tanPt_eq] using h4
  choose O hO h1 h2 h3 using hent
  let O₁ : Set (Fin n → ℂ) := {z | z ∈ ball 0 c.r ∧ pt (ChartUnitSection c X z) ∈ R.V} ∩ ⋂ k, ⋂ j, O k j
  have hO₁ : IsOpen O₁ := (hUh 0).1.inter (isOpen_iInter_of_finite fun k =>
    isOpen_iInter_of_finite fun j => hO k j)
  have h01 : (0 : Fin n → ℂ) ∈ O₁ := ⟨⟨hm0, hU0⟩, Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun j => h1 k j⟩
  have hClO : DifferentiableOn ℂ (Cl d b R) O₁ := by
    let Ek : Fin g → Fin g → ((Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) := fun k j =>
      (ContinuousLinearMap.proj j : (Fin g → ℂ) →L[ℂ] ℂ).smulRight (Pi.single k (1 : ℂ))
    have hform : ∀ z, Cl d b R z = ∑ k, ∑ j, LieFrameEntry d b R z k j • Ek k j := fun z => by
      ext1 v
      ext i
      rw [Cl_apply]
      simp [Ek, ContinuousLinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
    rw [funext hform]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.fun_sum fun j _ => DifferentiableOn.smul_const ?_ _
    exact (h3 k j).mono fun z hz => Set.mem_iInter.1 (Set.mem_iInter.1 hz.2 k) j
  have hu0 : IsUnit (Cl d b R 0) := by
    have hF := hasFDerivAt_exp_lieFrameMatrix Dz R hU0
    have hinj : Function.Injective (Cl d b R 0).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      refine hsep w fun k => ?_
      have h4 := (hasFDerivAt_pi'.1 hF k).fderiv
      rw [h4]
      exact congrFun hw k
    let e := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
    exact ⟨e.toUnit, by ext1 v; rfl⟩
  have hev : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ O₁ ∧ IsUnit (Cl d b R z) := by
    refine (hO₁.eventually_mem h01).and ?_
    refine ((hClO.differentiableAt (hO₁.mem_nhds h01)).continuousAt).eventually ?_
    obtain ⟨u, hu⟩ := hu0
    rw [← hu]
    exact (Units.isOpen (R := (Fin g → ℂ) →L[ℂ] (Fin g → ℂ))).mem_nhds ⟨u, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min ε R.a, lt_min hε R.pos, min_le_right _ _, fun z hz => ?_, ?_, ?_, fun z hz => ?_⟩
  · exact (hb z (ball_subset_ball (min_le_left _ _) hz)).1.1.2
  · have hs : ball (0 : Fin n → ℂ) (min ε R.a) ⊆ {z | z ∈ ball 0 c.r ∧ pt (ChartUnitSection c X z) ∈ R.V} := fun z hz =>
      (hb z (ball_subset_ball (min_le_left _ _) hz)).1.1
    refine differentiableOn_pi.2 fun k => ?_
    simp only [oz]
    exact (((hUh (R.s k)).2.mono hs).sub (differentiableOn_const _))
  · exact hClO.mono fun z hz => (hb z (ball_subset_ball (min_le_left _ _) hz)).1
  · exact (hb z (ball_subset_ball (min_le_left _ _) hz)).2
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}

def sv (R : RC c X x₀) (x : Sp ℂ ⟶ X.A) : Fin g → ℂ := fun k => ev x R.V (R.s k)

theorem sv_Uz_eq_add_oz (R : RC c X x₀) (z : Fin n → ℂ) : sv R (ChartUnitSection c X z) = sv R x₀ + oz R z := by
  ext k; simp [sv, oz]

theorem sv_psi_eq_add (R : RC c X x₀) {z : Fin n → ℂ} {w : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) R.a)
    (hw : w ∈ ball (0 : Fin g → ℂ) R.a) : sv R (R.ψ z w) = sv R x₀ + w := by
  ext k; exact R.crd z hz w hw k

def LieFrameInverse (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) (z : Fin n → ℂ) :
    (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := Ring.inverse (Cl d b R z)

def normalChart (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) (z : Fin n → ℂ) (v : Fin g → ℂ) :
    Sp ℂ ⟶ X.A := R.ψ z (oz R z + Cl d b R z v)

def kap (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) (z : Fin n → ℂ) (x : Sp ℂ ⟶ X.A) :
    Fin g → ℂ := LieFrameInverse d b R z (sv R x - sv R (ChartUnitSection c X z))

theorem Ci_Cl (R : RC c X x₀) {z : Fin n → ℂ} (hu : IsUnit (Cl d b R z)) (v : Fin g → ℂ) :
    LieFrameInverse d b R z (Cl d b R z v) = v := by
  have h := Ring.inverse_mul_cancel _ hu
  exact congrArg (fun L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) => L v) h

theorem Cl_Ci (R : RC c X x₀) {z : Fin n → ℂ} (hu : IsUnit (Cl d b R z)) (v : Fin g → ℂ) :
    Cl d b R z (LieFrameInverse d b R z v) = v := by
  have h := Ring.mul_inverse_cancel _ hu
  exact congrArg (fun L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) => L v) h

theorem normalCoordinate_normalChart_of_isUnit (R : RC c X x₀) {z : Fin n → ℂ} {v : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) R.a)
    (hq : oz R z + Cl d b R z v ∈ ball (0 : Fin g → ℂ) R.a) (hu : IsUnit (Cl d b R z)) :
    kap d b R z (normalChart d b R z v) = v := by
  rw [kap, normalChart, sv_psi_eq_add R hz hq, sv_Uz_eq_add_oz]
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left]
  exact Ci_Cl R hu v

theorem Ci_diff (R : RC c X x₀) {r : ℝ} (h1 : DifferentiableOn ℂ (Cl d b R) (ball 0 r))
    (h2 : ∀ z ∈ ball (0 : Fin n → ℂ) r, IsUnit (Cl d b R z)) : DifferentiableOn ℂ (LieFrameInverse d b R) (ball 0 r) :=
  fun z hz => ((differentiableAt_inverse (h2 z hz)).comp z
    (h1.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt

theorem differentiableOn_sv_of_isHol {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] (R : RC c X x₀) {D : Set P}
    {Ψ : P → (Sp ℂ ⟶ X.A)} (hΨ : IsHol D Ψ) (hm : ∀ p ∈ D, pt (Ψ p) ∈ R.V) :
    DifferentiableOn ℂ (fun p => sv R (Ψ p)) D := by
  refine differentiableOn_pi.2 fun k => ?_
  exact (hΨ R.V (R.s k)).2.mono fun p hp => ⟨hp, hm p hp⟩

theorem continuousAt_sv_of_isHol {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] (R : RC c X x₀) {D : Set P}
    {Ψ : P → (Sp ℂ ⟶ X.A)} (hD : IsOpen D) (hΨ : IsHol D Ψ) (hm : ∀ p ∈ D, pt (Ψ p) ∈ R.V) {p : P}
    (hp : p ∈ D) : ContinuousAt (fun p => sv R (Ψ p)) p :=
  ((differentiableOn_sv_of_isHol R hΨ hm).differentiableAt (hD.mem_nhds hp)).continuousAt

theorem kap_diff (R : RC c X x₀) {r : ℝ} (h1 : DifferentiableOn ℂ (LieFrameInverse d b R) (ball 0 r))
    (h2 : DifferentiableOn ℂ (oz R) (ball 0 r))
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {D : Set P} {Ψ : P → (Sp ℂ ⟶ X.A)}
    {φ : P → Fin n → ℂ} (hΨ : IsHol D Ψ) (hφ : DifferentiableOn ℂ φ D) (hmap : Set.MapsTo φ D (ball 0 r))
    (hm : ∀ p ∈ D, pt (Ψ p) ∈ R.V) : DifferentiableOn ℂ (fun p => kap d b R (φ p) (Ψ p)) D := by
  have e1 : DifferentiableOn ℂ (fun p => LieFrameInverse d b R (φ p)) D := h1.comp hφ hmap
  have e2 : DifferentiableOn ℂ (fun p => oz R (φ p)) D := h2.comp hφ hmap
  have e3 : DifferentiableOn ℂ (fun p => sv R (Ψ p) - sv R (ChartUnitSection c X (φ p))) D := by
    simp only [sv_Uz_eq_add_oz]
    exact (differentiableOn_sv_of_isHol R hΨ hm).sub ((differentiableOn_const _).add e2)
  exact e1.clm_apply e3
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}

structure NormalChartRadii (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (R : RC c X x₀) where
  r : ℝ
  ρ : ℝ
  rpos : 0 < r
  ρpos : 0 < ρ
  ra : r ≤ R.a
  ptU : ∀ z ∈ ball (0 : Fin n → ℂ) r, pt (ChartUnitSection c X z) ∈ R.V
  differentiableOn_ball : DifferentiableOn ℂ (oz R) (ball 0 r)
  Clh : DifferentiableOn ℂ (Cl d b R) (ball 0 r)
  unit : ∀ z ∈ ball (0 : Fin n → ℂ) r, IsUnit (Cl d b R z)
  hq : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ v ∈ ball (0 : Fin g → ℂ) ρ, oz R z + Cl d b R z v ∈ ball (0 : Fin g → ℂ) R.a
  zero : ∀ z ∈ ball (0 : Fin n → ℂ) r, normalChart d b R z 0 = ChartUnitSection c X z
  S : Finset Γ(X.A, R.V)
  ε : ℝ
  εpos : 0 < ε
  near : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ x : Sp ℂ ⟶ X.A, x ≫ X.f = spm (c.σ z).toRingHom → pt x ∈ R.V →
    (∀ φ ∈ S, ‖ev x R.V φ - ev x₀ R.V φ‖ < ε) → ∃ v ∈ ball (0 : Fin g → ℂ) ρ, normalChart d b R z v = x

variable (Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom)

theorem nonempty_normalChartRadii (R : RC c X x₀) (hx : x₀ = (Dz 0).ex 0)
    (hsep : ∀ w, (∀ k, fderiv ℂ (fun w' => ev ((Dz 0).ex w') R.V (R.s k)) 0 w = 0) → w = 0) :
    Nonempty (NormalChartRadii d b R) := by
  obtain ⟨r₁, hr₁, hra, hpt, hoz, hCl, hun⟩ := frame Dz R hx hsep
  have hCi := Ci_diff R hCl hun
  have hm0 : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r₁ := mem_ball_self hr₁
  have hU0 : ChartUnitSection c X 0 = x₀ := by rw [hx, Dz_ex_zero_eq_Uz Dz]
  have ho0 : oz R 0 = 0 := by
    ext k; simp [oz, hU0]
  have coz : ContinuousAt (oz R) 0 := (hoz.differentiableAt (ball_mem_nhds _ hr₁)).continuousAt
  have cCl : ContinuousAt (Cl d b R) 0 := (hCl.differentiableAt (ball_mem_nhds _ hr₁)).continuousAt
  have cCi : ContinuousAt (LieFrameInverse d b R) 0 := (hCi.differentiableAt (ball_mem_nhds _ hr₁)).continuousAt
  have cf : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1) ((0, 0) : _ × _) := continuousAt_fst
  have coz' : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => oz R p.1) ((0, 0) : _ × _) :=
    ContinuousAt.comp_of_eq coz cf rfl
  have cCl' : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Cl d b R p.1) ((0, 0) : _ × _) :=
    ContinuousAt.comp_of_eq (g := Cl d b R) (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1) cCl cf rfl
  have cCi' : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => LieFrameInverse d b R p.1) ((0, 0) : _ × _) :=
    ContinuousAt.comp_of_eq (g := LieFrameInverse d b R) (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1) cCi cf rfl
  have cq : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => oz R p.1 + Cl d b R p.1 p.2) ((0, 0) : _ × _) := by
    exact coz'.add (cCl'.clm_apply continuousAt_snd)
  have evA : ∀ᶠ p in 𝓝 (((0, 0) : (Fin n → ℂ) × (Fin g → ℂ))), oz R p.1 + Cl d b R p.1 p.2 ∈ ball (0 : Fin g → ℂ) R.a := by
    refine cq.eventually ?_
    simp only [ho0, map_zero, add_zero]
    exact ball_mem_nhds _ R.pos
  obtain ⟨ε₁, hε₁, hbA⟩ := Metric.eventually_nhds_iff_ball.1 evA
  have cB : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => LieFrameInverse d b R p.1 (p.2 - oz R p.1)) ((0, 0) : _ × _) :=
    cCi'.clm_apply (continuousAt_snd.sub coz')
  have evB : ∀ᶠ p in 𝓝 (((0, 0) : (Fin n → ℂ) × (Fin g → ℂ))), LieFrameInverse d b R p.1 (p.2 - oz R p.1) ∈ ball (0 : Fin g → ℂ) ε₁ := by
    refine cB.eventually ?_
    simp only [ho0, sub_self, map_zero]
    exact ball_mem_nhds _ hε₁
  obtain ⟨δ, hδ, hbB⟩ := Metric.eventually_nhds_iff_ball.1 evB
  obtain ⟨S, ε, hε, hS⟩ := R.nhd δ hδ
  have hUh := unit_hol (X := X) c
  have hset : ball (0 : Fin n → ℂ) r₁ ⊆ ball 0 c.r := ball_subset_ball (hra.trans R.le)
  have evD : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ φ ∈ S, ‖ev (ChartUnitSection c X z) R.V φ - ev x₀ R.V φ‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro φ _
    have h1 : ContinuousAt (fun z => ev (ChartUnitSection c X z) R.V φ) 0 := by
      have h2 := (hUh.mono isOpen_ball hset) R.V φ
      have h3 : {p | p ∈ ball (0 : Fin n → ℂ) r₁ ∧ pt (ChartUnitSection c X p) ∈ R.V} = ball 0 r₁ := by
        ext p; exact ⟨fun h => h.1, fun h => ⟨h, hpt p h⟩⟩
      have h4 := h2.2
      change DifferentiableOn ℂ _ {p | p ∈ ball (0 : Fin n → ℂ) r₁ ∧ pt (ChartUnitSection c X p) ∈ R.V} at h4
      rw [h3] at h4
      exact (h4.differentiableAt (ball_mem_nhds _ hr₁)).continuousAt
    have h5 := (h1.sub (continuousAt_const (y := ev x₀ R.V φ))).tendsto.eventually (ball_mem_nhds _ hε)
    filter_upwards [h5] with z hz
    simp only [Pi.sub_apply, hU0, sub_self, dist_zero_right] at hz
    exact hz
  obtain ⟨δ₂, hδ₂, hbD⟩ := Metric.eventually_nhds_iff_ball.1 evD
  have hpair : ∀ (a : ℝ) (z : Fin n → ℂ) (w : Fin g → ℂ), z ∈ ball (0 : Fin n → ℂ) a → w ∈ ball (0 : Fin g → ℂ) a →
      ((z, w) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ ball ((0, 0) : (Fin n → ℂ) × (Fin g → ℂ)) a := fun a z w hz hw => by
    rw [← ball_prod_same]; exact ⟨hz, hw⟩
  set r := min (min r₁ ε₁) (min δ δ₂) with hr
  have hrp : 0 < r := lt_min (lt_min hr₁ hε₁) (lt_min hδ hδ₂)
  have h1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : r ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hovU : ∀ z, ChartUnitSection c X z ≫ X.f = spm (c.σ z).toRingHom := fun z =>
    (0 : X.Pt (spm (c.σ z).toRingHom)).2
  have hnear : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ x : Sp ℂ ⟶ X.A, x ≫ X.f = spm (c.σ z).toRingHom → pt x ∈ R.V →
      (∀ φ ∈ S, ‖ev x R.V φ - ev x₀ R.V φ‖ < ε) → ∃ v ∈ ball (0 : Fin g → ℂ) ε₁, normalChart d b R z v = x :=
    fun z hz x e1 e2 e3 => by
      obtain ⟨w, hw, hwx⟩ := hS z (ball_subset_ball (h1.trans hra) hz) x e1 e2 e3
      have hwd : w ∈ ball (0 : Fin g → ℂ) δ := ball_subset_ball (min_le_left _ _) hw
      refine ⟨_, hbB (z, w) (hpair δ z w (ball_subset_ball h3 hz) hwd), ?_⟩
      rw [normalChart]
      simp only [Cl_Ci R (hun z (ball_subset_ball h1 hz)), add_sub_cancel]
      exact hwx
  refine ⟨⟨r, ε₁, hrp, hε₁, h1.trans hra, fun z hz => hpt z (ball_subset_ball h1 hz), hoz.mono (ball_subset_ball h1),
    hCl.mono (ball_subset_ball h1), fun z hz => hun z (ball_subset_ball h1 hz),
    fun z hz v hv => hbA (z, v) (hpair ε₁ z v (ball_subset_ball h2 hz) hv), ?_, S, ε, hε, ?_⟩⟩
  · intro z hz
    obtain ⟨w, hw, hwx⟩ := hS z (ball_subset_ball (h1.trans hra) hz) (ChartUnitSection c X z) (hovU z)
      (hpt z (ball_subset_ball h1 hz)) (hbD z (ball_subset_ball h4 hz))
    have hwa : w ∈ ball (0 : Fin g → ℂ) R.a := ball_subset_ball (min_le_right _ _) hw
    have e1 := sv_psi_eq_add R (ball_subset_ball (h1.trans hra) hz) hwa
    rw [hwx, sv_Uz_eq_add_oz] at e1
    have e2 : w = oz R z := (add_left_cancel e1).symm
    rw [normalChart, map_zero, add_zero, ← e2, hwx]
  · exact hnear
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

def mkP {W : SmallScheme₄} {t : W ⟶ Sp T} (x : W ⟶ X.A) (h : x ≫ X.f = t) : X.Pt t := ⟨x, h⟩

def mM (X : AbS T g) : pullback X.f X.f ⟶ X.A :=
  (X.L.mul (pullback.fst X.f X.f ≫ X.f) ⟨pullback.fst X.f X.f, rfl⟩ ⟨pullback.snd X.f X.f, pullback.condition.symm⟩).1

theorem comp_groupLaw_eq_add {W : SmallScheme₄} {t : W ⟶ Sp T} (x y : X.Pt t) (q : W ⟶ pullback X.f X.f)
    (h1 : q ≫ pullback.fst X.f X.f = x.1) (h2 : q ≫ pullback.snd X.f X.f = y.1) :
    q ≫ mM X = (x + y).1 := by
  have hq : q ≫ pullback.fst X.f X.f ≫ X.f = t := by rw [← Category.assoc, h1]; exact x.2
  have e := X.L.mul_natural (pullback.fst X.f X.f ≫ X.f) t q hq
    ⟨pullback.fst X.f X.f, rfl⟩ ⟨pullback.snd X.f X.f, pullback.condition.symm⟩
  have e1 : schemeHomOverComp q hq ⟨pullback.fst X.f X.f, rfl⟩ = x := Subtype.ext h1
  have e2 : schemeHomOverComp q hq ⟨pullback.snd X.f X.f, pullback.condition.symm⟩ = y := Subtype.ext h2
  rw [e1, e2] at e
  exact congrArg Subtype.val e

theorem mul_hol {D : Set P} (hD : IsOpen D) (t : P → (Sp ℂ ⟶ Sp T)) {Ψ₁ Ψ₂ : P → (Sp ℂ ⟶ X.A)}
    (h₁ : IsHol D Ψ₁) (h₂ : IsHol D Ψ₂) (e₁ : ∀ p ∈ D, Ψ₁ p ≫ X.f = t p) (e₂ : ∀ p ∈ D, Ψ₂ p ≫ X.f = t p)
    (ho : ∀ p ∈ D, t p ≫ spm (algebraMap ℂ T) = 𝟙 _) :
    ∃ Ψ : P → (Sp ℂ ⟶ X.A), IsHol D Ψ ∧ ∀ p (hp : p ∈ D),
      Ψ p = (mkP (Ψ₁ p) (e₁ p hp) + mkP (Ψ₂ p) (e₂ p hp)).1 := by
  classical
  by_cases hne : D.Nonempty
  swap
  · refine ⟨Ψ₁, h₁, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hw : ∀ p (hp : p ∈ D), Ψ₁ p ≫ X.f = Ψ₂ p ≫ X.f := fun p hp => (e₁ p hp).trans (e₂ p hp).symm
  let q : P → (Sp ℂ ⟶ pullback X.f X.f) := fun p =>
    if hp : p ∈ D then pullback.lift (Ψ₁ p) (Ψ₂ p) (hw p hp)
    else pullback.lift (Ψ₁ p₀) (Ψ₂ p₀) (hw p₀ hp₀)
  have hq : ∀ p (hp : p ∈ D), q p = pullback.lift (Ψ₁ p) (Ψ₂ p) (hw p hp) := fun p hp => dif_pos hp
  have hq1 : ∀ p ∈ D, q p ≫ pullback.fst X.f X.f = Ψ₁ p := fun p hp => by
    rw [hq p hp]; exact pullback.lift_fst _ _ _
  have hq2 : ∀ p ∈ D, q p ≫ pullback.snd X.f X.f = Ψ₂ p := fun p hp => by
    rw [hq p hp]; exact pullback.lift_snd _ _ _
  have hqh : IsHol D q := hol_pair X.f X.f (pullback.fst X.f X.f ≫ structureMapSpecComplex X) hD h₁ h₂ (fun p hp => by
    rw [← Category.assoc, hq1 p hp, ← Category.assoc, e₁ p hp, ho p hp]) hq1 hq2
  refine ⟨fun p => q p ≫ mM X, hqh.comp _, fun p hp => ?_⟩
  exact comp_groupLaw_eq_add (mkP (Ψ₁ p) (e₁ p hp)) (mkP (Ψ₂ p) (e₂ p hp)) (q p) (hq1 p hp) (hq2 p hp)

def idP (X : AbS T g) : X.Pt X.f := ⟨𝟙 X.A, Category.id_comp _⟩

def nM (X : AbS T g) (m : ℕ) : X.A ⟶ X.A := (m • idP X).1

theorem comp_nM_eq_nsmul {W : SmallScheme₄} {t : W ⟶ Sp T} (x : X.Pt t) (m : ℕ) : x.1 ≫ nM X m = (m • x).1 := by
  have h := map_nsmul (Pt.res X x.1 x.2) m (idP X)
  have h2 : Pt.res X x.1 x.2 (idP X) = x := Subtype.ext (Category.comp_id _)
  rw [h2] at h
  exact congrArg Subtype.val h
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀}

namespace NormalChartRadii
variable (N : NormalChartRadii d b R)

theorem zr {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r) : z ∈ ball (0 : Fin n → ℂ) R.a :=
  ball_subset_ball N.ra hz
theorem zc {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r) : z ∈ ball (0 : Fin n → ℂ) c.r :=
  ball_subset_ball (N.ra.trans R.le) hz

theorem normalChart_comp_structureMap {z : Fin n → ℂ} {v : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r)
    (hv : v ∈ ball (0 : Fin g → ℂ) N.ρ) : normalChart d b R z v ≫ X.f = spm (c.σ z).toRingHom :=
  R.ovr z (N.zr hz) _ (N.hq z hz v hv)

theorem normalChart_point_mem {z : Fin n → ℂ} {v : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r)
    (hv : v ∈ ball (0 : Fin g → ℂ) N.ρ) : pt (normalChart d b R z v) ∈ R.V :=
  R.mem z (N.zr hz) _ (N.hq z hz v hv)

theorem normalCoordinate_normalChart {z : Fin n → ℂ} {v : Fin g → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r)
    (hv : v ∈ ball (0 : Fin g → ℂ) N.ρ) : kap d b R z (normalChart d b R z v) = v :=
  normalCoordinate_normalChart_of_isUnit R (N.zr hz) (N.hq z hz v hv) (N.unit z hz)

theorem isHolomorphic_normalChart : IsHol (ball 0 N.r ×ˢ ball 0 N.ρ) (fun p : (Fin n → ℂ) × (Fin g → ℂ) => normalChart d b R p.1 p.2) := by
  have hq : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (p.1, oz R p.1 + Cl d b R p.1 p.2))
      (ball 0 N.r ×ˢ ball 0 N.ρ) := by
    refine differentiableOn_fst.prodMk (DifferentiableOn.add ?_ ?_)
    · exact N.differentiableOn_ball.comp differentiableOn_fst fun p hp => hp.1
    · exact (N.Clh.comp differentiableOn_fst fun p hp => hp.1).clm_apply differentiableOn_snd
  exact R.hol.precomp (isOpen_ball.prod isOpen_ball) hq fun p hp => ⟨N.zr hp.1, N.hq p.1 hp.1 p.2 hp.2⟩

theorem near' {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r) {x : Sp ℂ ⟶ X.A}
    (h1 : x ≫ X.f = spm (c.σ z).toRingHom) (h2 : pt x ∈ R.V)
    (h3 : ∀ φ ∈ N.S, ‖ev x R.V φ - ev x₀ R.V φ‖ < N.ε) :
    kap d b R z x ∈ ball (0 : Fin g → ℂ) N.ρ ∧ normalChart d b R z (kap d b R z x) = x := by
  obtain ⟨v, hv, rfl⟩ := N.near z hz x h1 h2 h3
  rw [N.normalCoordinate_normalChart hz hv]
  exact ⟨hv, rfl⟩
end NormalChartRadii

theorem local_law (N : NormalChartRadii d b R) (hU0 : ChartUnitSection c X 0 = x₀) :
    ∃ (r₁ ρ₁ : ℝ) (Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ), 0 < r₁ ∧ 0 < ρ₁ ∧ r₁ ≤ N.r ∧
      ρ₁ ≤ N.ρ ∧ DifferentiableOn ℂ (UncurriedGroupLaw Gm) (D3 r₁ ρ₁) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) r₁, ∀ w ∈ ball (0 : Fin g → ℂ) ρ₁, Gm z 0 w = w) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) r₁, ∀ v ∈ ball (0 : Fin g → ℂ) ρ₁, ∀ w ∈ ball (0 : Fin g → ℂ) ρ₁,
        ∀ (h : normalChart d b R z v ≫ X.f = spm (c.σ z).toRingHom) (h' : normalChart d b R z w ≫ X.f = spm (c.σ z).toRingHom),
          normalChart d b R z (Gm z v w) = (mkP (normalChart d b R z v) h + mkP (normalChart d b R z w) h').1 ∧
          Gm z v w = kap d b R z (mkP (normalChart d b R z v) h + mkP (normalChart d b R z w) h').1) ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) r₁, ∀ φ ∈ N.S, ‖ev (ChartUnitSection c X z) R.V φ - ev x₀ R.V φ‖ < N.ε := by
  let D : Set ((Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) := D3 N.r N.ρ
  have hD : IsOpen D := isOpen_tripleDomain
  have h1 := N.isHolomorphic_normalChart.precomp (φ := fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) => (p.1, p.2.1)) hD
    (by fun_prop) (fun p hp => ⟨hp.1, hp.2.1⟩)
  have h2 := N.isHolomorphic_normalChart.precomp (φ := fun p : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) => (p.1, p.2.2)) hD
    (by fun_prop) (fun p hp => ⟨hp.1, hp.2.2⟩)
  obtain ⟨Pm, hPm, hval⟩ := mul_hol hD (fun p => spm (c.σ p.1).toRingHom) h1 h2
    (fun p hp => N.normalChart_comp_structureMap hp.1 hp.2.1) (fun p hp => N.normalChart_comp_structureMap hp.1 hp.2.2) (fun p _ => by
      have e : (c.σ p.1).toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := by ext x; simp
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e, CommRingCat.ofHom_id, Spec.map_id])
  have hzero : ∀ z ∈ ball (0 : Fin n → ℂ) N.r, ∀ h, mkP (normalChart d b R z 0) h = (0 : X.Pt (spm (c.σ z).toRingHom)) :=
    fun z hz h => Subtype.ext (N.zero z hz)
  have hD0 : ∀ z ∈ ball (0 : Fin n → ℂ) N.r, ((z, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ D :=
    fun z hz => ⟨hz, mem_ball_self N.ρpos, mem_ball_self N.ρpos⟩
  have hPz : ∀ z (hz : z ∈ ball (0 : Fin n → ℂ) N.r), Pm (z, 0, 0) = ChartUnitSection c X z := fun z hz => by
    rw [hval _ (hD0 z hz)]
    simp only [hzero z hz, add_zero]
    rfl
  have h00 : (0 : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ D := hD0 0 (mem_ball_self N.rpos)
  have hP0 : Pm 0 = x₀ := (hPz 0 (mem_ball_self N.rpos)).trans hU0
  have hm0 : (0 : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ {p | p ∈ D ∧ pt (Pm p) ∈ R.V} :=
    ⟨h00, by rw [hP0]; exact R.hx⟩
  have hopen := (hPm R.V 0).1
  have ev1 : ∀ᶠ p in 𝓝 (0 : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)), p ∈ D ∧ pt (Pm p) ∈ R.V :=
    hopen.eventually_mem hm0
  have ev2 : ∀ᶠ p in 𝓝 (0 : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)),
      ∀ φ ∈ N.S, ‖ev (Pm p) R.V φ - ev x₀ R.V φ‖ < N.ε := by
    rw [Filter.eventually_all_finset]
    intro φ _
    have h3 : ContinuousAt (fun p => ev (Pm p) R.V φ) 0 :=
      ((hPm R.V φ).2.differentiableAt ((hPm R.V φ).1.mem_nhds hm0)).continuousAt
    have h5 := (h3.sub (continuousAt_const (y := ev x₀ R.V φ))).tendsto.eventually (ball_mem_nhds _ N.εpos)
    filter_upwards [h5] with p hp
    simp only [Pi.sub_apply, hP0, sub_self, dist_zero_right] at hp
    exact hp
  obtain ⟨ε₀, hε₀, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  set a := min ε₀ (min N.r N.ρ) with ha'
  have ha : 0 < a := lt_min hε₀ (lt_min N.rpos N.ρpos)
  have har : a ≤ N.r := (min_le_right _ _).trans (min_le_left _ _)
  have haρ : a ≤ N.ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ p ∈ D3 (n := n) (g := g) a a, p ∈ ball (0 : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ε₀ := fun p hp => by
    have : p ∈ ball ((0, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ε₀ := by
      rw [← ball_prod_same, ← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) hp.1, ball_subset_ball (min_le_left _ _) hp.2.1,
        ball_subset_ball (min_le_left _ _) hp.2.2⟩
    exact this
  have hinD : D3 (n := n) (g := g) a a ⊆ D := fun p hp => (hb p (hsub p hp)).1.1
  let Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ := fun z v w => kap d b R z (Pm (z, v, w))
  have hover : ∀ p (hp : p ∈ D), Pm p ≫ X.f = spm (c.σ p.1).toRingHom := fun p hp => by
    rw [hval p hp]; exact (_ : X.Pt _).2
  refine ⟨a, a, Gm, ha, ha, har, haρ, ?_, fun z hz w hw => ?_, fun z hz v hv w hw h h' => ?_, fun z hz φ hφ => ?_⟩
  · have hh := kap_diff (d := d) (b := b) R (Ci_diff R N.Clh N.unit) N.differentiableOn_ball (hPm.mono isOpen_tripleDomain hinD)
      (φ := fun p => p.1) differentiableOn_fst (fun p hp => ball_subset_ball har hp.1)
      (fun p hp => (hb p (hsub p hp)).1.2)
    exact hh
  · have hp : ((z, 0, w) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ D :=
      ⟨ball_subset_ball har hz, mem_ball_self N.ρpos, ball_subset_ball haρ hw⟩
    have e := hval _ hp
    simp only [hzero z (ball_subset_ball har hz), zero_add] at e
    change kap d b R z (Pm (z, 0, w)) = w
    rw [e]
    exact N.normalCoordinate_normalChart (ball_subset_ball har hz) (ball_subset_ball haρ hw)
  · have hp : ((z, v, w) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ D3 (n := n) (g := g) a a := ⟨hz, hv, hw⟩
    obtain ⟨-, e⟩ := N.near' (ball_subset_ball har hz) (hover _ (hinD hp)) (hb _ (hsub _ hp)).1.2 (hb _ (hsub _ hp)).2
    have e2 : Pm (z, v, w) = (mkP (normalChart d b R z v) h + mkP (normalChart d b R z w) h').1 := hval _ (hinD hp)
    refine ⟨e.trans e2, ?_⟩
    change kap d b R z (Pm (z, v, w)) = _
    rw [e2]
  · have hp : ((z, 0, 0) : (Fin n → ℂ) × (Fin g → ℂ) × (Fin g → ℂ)) ∈ D3 (n := n) (g := g) a a :=
      ⟨hz, mem_ball_self ha, mem_ball_self ha⟩
    have e := (hb _ (hsub _ hp)).2 φ hφ
    rwa [hPz z (ball_subset_ball har hz)] at e
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀}

theorem fib_ex (N : NormalChartRadii d b R) (Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom)
    {Gm : (Fin n → ℂ) → (Fin g → ℂ) → (Fin g → ℂ) → Fin g → ℂ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ N.ρ)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) N.r)
    (hlaw : ∀ v ∈ ball (0 : Fin g → ℂ) ρ₁, ∀ w ∈ ball (0 : Fin g → ℂ) ρ₁,
      ∀ (h : normalChart d b R z v ≫ X.f = spm (c.σ z).toRingHom) (h' : normalChart d b R z w ≫ X.f = spm (c.σ z).toRingHom),
        Gm z v w = kap d b R z (mkP (normalChart d b R z v) h + mkP (normalChart d b R z w) h').1)
    (hun : ∀ φ ∈ N.S, ‖ev (ChartUnitSection c X z) R.V φ - ev x₀ R.V φ‖ < N.ε) :
    ∃ δ, IsFib Gm ρ₁ z δ (fun w => kap d b R z ((Dz z).ex w)) ∧
      ∀ w ∈ ball (0 : Fin g → ℂ) δ, normalChart d b R z (kap d b R z ((Dz z).ex w)) = (Dz z).ex w := by
  have hH := (Dz z).ex_hol
  have hU : (Dz z).ex 0 = ChartUnitSection c X z := Dz_ex_zero_eq_Uz Dz z
  have hpt0 : pt ((Dz z).ex 0) ∈ R.V := by rw [hU]; exact N.ptU z hz
  have hCi := Ci_diff (d := d) (b := b) R N.Clh N.unit
  have hk0 : kap d b R z ((Dz z).ex 0) = 0 := by
    rw [hU, ← N.zero z hz]
    exact N.normalCoordinate_normalChart hz (mem_ball_self N.ρpos)
  let B : Set (Fin g → ℂ) := {w | w ∈ Set.univ ∧ pt ((Dz z).ex w) ∈ R.V}
  have hB : IsOpen B := (hH R.V 0).1
  have h0B : (0 : Fin g → ℂ) ∈ B := ⟨trivial, hpt0⟩
  have hHB : IsHol B (Dz z).ex := hH.mono hB fun _ _ => trivial
  have hkd : DifferentiableOn ℂ (fun w => kap d b R z ((Dz z).ex w)) B :=
    kap_diff R hCi N.differentiableOn_ball (φ := fun _ => z) hHB (differentiableOn_const _) (fun _ _ => hz) fun w hw => hw.2
  have ev1 : ∀ᶠ w in 𝓝 (0 : Fin g → ℂ), pt ((Dz z).ex w) ∈ R.V := (hB.eventually_mem h0B).mono fun w hw => hw.2
  have ev2 : ∀ᶠ w in 𝓝 (0 : Fin g → ℂ), ∀ φ ∈ N.S, ‖ev ((Dz z).ex w) R.V φ - ev x₀ R.V φ‖ < N.ε := by
    rw [Filter.eventually_all_finset]
    intro φ hφ
    have h3 : ContinuousAt (fun w => ev ((Dz z).ex w) R.V φ) 0 :=
      ((hH R.V φ).2.differentiableAt ((hH R.V φ).1.mem_nhds h0B)).continuousAt
    have h4 := hun φ hφ
    rw [← hU] at h4
    exact (h3.sub continuousAt_const).norm.eventually (gt_mem_nhds h4)
  have ev3 : ∀ᶠ w in 𝓝 (0 : Fin g → ℂ), kap d b R z ((Dz z).ex w) ∈ ball (0 : Fin g → ℂ) ρ₁ := by
    refine ((hkd.differentiableAt (hB.mem_nhds h0B)).continuousAt).eventually ?_
    change ∀ᶠ y in 𝓝 (kap d b R z ((Dz z).ex 0)), y ∈ ball (0 : Fin g → ℂ) ρ₁
    rw [hk0]
    exact ball_mem_nhds _ hρ₁
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and ev3))
  have hov := (Dz z).ex_over
  have hch : ∀ w ∈ ball (0 : Fin g → ℂ) δ, normalChart d b R z (kap d b R z ((Dz z).ex w)) = (Dz z).ex w := fun w hw =>
    (N.near' hz (hov w) (hb w hw).1 (hb w hw).2.1).2
  have hBδ : ball (0 : Fin g → ℂ) δ ⊆ B := fun w hw => ⟨trivial, (hb w hw).1⟩
  refine ⟨δ, ⟨hδ, hkd.mono hBδ, hk0, ?_, fun w hw => (hb w hw).2.2, fun w w' h1 h2 h3 => ?_⟩, hch⟩
  · have h := hasFDerivAt_exp_lieFrameMatrix Dz R (N.ptU z hz)
    have h2 := h.sub_const (sv R (ChartUnitSection c X z))
    have h3 := (LieFrameInverse d b R z).hasFDerivAt.comp (0 : Fin g → ℂ) h2
    refine h3.congr_fderiv ?_
    ext1 v
    exact Ci_Cl R (N.unit z hz) v
  · have e1 := hch w h1
    have e2 := hch w' h2
    have hv := ball_subset_ball hρ (hb w h1).2.2
    have hv' := ball_subset_ball hρ (hb w' h2).2.2
    have hl := hlaw _ (hb w h1).2.2 _ (hb w' h2).2.2 (N.normalChart_comp_structureMap hz hv) (N.normalChart_comp_structureMap hz hv')
    rw [hl]
    have e3 : mkP (normalChart d b R z (kap d b R z ((Dz z).ex w))) (N.normalChart_comp_structureMap hz hv) = (Dz z).exP w :=
      Subtype.ext e1
    have e4 : mkP (normalChart d b R z (kap d b R z ((Dz z).ex w'))) (N.normalChart_comp_structureMap hz hv') = (Dz z).exP w' :=
      Subtype.ext e2
    rw [e3, e4, ← (Dz z).exP_add]
    rfl
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀}

structure NormalChartExpLog (N : NormalChartRadii d b R) (Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom) where
  r : ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  ρ₃ : ℝ
  Ex : (Fin n → ℂ) → (Fin g → ℂ) → Fin g → ℂ
  Lo : (Fin n → ℂ) → (Fin g → ℂ) → Fin g → ℂ
  rpos : 0 < r
  ρ₁pos : 0 < ρ₁
  ρ₂pos : 0 < ρ₂
  ρ₃pos : 0 < ρ₃
  rN : r ≤ N.r
  ρN : ρ₁ ≤ N.ρ
  dEx : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Ex p.1 p.2) (D2 r ρ₂)
  dLo : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Lo p.1 p.2) (D2 r ρ₁)
  mem : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ w ∈ ball (0 : Fin g → ℂ) ρ₂, Ex z w ∈ ball (0 : Fin g → ℂ) ρ₁ ∧ Lo z (Ex z w) = w
  inv : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ v ∈ ball (0 : Fin g → ℂ) ρ₃, v ∈ ball (0 : Fin g → ℂ) ρ₁ ∧
    Lo z v ∈ ball (0 : Fin g → ℂ) ρ₂ ∧ Ex z (Lo z v) = v
  exp_eq_chart : ∀ z ∈ ball (0 : Fin n → ℂ) r, ∀ w ∈ ball (0 : Fin g → ℂ) (ρ₂ / 2), (Dz z).ex w = normalChart d b R z (Ex z w)

theorem ex_ex (N : NormalChartRadii d b R) (Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom) (hU0 : ChartUnitSection c X 0 = x₀) :
    Nonempty (NormalChartExpLog N Dz) := by
  obtain ⟨r₁, ρ₁, Gm, hr₁, hρ₁, hrN, hρN, hGd, hG0, hlaw, hun⟩ := local_law N hU0
  have hF : ∀ z (hz : z ∈ ball (0 : Fin n → ℂ) r₁), ∃ δ, IsFib Gm ρ₁ z δ (fun w => kap d b R z ((Dz z).ex w)) ∧
      ∀ w ∈ ball (0 : Fin g → ℂ) δ, normalChart d b R z (kap d b R z ((Dz z).ex w)) = (Dz z).ex w := fun z hz =>
    fib_ex N Dz hρ₁ hρN (ball_subset_ball hrN hz)
      (fun v hv w hw h h' => (hlaw z hz v hv w hw h h').2) (hun z hz)
  obtain ⟨r₂, ρ₂, ρ₃, ρ₄, Ex, Lo, p1, p2, p3, p4, hr, hρ, dE, dL, hm, hinv, exists_place_above₆, hhom⟩ :=
    exists_uniform_exp_log hGd hr₁ hρ₁ hG0 fun z hz => by
      obtain ⟨δ, H, -⟩ := hF z hz
      exact ⟨δ, _, H⟩
  refine ⟨⟨r₂, ρ₂, ρ₃, ρ₄, Ex, Lo, p1, p2, p3, p4, hr.trans hrN, hρ.trans hρN, dE, dL, hm, hinv, ?_⟩⟩
  intro z hz w hw
  have hz₁ : z ∈ ball (0 : Fin n → ℂ) r₁ := ball_subset_ball hr hz
  have hzN : z ∈ ball (0 : Fin n → ℂ) N.r := ball_subset_ball hrN hz₁
  obtain ⟨δ, H, hch⟩ := hF z hz₁
  have hE := exists_place_above₆ z hz δ _ H
  have hE0 : Ex z 0 = 0 := hE.self_of_nhds.trans H.zero
  have hhalf : ball (0 : Fin g → ℂ) (ρ₃ / 2) ⊆ ball (0 : Fin g → ℂ) ρ₃ := ball_subset_ball (by linarith)
  have hEx1 : ∀ u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2), Ex z u ∈ ball (0 : Fin g → ℂ) ρ₁ := fun u hu =>
    ball_subset_ball hρ (hm z hz u (hhalf hu)).1
  have hExN : ∀ u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2), Ex z u ∈ ball (0 : Fin g → ℂ) N.ρ := fun u hu =>
    ball_subset_ball hρN (hEx1 u hu)
  have hov : ∀ u (hu : u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2)), normalChart d b R z (Ex z u) ≫ X.f = spm (c.σ z).toRingHom :=
    fun u hu => N.normalChart_comp_structureMap hzN (hExN u hu)
  have hmul : ∀ (u : Fin g → ℂ) (hu : u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2)) (j : ℕ),
      (∀ i ≤ j, i • u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2)) →
      normalChart d b R z (Ex z (j • u)) = (j • mkP (normalChart d b R z (Ex z u)) (hov u hu)).1 := fun u hu j => by
    induction j with
    | zero =>
      intro _
      rw [zero_smul, hE0, N.zero z hzN, zero_nsmul]
      rfl
    | succ j ih =>
      intro hall
      have hj := hall j (Nat.le_succ j)
      have e1 := ih fun i hi => hall i (hi.trans (Nat.le_succ j))
      have e2 := hhom z hz _ hj _ hu
      rw [succ_nsmul, e2, ((hlaw z hz₁ _ (hEx1 _ hj) _ (hEx1 _ hu)) (hov _ hj) (hov _ hu)).1]
      have e3 : mkP (normalChart d b R z (Ex z (j • u))) (hov _ hj) = j • mkP (normalChart d b R z (Ex z u)) (hov u hu) :=
        Subtype.ext e1
      rw [e3, succ_nsmul]
  have ev : ∀ᶠ u in 𝓝 (0 : Fin g → ℂ), Ex z u = kap d b R z ((Dz z).ex u) ∧ u ∈ ball (0 : Fin g → ℂ) δ ∧
      u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2) :=
    hE.and (Filter.Eventually.and (ball_mem_nhds _ H.pos) (ball_mem_nhds _ (by linarith)))
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖w‖ / η)
  set m := m₀ + 1 with hmdef
  have hmpos : (0 : ℝ) < m := by positivity
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m₀)
  set u : Fin g → ℂ := (m : ℂ)⁻¹ • w with hu
  have hmu : m • u = w := by
    rw [hu, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hmne, one_smul]
  have hnorm : ‖u‖ = ‖w‖ / m := by
    rw [hu, norm_smul, norm_inv, Complex.norm_natCast]
    ring
  have huη : u ∈ ball (0 : Fin g → ℂ) η := by
    simp only [mem_ball_zero_iff]
    rw [hnorm, div_lt_iff₀ hmpos]
    have h1 : ‖w‖ / η < m := lt_of_lt_of_le hm₀ (by simp [hmdef])
    rw [div_lt_iff₀ hη] at h1
    linarith
  obtain ⟨h1, h2, h3⟩ := hb u huη
  have hall : ∀ i ≤ m, i • u ∈ ball (0 : Fin g → ℂ) (ρ₃ / 2) := fun i hi => by
    have hw' : ‖w‖ < ρ₃ / 2 := by simpa using hw
    simp only [mem_ball_zero_iff]
    have e1 : ‖i • u‖ = i * ‖u‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
    rw [e1, hnorm]
    have e2 : (i : ℝ) * (‖w‖ / m) ≤ ‖w‖ := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi
      rw [mul_div_assoc', div_le_iff₀ hmpos, mul_comm]
      gcongr
    linarith
  have e1 := hmul u h3 m hall
  rw [hmu] at e1
  rw [e1]
  have e2 : mkP (normalChart d b R z (Ex z u)) (hov u h3) = (Dz z).exH u := by
    apply Subtype.ext
    change normalChart d b R z (Ex z u) = (Dz z).ex u
    rw [h1]
    exact hch u h2
  rw [e2, ← map_nsmul, hmu]
  rfl
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀}

theorem ex_global {N : NormalChartRadii d b R} {Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom} (E : NormalChartExpLog N Dz) :
    IsHol (ball 0 E.r ×ˢ Set.univ) (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (Dz p.1).ex p.2) := by
  refine isHol_local fun p₀ hp₀ => ?_
  have hρ2 : 0 < E.ρ₂ / 2 := by linarith [E.ρ₂pos]
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (‖p₀.2‖ / (E.ρ₂ / 2))
  set m := m₀ + 1 with hmdef
  have hmpos : (0 : ℝ) < m := by positivity
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m₀)
  let O : Set ((Fin n → ℂ) × (Fin g → ℂ)) := ball 0 E.r ×ˢ ball 0 (m * (E.ρ₂ / 2))
  have hO : IsOpen O := isOpen_ball.prod isOpen_ball
  have hsc : ∀ w ∈ ball (0 : Fin g → ℂ) (m * (E.ρ₂ / 2)), (m : ℂ)⁻¹ • w ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2) := fun w hw => by
    simp only [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hmpos]
    exact hw
  have hhalf : ball (0 : Fin g → ℂ) (E.ρ₂ / 2) ⊆ ball (0 : Fin g → ℂ) E.ρ₂ := ball_subset_ball (by linarith [E.ρ₂pos])
  have hd : DifferentiableOn ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (p.1, E.Ex p.1 ((m : ℂ)⁻¹ • p.2))) O := by
    refine differentiableOn_fst.prodMk ?_
    exact E.dEx.comp (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => (p.1, (m : ℂ)⁻¹ • p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, hhalf (hsc _ hp.2)⟩
  have hmap : Set.MapsTo (fun p : (Fin n → ℂ) × (Fin g → ℂ) => (p.1, E.Ex p.1 ((m : ℂ)⁻¹ • p.2))) O
      (ball 0 N.r ×ˢ ball 0 N.ρ) := fun p hp =>
    ⟨ball_subset_ball E.rN hp.1, ball_subset_ball E.ρN (E.mem p.1 hp.1 _ (hhalf (hsc _ hp.2))).1⟩
  refine ⟨O, hO, ⟨hp₀.1, ?_⟩, fun p hp => ⟨hp.1, trivial⟩, ?_⟩
  · simp only [mem_ball_zero_iff]
    rw [div_lt_iff₀ hρ2] at hm₀
    exact lt_of_lt_of_le hm₀ (by gcongr; simp [hmdef])
  have hH := (N.isHolomorphic_normalChart.precomp hO hd hmap).comp (nM X m)
  refine hH.congr fun p hp => ?_
  have e1 := E.exp_eq_chart p.1 hp.1 _ (hsc _ hp.2)
  change (Dz p.1).ex p.2 = normalChart d b R p.1 (E.Ex p.1 ((m : ℂ)⁻¹ • p.2)) ≫ nM X m
  rw [← e1]
  have e2 : (Dz p.1).ex ((m : ℂ)⁻¹ • p.2) = ((Dz p.1).exH ((m : ℂ)⁻¹ • p.2)).1 := rfl
  rw [e2, comp_nM_eq_nsmul, ← map_nsmul]
  have e3 : m • ((m : ℂ)⁻¹ • p.2) = p.2 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hmne, one_smul]
  rw [e3]
  rfl
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g}

theorem pt_inj {W : SmallScheme₄} (π : W ⟶ Sp ℂ) {x y : Sp ℂ ⟶ W} (hx : x ≫ π = 𝟙 _) (hy : y ≫ π = 𝟙 _)
    (h : pt x = pt y) : x = y := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hm, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt x)) isOpen_univ
  have hxV : pt x ∈ V := hm
  have hyV : pt y ∈ V := h ▸ hm
  refine eq_of_ev hV hxV hyV fun s => ?_
  let c : ℂ := ev x V s
  let t : Γ(W, V) := s - toSec π V c
  have e1 : ev x V t = 0 := by
    have h1 := ev_add' hxV t (toSec π V c)
    rw [sub_add_cancel, ev_sec π hx hxV] at h1
    exact (add_eq_right.1 h1.symm)
  have e2 : ev y V t = 0 := by
    by_contra hne
    have h1 := (mem_basicOpen hyV t).2 hne
    rw [← h] at h1
    exact (mem_basicOpen hxV t).1 h1 e1
  have h1 := ev_add' hyV t (toSec π V c)
  rw [sub_add_cancel, ev_sec π hy hyV, e2, zero_add] at h1
  exact h1.symm

theorem unit_open (X : AbS T g) : ∃ Wc : X.A.Opens, (∀ (σ : T →ₐ[ℂ] ℂ),
    pt (0 : X.Pt (spm σ.toRingHom)).1 ∉ Wc) ∧ ∀ (σ : T →ₐ[ℂ] ℂ) (x : Sp ℂ ⟶ X.A), x ≫ X.f = spm σ.toRingHom →
      x ≠ (0 : X.Pt (spm σ.toRingHom)).1 → pt x ∈ Wc := by
  let zs : Sp T ⟶ X.A := (0 : X.Pt (𝟙 (Sp T))).1
  have hzs : zs ≫ X.f = 𝟙 _ := (0 : X.Pt (𝟙 (Sp T))).2
  haveI := X.bundle.proper
  haveI : IsProper (zs ≫ X.f) := by rw [hzs]; infer_instance
  haveI : IsProper zs := IsProper.of_comp zs X.f
  have hc : IsClosed (Set.range zs) := by
    have := zs.isClosedMap.isClosed_range
    exact this
  refine ⟨⟨(Set.range zs)ᶜ, hc.isOpen_compl⟩, fun σ h => ?_, fun σ x hx hne => ?_⟩
  · refine h ⟨pt (spm σ.toRingHom), ?_⟩
    rw [zero_pt, pt_comp]
  · rintro ⟨q, hq⟩
    apply hne
    have hq2 : q = pt (spm σ.toRingHom) := by
      have h1 : (zs ≫ X.f) q = q := by rw [hzs]; rfl
      rw [Scheme.Hom.comp_apply, hq, ← pt_comp, hx] at h1
      exact h1.symm
    refine pt_inj (structureMapSpecComplex X) (over_pi hx) (over_pi (0 : X.Pt (spm σ.toRingHom)).2) ?_
    rw [zero_pt, pt_comp, ← hq2]
    exact hq.symm
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀} {N : NormalChartRadii d b R} {Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom}

namespace NormalChartExpLog
variable (E : NormalChartExpLog N Dz)

theorem zN {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) E.r) : z ∈ ball (0 : Fin n → ℂ) N.r :=
  ball_subset_ball E.rN hz

theorem normalChart_exp_zero {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) E.r) : E.Ex z 0 = 0 := by
  have h0 : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2) := mem_ball_self (by linarith [E.ρ₂pos])
  have h0' : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) E.ρ₂ := mem_ball_self E.ρ₂pos
  have e1 := E.exp_eq_chart z hz 0 h0
  rw [Dz_ex_zero_eq_Uz Dz, ← N.zero z (E.zN hz)] at e1
  have hm := ball_subset_ball E.ρN (E.mem z hz 0 h0').1
  have e2 := N.normalCoordinate_normalChart (E.zN hz) hm
  rw [← e1, N.normalCoordinate_normalChart (E.zN hz) (mem_ball_self N.ρpos)] at e2
  exact e2.symm

theorem normalChart_log_zero {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) E.r) : E.Lo z 0 = 0 := by
  have h := (E.mem z hz 0 (mem_ball_self E.ρ₂pos)).2
  rwa [E.normalChart_exp_zero hz] at h

theorem exp_log_eq_normalChart {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) E.r) {v : Fin g → ℂ}
    (hv : v ∈ ball (0 : Fin g → ℂ) E.ρ₃) (h2 : E.Lo z v ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2)) :
    (Dz z).ex (E.Lo z v) = normalChart d b R z v := by
  rw [E.exp_eq_chart z hz _ h2, (E.inv z hz v hv).2.2]

theorem eq_zero_of_exp_eq_zero_of_mem_ball {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) E.r) {u : Fin g → ℂ}
    (hu : u ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2)) (h : (Dz z).exH u = 0) : u = 0 := by
  have h2 : ball (0 : Fin g → ℂ) (E.ρ₂ / 2) ⊆ ball (0 : Fin g → ℂ) E.ρ₂ := ball_subset_ball (by linarith [E.ρ₂pos])
  have e1 := E.exp_eq_chart z hz u hu
  have e2 : (Dz z).ex u = ChartUnitSection c X z := congrArg Subtype.val h
  rw [e2, ← N.zero z (E.zN hz)] at e1
  have hm := ball_subset_ball E.ρN (E.mem z hz u (h2 hu)).1
  have e3 := N.normalCoordinate_normalChart (E.zN hz) hm
  rw [← e1, N.normalCoordinate_normalChart (E.zN hz) (mem_ball_self N.ρpos)] at e3
  have e4 := (E.mem z hz u (h2 hu)).2
  rw [← e3] at e4
  rw [← e4]
  exact E.normalChart_log_zero hz
end NormalChartExpLog

theorem per_ex (E : NormalChartExpLog N Dz) (hU0 : ChartUnitSection c X 0 = x₀) {m : ℕ} (b₀ : Fin m → Fin g → ℂ)
    (hb₀ : ∀ j, (Dz 0).exH (b₀ j) = 0) :
    ∃ (r₄ : ℝ) (lam : Fin m → (Fin n → ℂ) → Fin g → ℂ), 0 < r₄ ∧ r₄ ≤ E.r ∧
      (∀ j, DifferentiableOn ℂ (lam j) (ball 0 r₄)) ∧ (∀ j, lam j 0 = b₀ j) ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) r₄, ∀ j, (Dz z).exH (lam j z) = 0 := by
  have hG := ex_global E
  have h0r : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) E.r := mem_ball_self E.rpos
  have hP : ∀ j, IsHol (ball 0 E.r) (fun z => (Dz z).ex (b₀ j)) := fun j =>
    hG.precomp (φ := fun z => (z, b₀ j)) isOpen_ball (by fun_prop) fun z hz => ⟨hz, trivial⟩
  have hP0 : ∀ j, (Dz 0).ex (b₀ j) = x₀ := fun j => by
    have h1 : (Dz 0).ex (b₀ j) = ChartUnitSection c X 0 := congrArg Subtype.val (hb₀ j)
    rw [h1, hU0]
  have hCi := Ci_diff (d := d) (b := b) R N.Clh N.unit
  have hk0 : ∀ j, kap d b R 0 ((Dz 0).ex (b₀ j)) = 0 := fun j => by
    have h1 : (Dz 0).ex (b₀ j) = ChartUnitSection c X 0 := congrArg Subtype.val (hb₀ j)
    rw [h1, ← N.zero 0 (mem_ball_self N.rpos)]
    exact N.normalCoordinate_normalChart (mem_ball_self N.rpos) (mem_ball_self N.ρpos)
  have hloc : ∀ j, ∃ O : Set (Fin n → ℂ), IsOpen O ∧ (0 : Fin n → ℂ) ∈ O ∧ O ⊆ ball 0 E.r ∧
      (∀ z ∈ O, pt ((Dz z).ex (b₀ j)) ∈ R.V) ∧
      (∀ z ∈ O, ∀ φ ∈ N.S, ‖ev ((Dz z).ex (b₀ j)) R.V φ - ev x₀ R.V φ‖ < N.ε) ∧
      (∀ z ∈ O, kap d b R z ((Dz z).ex (b₀ j)) ∈ ball (0 : Fin g → ℂ) E.ρ₃) ∧
      (∀ z ∈ O, E.Lo z (kap d b R z ((Dz z).ex (b₀ j))) ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2)) ∧
      DifferentiableOn ℂ (fun z => kap d b R z ((Dz z).ex (b₀ j))) O := fun j => by
    let D₁ : Set (Fin n → ℂ) := {z | z ∈ ball 0 E.r ∧ pt ((Dz z).ex (b₀ j)) ∈ R.V}
    have hD₁ : IsOpen D₁ := ((hP j) R.V 0).1
    have h0₁ : (0 : Fin n → ℂ) ∈ D₁ := ⟨h0r, by rw [hP0]; exact R.hx⟩
    have hHD : IsHol D₁ (fun z => (Dz z).ex (b₀ j)) := (hP j).mono hD₁ fun z hz => hz.1
    have hκ : DifferentiableOn ℂ (fun z => kap d b R z ((Dz z).ex (b₀ j))) D₁ :=
      kap_diff R hCi N.differentiableOn_ball (φ := fun z => z) hHD differentiableOn_id (fun z hz => E.zN hz.1) fun z hz => hz.2
    let D₂ : Set (Fin n → ℂ) := D₁ ∩ (fun z => kap d b R z ((Dz z).ex (b₀ j))) ⁻¹' ball 0 E.ρ₃
    have hD₂ : IsOpen D₂ := hκ.continuousOn.isOpen_inter_preimage hD₁ isOpen_ball
    have h0₂ : (0 : Fin n → ℂ) ∈ D₂ := ⟨h0₁, by
      change kap d b R 0 ((Dz 0).ex (b₀ j)) ∈ ball (0 : Fin g → ℂ) E.ρ₃
      rw [hk0]; exact mem_ball_self E.ρ₃pos⟩
    have hν : DifferentiableOn ℂ (fun z => E.Lo z (kap d b R z ((Dz z).ex (b₀ j)))) D₂ :=
      E.dLo.comp (f := fun z => (z, kap d b R z ((Dz z).ex (b₀ j))))
        (differentiableOn_id.prodMk (hκ.mono Set.inter_subset_left))
        fun z hz => ⟨hz.1.1, (E.inv z hz.1.1 _ hz.2).1⟩
    let D₃ : Set (Fin n → ℂ) := D₂ ∩ (fun z => E.Lo z (kap d b R z ((Dz z).ex (b₀ j)))) ⁻¹' ball 0 (E.ρ₂ / 2)
    have hD₃ : IsOpen D₃ := hν.continuousOn.isOpen_inter_preimage hD₂ isOpen_ball
    have h0₃ : (0 : Fin n → ℂ) ∈ D₃ := ⟨h0₂, by
      change E.Lo 0 (kap d b R 0 ((Dz 0).ex (b₀ j))) ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2)
      rw [hk0, E.normalChart_log_zero h0r]; exact mem_ball_self (by linarith [E.ρ₂pos])⟩
    have ev2 : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ φ ∈ N.S, ‖ev ((Dz z).ex (b₀ j)) R.V φ - ev x₀ R.V φ‖ < N.ε := by
      rw [Filter.eventually_all_finset]
      intro φ _
      have h3 : ContinuousAt (fun z => ev ((Dz z).ex (b₀ j)) R.V φ) 0 :=
        (((hP j) R.V φ).2.differentiableAt (((hP j) R.V φ).1.mem_nhds h0₁)).continuousAt
      have h5 := (h3.sub (continuousAt_const (y := ev x₀ R.V φ))).tendsto.eventually (ball_mem_nhds _ N.εpos)
      filter_upwards [h5] with z hz
      simp only [Pi.sub_apply, hP0, sub_self, dist_zero_right] at hz
      exact hz
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hD₃.eventually_mem h0₃).and ev2)
    refine ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun z hz => (hb z hz).1.1.1.1, fun z hz => (hb z hz).1.1.1.2,
      fun z hz => (hb z hz).2, fun z hz => (hb z hz).1.1.2, fun z hz => (hb z hz).1.2, ?_⟩
    exact hκ.mono fun z hz => (hb z hz).1.1.1
  choose O hO h1 h2 h3 h4 h5 h6 h7 using hloc
  have ev : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ j, z ∈ O j :=
    Filter.eventually_all.2 fun j => (hO j).eventually_mem (h1 j)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
  refine ⟨min ε E.r, fun j z => b₀ j - E.Lo z (kap d b R z ((Dz z).ex (b₀ j))), lt_min hε E.rpos, min_le_right _ _,
    fun j => ?_, fun j => ?_, fun z hz j => ?_⟩
  · have hs : ball (0 : Fin n → ℂ) (min ε E.r) ⊆ O j := fun z hz => hb z (ball_subset_ball (min_le_left _ _) hz) j
    refine (differentiableOn_const _).sub ?_
    exact E.dLo.comp (f := fun z => (z, kap d b R z ((Dz z).ex (b₀ j))))
      (differentiableOn_id.prodMk ((h7 j).mono hs))
      fun z hz => ⟨ball_subset_ball (min_le_right _ _) hz, (E.inv _ (h2 j (hs hz)) _ (h5 j z (hs hz))).1⟩
  · change b₀ j - E.Lo 0 (kap d b R 0 ((Dz 0).ex (b₀ j))) = _
    rw [hk0, E.normalChart_log_zero h0r, sub_zero]
  · have hzO := hb z (ball_subset_ball (min_le_left _ _) hz) j
    have hzr := h2 j hzO
    have e1 := N.near' (E.zN hzr) ((Dz z).ex_over _) (h3 j z hzO) (h4 j z hzO)
    have e2 := E.exp_log_eq_normalChart hzr (h5 j z hzO) (h6 j z hzO)
    rw [map_sub, sub_eq_zero]
    apply Subtype.ext
    change (Dz z).ex (b₀ j) = (Dz z).ex _
    rw [e2, e1.2]
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V} {σ₀ : T →ₐ[ℂ] ℂ} {c : Chart T n σ₀} {x₀ : Sp ℂ ⟶ X.A}
  {R : RC c X x₀} {N : NormalChartRadii d b R} {Dz : ∀ z, FibreFrameUniformisation X d b (c.σ z).toRingHom}

theorem local_zero (E : NormalChartExpLog N Dz) {m : ℕ} {b₀ : Fin m → Fin g → ℂ} {lam : Fin m → (Fin n → ℂ) → Fin g → ℂ} {r₄ : ℝ}
    (hr₄ : 0 < r₄) (hr : r₄ ≤ E.r) (hd : ∀ j, DifferentiableOn ℂ (lam j) (ball 0 r₄)) (h0 : ∀ j, lam j 0 = b₀ j)
    (hz : ∀ z ∈ ball (0 : Fin n → ℂ) r₄, ∀ j, (Dz z).exH (lam j z) = 0)
    (hΛ : (Dz 0).Λ = Submodule.span ℤ (Set.range b₀)) (μ : Fin g → ℂ) :
    ∀ᶠ p in 𝓝 (((0 : Fin n → ℂ), μ) : (Fin n → ℂ) × (Fin g → ℂ)), (Dz p.1).exH p.2 = 0 →
      p.2 ∈ Submodule.span ℤ (Set.range fun j => lam j p.1) := by
  have h0r : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) E.r := mem_ball_self E.rpos
  by_cases hμ : μ ∈ (Dz 0).Λ
  · rw [hΛ, Submodule.mem_span_range_iff_exists_fun] at hμ
    obtain ⟨a, ha⟩ := hμ
    have hc : ∀ j, ContinuousAt (lam j) 0 := fun j =>
      ((hd j).differentiableAt (ball_mem_nhds _ hr₄)).continuousAt
    let l : (Fin n → ℂ) → Fin g → ℂ := fun z => ∑ j, a j • lam j z
    have hl : ContinuousAt l 0 := by
      refine tendsto_finset_sum _ fun j _ => ?_
      exact (hc j).const_smul (a j)
    have hl0 : l 0 = μ := by
      simp only [l, h0]
      exact ha
    have hf : ContinuousAt (fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.2 - l p.1) ((0 : Fin n → ℂ), μ) :=
      continuousAt_snd.sub (ContinuousAt.comp_of_eq (g := l) (f := fun p : (Fin n → ℂ) × (Fin g → ℂ) => p.1)
        hl continuousAt_fst rfl)
    have hρ : 0 < E.ρ₂ / 2 := by linarith [E.ρ₂pos]
    have e1 : ∀ᶠ p in 𝓝 (((0 : Fin n → ℂ), μ) : (Fin n → ℂ) × (Fin g → ℂ)), p.2 - l p.1 ∈ ball (0 : Fin g → ℂ) (E.ρ₂ / 2) := by
      refine hf.eventually ?_
      simp only [hl0, sub_self]
      exact ball_mem_nhds _ hρ
    have e2 : ∀ᶠ p in 𝓝 (((0 : Fin n → ℂ), μ) : (Fin n → ℂ) × (Fin g → ℂ)), p.1 ∈ ball (0 : Fin n → ℂ) r₄ :=
      continuousAt_fst.eventually (ball_mem_nhds _ hr₄)
    filter_upwards [e1, e2] with p h1 h2 h3
    have h4 : (Dz p.1).exH (l p.1) = 0 := by
      change (Dz p.1).exH (∑ j, a j • lam j p.1) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, hz p.1 h2, smul_zero]
    have h5 : (Dz p.1).exH (p.2 - l p.1) = 0 := by rw [map_sub, h3, h4, sub_zero]
    have h6 := E.eq_zero_of_exp_eq_zero_of_mem_ball (ball_subset_ball hr h2) h1 h5
    rw [sub_eq_zero.1 h6]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · obtain ⟨Wc, hW1, hW2⟩ := unit_open X
    have hG := ex_global E
    have hne : (Dz 0).ex μ ≠ (0 : X.Pt (spm (c.σ 0).toRingHom)).1 := fun h => hμ (((Dz 0).exH_eq_zero μ).1
      (Subtype.ext h))
    have hm := hW2 (c.σ 0) _ ((Dz 0).ex_over μ) hne
    have hop := (hG Wc 0).1
    have hmem : (((0 : Fin n → ℂ), μ) : (Fin n → ℂ) × (Fin g → ℂ)) ∈
        {p : (Fin n → ℂ) × (Fin g → ℂ) | p ∈ ball 0 E.r ×ˢ Set.univ ∧ pt ((Dz p.1).ex p.2) ∈ Wc} :=
      ⟨⟨h0r, trivial⟩, hm⟩
    filter_upwards [hop.mem_nhds hmem] with p hp h3
    exfalso
    have h4 : (Dz p.1).ex p.2 = (0 : X.Pt (spm (c.σ p.1).toRingHom)).1 := congrArg Subtype.val h3
    have h5 := hp.2
    rw [h4] at h5
    exact hW1 _ h5

theorem lat_eq (E : NormalChartExpLog N Dz) (hU0 : ChartUnitSection c X 0 = x₀) (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ))
    (hΛ : (Dz 0).Λ = Submodule.span ℤ (Set.range b₀)) :
    ∃ (r₅ : ℝ) (lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ), 0 < r₅ ∧ r₅ ≤ E.r ∧
      (∀ j, DifferentiableOn ℂ (lam j) (ball 0 r₅)) ∧
      (∀ z ∈ ball (0 : Fin n → ℂ) r₅, LinearIndependent ℝ (fun j => lam j z)) ∧
      ∀ z ∈ ball (0 : Fin n → ℂ) r₅, (Dz z).Λ = Submodule.span ℤ (Set.range fun j => lam j z) := by
  have hb₀ : ∀ j, (Dz 0).exH (b₀ j) = 0 := fun j =>
    ((Dz 0).exH_eq_zero _).2 (by rw [hΛ]; exact Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨r₄, lam, hr₄, hr, hd, h0, hz⟩ := per_ex E hU0 (fun j => b₀ j) hb₀
  have hloc := fun μ => local_zero E hr₄ hr hd h0 hz hΛ μ
  let Rr : ℝ := ∑ j, (‖b₀ j‖ + 1)
  have ev1 := (isCompact_closedBall (0 : Fin g → ℂ) Rr).eventually_forall_of_forall_eventually
    (x₀ := (0 : Fin n → ℂ)) (P := fun z μ => (Dz z).exH μ = 0 →
      μ ∈ Submodule.span ℤ (Set.range fun j => lam j z)) fun μ _ => hloc μ
  have hc : ∀ j, ContinuousAt (lam j) 0 := fun j =>
    ((hd j).differentiableAt (ball_mem_nhds _ hr₄)).continuousAt
  have ev2 : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), LinearIndependent ℝ (fun j => lam j z) := by
    have hcc : ContinuousAt (fun z j => lam j z) (0 : Fin n → ℂ) := continuousAt_pi.2 hc
    have hop : IsOpen {f : Fin (2 * g) → Fin g → ℂ | LinearIndependent ℝ f} := isOpen_setOf_linearIndependent
    have hm : (fun j => lam j 0) ∈ {f : Fin (2 * g) → Fin g → ℂ | LinearIndependent ℝ f} := by
      have e : (fun j => lam j 0) = b₀ := funext h0
      rw [Set.mem_setOf_eq, e]
      exact b₀.linearIndependent
    exact hcc.eventually (hop.eventually_mem hm)
  have ev3 : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ j, ‖lam j z‖ ≤ ‖b₀ j‖ + 1 := by
    refine Filter.eventually_all.2 fun j => ?_
    have h1 : ‖lam j 0‖ < ‖b₀ j‖ + 1 := by rw [h0]; linarith
    exact ((hc j).norm.eventually (gt_mem_nhds h1)).mono fun z hz' => hz'.le
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and ev3))
  refine ⟨min ε r₄, lam, lt_min hε hr₄, (min_le_right _ _).trans hr, fun j => (hd j).mono
    (ball_subset_ball (min_le_right _ _)), fun z hz' => (hb z (ball_subset_ball (min_le_left _ _) hz')).2.1, ?_⟩
  intro z hz'
  obtain ⟨hQ, hli, hn⟩ := hb z (ball_subset_ball (min_le_left _ _) hz')
  have hz₄ := ball_subset_ball (min_le_right ε r₄) hz'
  apply le_antisymm
  · intro μ hμ
    have hμ0 := ((Dz z).exH_eq_zero μ).2 hμ
    have hcard : Fintype.card (Fin (2 * g)) = Module.finrank ℝ (Fin g → ℂ) := by
      rw [Module.finrank_eq_card_basis b₀]
    have htop := hli.span_eq_top_of_card_eq_finrank' hcard
    let ℬ := Module.Basis.mk hli htop.ge
    have hℬ : ∀ j, ℬ j = lam j z := fun j => Module.Basis.mk_apply hli htop.ge j
    let cf : Fin (2 * g) → ℝ := fun j => ℬ.repr μ j
    have hsum : μ = ∑ j, cf j • lam j z := by
      have := (ℬ.sum_repr μ).symm
      simpa only [hℬ] using this
    let I : Fin g → ℂ := ∑ j, ⌊cf j⌋ • lam j z
    have hI : I ∈ Submodule.span ℤ (Set.range fun j => lam j z) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hμ' : μ - I = ∑ j, Int.fract (cf j) • lam j z := by
      rw [hsum]
      simp only [I, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.fract, sub_smul, Int.cast_smul_eq_zsmul]
    have hIz : (Dz z).exH I = 0 := by
      change (Dz z).exH (∑ j, ⌊cf j⌋ • lam j z) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, hz z hz₄, smul_zero]
    have hK : μ - I ∈ closedBall (0 : Fin g → ℂ) Rr := by
      rw [mem_closedBall_zero_iff, hμ']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      calc Int.fract (cf j) * ‖lam j z‖ ≤ 1 * ‖lam j z‖ := by
            gcongr; exact (Int.fract_lt_one _).le
        _ ≤ ‖b₀ j‖ + 1 := by rw [one_mul]; exact hn j
    have h3 := hQ _ hK (by rw [map_sub, hμ0, hIz, sub_zero])
    have := Submodule.add_mem _ h3 hI
    rwa [sub_add_cancel] at this
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ((Dz z).exH_eq_zero _).1 (hz z hz₄ j)
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.Lie UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints UnitarySimilitudeShimura.HolomorphicSmoothness UnitarySimilitudeShimura.PeR

theorem FD_ex_cast {g : ℕ} {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie} {b : Module.Basis (Fin g) T d.V}
    {σ σ' : T →+* ℂ} (h : σ = σ') (D : FibreFrameUniformisation X d b σ) : (h ▸ D : FibreFrameUniformisation X d b σ').ex = D.ex := by
  subst h; rfl

theorem fibre_any {g : ℕ} {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie} {b : Module.Basis (Fin g) T d.V}
    {σ : T →+* ℂ} (D : FibreFrameUniformisation X d b σ) (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V)
    (H : IsBC σ X Y gA)
    (hT : ∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
      (d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ b' j)).1 ≫ gA = (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ b j)).1) :
    ∃ (e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ D.Λ.toAddSubgroup)) (ℓ : d'.V ≃ₗ[ℂ] (Fin g → ℂ)),
      UnitarySimilitudeShimura.Unif Y.f Y.L g D.Λ e ∧ IsLieDifferentialOfUniformization d' D.Λ e ℓ ∧ (∀ j, ℓ (b' j) = Pi.single j 1) ∧
      ∀ w : Fin g → ℂ, (e.symm (QuotientAddGroup.mk w)).1 ≫ gA = D.ex w := by
  letI : Algebra T ℂ := σ.toAlgebra
  obtain ⟨E', hE⟩ := lieBC_holds T ℂ g X Y gA H d d'
  let b₁ : Module.Basis (Fin g) ℂ d'.V := (Algebra.TensorProduct.basis ℂ b).map E'
  have hb₁ : ∀ j, b₁ j = E' (1 ⊗ₜ b j) := fun j => by simp [b₁]
  letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
  have tw := IsScalarTower.of_algebraMap_eq' (R := T) (S := ℂ) (A := DualNumber ℂ) rfl
  have h1 : ∀ j, (tv d' (b₁ j)).1 ≫ gA = tanPt σ d b j := fun j => by
    rw [hb₁]
    exact @hE (DualNumber ℂ) _ _ _ tw dualNumberIdeal dualNumberIdeal_mul_self e0 (b j)
  obtain ⟨Λ, e, ℓ, hU, hl, hs⟩ := uni_of Y d' b₁
  have h2 : ∀ j, b₁ j = b' j := fun j => by
    have e1 : tv d' (b₁ j) = tv d' (b' j) := by
      apply Subtype.ext
      refine H.pb.hom_ext ((h1 j).trans (hT j).symm) ((tv d' (b₁ j)).2.trans (tv d' (b' j)).2.symm)
    have a1 := tan_of_isLieDifferentialOfUniformization hl (b₁ j)
    have a2 := tan_of_isLieDifferentialOfUniformization hl (b' j)
    rw [e1] at a1
    exact ℓ.injective (tan_unique hU (spm_fstR_comp_tau_eq_E_zero hU d' _) a1 a2)
  obtain ⟨k1, k2⟩ := compare (H₁ := D.H) (H₂ := H) (d₁ := D.d') (d₂ := d') (b₁ := D.b') (b₂ := b₁)
    (fun j => (h1 j).trans (D.hT j).symm) D.hU hU D.hl hl D.hb hs
  subst k2
  refine ⟨e, ℓ, hU, hl, fun j => ?_, fun w => k1 w⟩
  rw [← h2 j]
  exact hs j

theorem per (bc : AbelianSchemeBaseChangeExists) : UnitaryShimuraModels.UniformisationInFamilies := by
  intro T _ _ _ n g _ X d b σ₀
  obtain ⟨c₀, t, ht, hc⟩ := exists_chart_and_separatesTangentVectors T n σ₀
  let Dz : ∀ z, FibreFrameUniformisation X d b (c₀.σ z).toRingHom := fun z => (fd_ex bc _).some
  have hσ : (c₀.σ 0).toRingHom = σ₀.toRingHom := by rw [c₀.ctr]
  let D₀ : FibreFrameUniformisation X d b σ₀.toRingHom := hσ ▸ Dz 0
  have hD₀ : D₀.ex = (Dz 0).ex := FD_ex_cast hσ (Dz 0)
  obtain ⟨R, hsep⟩ := rel_chart σ₀ D₀ c₀ t ht hc
  have hx : D₀.ex 0 = (Dz 0).ex 0 := congrFun hD₀ 0
  have hsep' : ∀ w, (∀ k, fderiv ℂ (fun w' => ev ((Dz 0).ex w') R.V (R.s k)) 0 w = 0) → w = 0 := by
    rw [← hD₀]; exact hsep
  obtain ⟨N⟩ := nonempty_normalChartRadii Dz R hx hsep'
  have hU0 : ChartUnitSection c₀ X 0 = D₀.ex 0 := by rw [hx, Dz_ex_zero_eq_Uz Dz]
  obtain ⟨E⟩ := ex_ex N Dz hU0
  obtain ⟨b₀, hΛ⟩ := (Dz 0).hU.lat
  obtain ⟨r₅, lam, hr₅, hr, hd, hli, hsp⟩ := lat_eq E hU0 b₀ hΛ
  have hrc : r₅ ≤ c₀.r := hr.trans (E.rN.trans (N.ra.trans R.le))
  refine ⟨PeriodChartCalculus.Chart.shrink c₀ r₅ hr₅ hrc, fun z w => (Dz z).ex w, lam, hd, fun U φ => ?_, ?_⟩
  · have hH := (ex_global E).mono (D' := ball 0 r₅ ×ˢ Set.univ) (isOpen_ball.prod isOpen_univ)
      (fun p hp => ⟨ball_subset_ball hr hp.1, trivial⟩)
    have e1 : {p : (Fin n → ℂ) × (Fin g → ℂ) | p.1 ∈ ball 0 r₅ ∧ ⊤ ≤ ((Dz p.1).ex p.2) ⁻¹ᵁ U} =
        {p | p ∈ ball 0 r₅ ×ˢ Set.univ ∧ pt ((Dz p.1).ex p.2) ∈ U} := by
      ext p
      constructor
      · rintro ⟨a, h⟩; exact ⟨⟨a, trivial⟩, (mem_iff _ _).1 h⟩
      · rintro ⟨⟨a, -⟩, h⟩; exact ⟨a, (mem_iff _ _).2 h⟩
    refine ⟨?_, fun p => ev ((Dz p.1).ex p.2) U φ, ?_, fun z w h _ => ev_eq' h φ⟩
    · change IsOpen {p : (Fin n → ℂ) × (Fin g → ℂ) | p.1 ∈ ball 0 r₅ ∧ ⊤ ≤ ((Dz p.1).ex p.2) ⁻¹ᵁ U}
      rw [e1]; exact (hH U φ).1
    · change DifferentiableOn ℂ _ {p : (Fin n → ℂ) × (Fin g → ℂ) | p.1 ∈ ball 0 r₅ ∧ ⊤ ≤ ((Dz p.1).ex p.2) ⁻¹ᵁ U}
      rw [e1]; exact (hH U φ).2
  · intro z hz Y gA d' b' H hT
    have hz' : z ∈ ball (0 : Fin n → ℂ) r₅ := hz
    obtain ⟨e, ℓ, h1, h2, h3, h4⟩ := fibre_any (Dz z) Y gA d' b' H hT
    have hΛz := hsp z hz'
    revert e ℓ h1 h2 h3 h4
    rw [hΛz]
    intro e ℓ h1 h2 h3 h4
    exact ⟨e, ℓ, h1, h2, h3, hli z hz', h4⟩
end UnitarySimilitudeShimura
end
end
