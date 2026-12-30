import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.DominatedSums
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem der_int {β : Type} [MeasurableSpace β] (μ : Measure β) (G : RamanujanSelberg.G k r → β → ℂ) (j : ℕ)
    (hm : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, AEStronglyMeasurable (fun b => der d (fun a' => G a' b) a) μ)
    (hdf : ∀ d : List (LieAlgebraBasisIndex k r), d.length < j → ∀ (x : LieAlgebraBasisIndex k r) (a : RamanujanSelberg.G k r) (b : β),
      DifferentiableAt ℝ (fun s : ℝ => der d (fun a' => G a' b) (a * ec x s)) 0)
    (hc : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ b, Continuous fun a => der d (fun a' => G a' b) a)
    (hD : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → ∀ a, ∃ V ∈ 𝓝 a, ∃ Bd : β → ℝ, Integrable Bd μ ∧
      ∀ a' ∈ V, ∀ b, ‖der d (fun a'' => G a'' b) a'‖ ≤ Bd b) :
    ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
      der d (fun a => ∫ b, G a b ∂μ) = (fun a => ∫ b, der d (fun a' => G a' b) a ∂μ) ∧
      Continuous (der d (fun a => ∫ b, G a b ∂μ)) ∧
      (d.length < j → ∀ (x : LieAlgebraBasisIndex k r) (a : RamanujanSelberg.G k r),
        DifferentiableAt ℝ (fun s : ℝ => der d (fun a => ∫ b, G a b ∂μ) (a * ec x s)) 0) := by
  have hder : ∀ d : List (LieAlgebraBasisIndex k r), d.length < j → ∀ (x : LieAlgebraBasisIndex k r) (a : RamanujanSelberg.G k r),
      HasDerivAt (fun s : ℝ => ∫ b, der d (fun a' => G a' b) (a * ec x s) ∂μ)
        (∫ b, der (x :: d) (fun a' => G a' b) a ∂μ) 0 := by
    intro d hl x a
    have hl' : (x :: d).length ≤ j := by simp only [List.length_cons]; omega
    obtain ⟨V, hV, Bd, hBd, hb⟩ := hD d hl.le a
    obtain ⟨V', hV', Bd', hBd', hb'⟩ := hD (x :: d) hl' a
    have hcs : Continuous (fun s : ℝ => a * ec x s) := continuous_const.mul (continuous_ec₃ x)
    have hW : (fun s : ℝ => a * ec x s) ⁻¹' (V ∩ V') ∈ 𝓝 (0 : ℝ) := by
      refine hcs.continuousAt.preimage_mem_nhds ?_
      rw [oneParameterSubgroup_zero₂, mul_one]; exact inter_mem hV hV'
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
    have hin : ∀ s ∈ Metric.ball (0 : ℝ) δ, a * ec x s ∈ V ∧ a * ec x s ∈ V' := fun s hs => hball hs
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have hsd : ∀ b (y : RamanujanSelberg.G k r), HasDerivAt (fun s : ℝ => der d (fun a' => G a' b) (y * ec x s))
        (der (x :: d) (fun a' => G a' b) y) 0 := fun b y => by
      rw [der_cons]; exact (hdf d hl x y b).hasDerivAt
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (x₀ := 0)
      (bound := Bd') (s := Metric.ball (0 : ℝ) δ)
      (F := fun s b => der d (fun a' => G a' b) (a * ec x s))
      (F' := fun s b => der (x :: d) (fun a' => G a' b) (a * ec x s))
      (Metric.ball_mem_nhds 0 hδ) (Eventually.of_forall fun s => hm d hl.le _) ?_ (hm (x :: d) hl' _) ?_ hBd' ?_
    · have e : (∫ b, der (x :: d) (fun a' => G a' b) a ∂μ) = ∫ b, der (x :: d) (fun a' => G a' b) (a * ec x 0) ∂μ := by
        rw [oneParameterSubgroup_zero₂, mul_one]
      rw [e]; exact key.2
    · refine Integrable.mono' hBd (hm d hl.le _) (Eventually.of_forall fun b => ?_)
      exact hb _ (hin 0 h0).1 b
    · exact Eventually.of_forall fun b s hs => hb' _ (hin s hs).2 b
    · refine Eventually.of_forall fun b s _ => ?_
      have := hasDeriv_shift x (fun y => hsd b y) a s
      exact this
  have key : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
      der d (fun a => ∫ b, G a b ∂μ) = (fun a => ∫ b, der d (fun a' => G a' b) a ∂μ) := by
    intro d
    induction d with
    | nil => intro _; rfl
    | cons x d ih =>
      intro hl
      have hlt : d.length < j := by simp only [List.length_cons] at hl; omega
      funext a
      rw [der_cons, ih hlt.le]
      exact (hder d hlt x a).deriv
  intro d hd
  refine ⟨key d hd, ?_, fun hlt x a => ?_⟩
  · rw [key d hd]
    refine continuous_iff_continuousAt.2 fun a => ?_
    obtain ⟨V, hV, Bd, hBd, hb⟩ := hD d hd a
    refine continuousAt_of_dominated (bound := Bd) (Eventually.of_forall fun a' => hm d hd a') ?_ hBd ?_
    · filter_upwards [hV] with a' ha'
      exact Eventually.of_forall fun b => hb a' ha' b
    · exact Eventually.of_forall fun b => (hc d hd b).continuousAt
  · rw [key d hd]
    exact (hder d hlt x a).differentiableAt

end ArtinGaloisProofs.SliceDerivativeRegularity
