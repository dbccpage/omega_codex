import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.BundledKernel
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

theorem Bd.congr {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {x₀ : E} {S : Set α} {W ρ : α → ℝ} {f g : α → E → F} (hf : Bd U x₀ S W ρ f)
    (h : ∀ y x, f y x = g y x) : Bd U x₀ S W ρ g := by
  have : f = g := funext fun y => funext fun x => h y x
  exact this ▸ hf

theorem contDiffOn_section_fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X.H × X.H → F}
    (hf : ContDiffOn ℝ ∞ f (C2 X)) {x' : X.H} (hx' : x' ∈ X.cone) : ContDiffOn ℝ ∞ (fun x => f (x, x')) X.cone :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx => ⟨hx, hx'⟩

def KernelBoundsAtPoint (s : ℂ) (P : ℕ) (x₀ : X.H) (c : ℝ) : Prop := ∀ k : ℕ,
  ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
    ‖iteratedFDeriv ℝ k (fun y => kc X s y x') x‖ ≤
      C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ L ∧
    ‖fderiv ℝ (fun y' => kc X s x y') x'‖ ≤
      C * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * X.sz x' ^ P * (1 + ‖x'‖) ^ L ∧
    (∀ w σ i j, ‖iteratedFDeriv ℝ k (fun y => X.du y x' 1 w σ i j) x‖ ≤ C * (1 + ‖x'‖) * ‖w‖) ∧
    ∀ b b', ‖iteratedFDeriv ℝ k (fun y => X.Q y x' 1 b b') x‖ ≤ C * X.sz x' ^ P ∧
      ‖fderiv ℝ (fun y' => X.Q x y' 1 b b') x'‖ ≤ C * X.sz x' ^ P

def rho (x' : X.H) : ℝ := 1 + ‖x'‖
def DetExpTraceWeight (s : ℂ) (c : ℝ) (x' : X.H) : ℝ := X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)

theorem rho_ge (x' : X.H) : 1 ≤ rho X x' := le_add_of_nonneg_right (norm_nonneg _)
theorem sz_pos (x' : X.H) : 0 < X.sz x' := by
  unfold Setup.sz
  have : 0 ≤ ∑ σ, ∑ i, ∑ j, ‖(hm (x' σ))⁻¹ i j‖ := by positivity
  positivity
theorem Wk_nonneg (s : ℂ) (c : ℝ) {x' : X.H} (hx' : x' ∈ X.cone) : 0 ≤ DetExpTraceWeight X s c x' :=
  mul_nonneg (Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le _) (Real.exp_pos _).le

section
variable {s : ℂ} {P : ℕ} {x₀ : X.H} {c : ℝ} (hx₀ : x₀ ∈ X.cone) (hK : KernelBoundsAtPoint X s P x₀ c)
include hx₀ hK

theorem derivBounded_kc : Bd X.cone x₀ X.cone (DetExpTraceWeight X s c) (rho X) (fun x' x => kc X s x x') := by
  refine ⟨fun x' hx' => contDiffOn_section_fst X (contDiffOn_kc X s) hx', fun k => ?_⟩
  obtain ⟨C, L, h⟩ := hK k
  exact ⟨C, L, h.mono fun x hx x' hx' => by
    have := (hx x' hx').1
    simpa only [DetExpTraceWeight, rho, mul_assoc] using this⟩

theorem derivBounded_du (w : X.H × X.H) (σ : X.Φ) (i j : Fin N) :
    Bd X.cone x₀ X.cone (fun _ => 1) (rho X) (fun x' x => X.du x x' 1 w σ i j) := by
  refine ⟨fun x' hx' => contDiffOn_section_fst X (matrixContDiffOn_du X w σ i j) hx', fun k => ?_⟩
  obtain ⟨C, L, h⟩ := hK k
  refine ⟨C * ‖w‖, 1, h.mono fun x hx x' hx' => ?_⟩
  have := (hx x' hx').2.2.1 w σ i j
  simp only [rho, pow_one, mul_one]
  linarith [this]

theorem bd_Q (b b' : X.δ) :
    Bd X.cone x₀ X.cone (fun x' => X.sz x' ^ P) (rho X) (fun x' x => X.Q x x' 1 b b') := by
  refine ⟨fun x' hx' => contDiffOn_section_fst X (contDiffOn_Q_entry X b b') hx', fun k => ?_⟩
  obtain ⟨C, L, h⟩ := hK k
  refine ⟨C, 0, h.mono fun x hx x' hx' => ?_⟩
  simpa only [pow_zero, mul_one] using ((hx x' hx').2.2.2 b b').1

theorem bd_det (V : X.ι → X.H × X.H) : Bd X.cone x₀ X.cone (fun _ => 1) (rho X)
    (fun x' x => (Matrix.of fun i j : X.ι => X.du x x' 1 (V i) j.1 j.2.1 j.2.2).det) := by
  have hρ := fun y (_ : y ∈ X.cone) => rho_ge X y
  refine Bd.congr ?_ (fun x' x => (Matrix.det_apply' (Matrix.of fun i j : X.ι => X.du x x' 1 (V i) j.1 j.2.1 j.2.2)).symm)
  refine Bd.sum _ (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx₀ (fun _ _ => zero_le_one) hρ fun τ _ => ?_
  refine (Bd.mul (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx₀ (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) hρ
    (Bd.const (fun _ => ((Equiv.Perm.sign τ : ℤ) : ℂ)) 1
      (fun _ _ => by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]) (fun _ _ => zero_le_one))
    (Bd.derivBounded_prod _ (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx₀ hρ fun i _ => derivBounded_du X hx₀ hK (V (τ i)) i.1 i.2.1 i.2.2)).of_eq
    fun _ _ => mul_one 1
end
end ArtinGaloisProofs.FiberIntegralSmoothness
