import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.LeftDerivativeBounds
import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.PolynomialFactor
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Pm : Type} {U B : Set E} {S : Set Pm}

theorem isWeightedSmooth_matrix_mul_apply {n : ℕ} (hU : IsOpen U) (hBU : B ⊆ U) {w1 w2 : Pm → ℝ} (h1 : ∀ p ∈ S, 0 ≤ w1 p)
    (h2 : ∀ p ∈ S, 0 ≤ w2 p) {A Bm : E → Pm → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j, IsWeightedSmooth U B S w1 (fun y p => A y p i j)) (hB : ∀ i j, IsWeightedSmooth U B S w2 (fun y p => Bm y p i j)) (i j : Fin n) :
    IsWeightedSmooth U B S (fun p => w1 p * w2 p) (fun y p => (A y p * Bm y p) i j) := by
  simp only [Matrix.mul_apply]
  exact cl_sum hU hBU (fun p hp => mul_nonneg (h1 p hp) (h2 p hp)) _ fun l _ => cl_mul hU hBU h1 (hA i l) (hB l j)

theorem sum_bound {ι : Type} [Fintype ι] (C : ι → ℝ) (i : ι) (h : ∀ i, 0 ≤ C i) : C i ≤ ∑ j, C j :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
end gen

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem du_one_apply (y x' : X.H) (w : X.H × X.H) (σ : X.Φ) (i j : Fin N) :
    X.du y x' 1 w σ i j = (hm (w.2 σ) * (hm (y σ))⁻¹) i j -
      (hm (x' σ) * (hm (y σ))⁻¹ * hm (w.1 σ) * (hm (y σ))⁻¹) i j := by
  simp [Setup.du, ArtinGaloisProofs.GindikinIntegralSplit.u_one]

theorem norm_iteratedFDeriv_du_le {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ B, ∀ x' : X.H, ∀ (w : X.H × X.H) (σ : X.Φ) (i j : Fin N),
      ‖iteratedFDeriv ℝ k (fun y => X.du y x' 1 w σ i j) y‖ ≤ C * (1 + ‖x'‖) * ‖w‖ := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  let S : Set (X.H × (X.H × X.H)) := univ
  let wx : X.H × (X.H × X.H) → ℝ := fun p => 1 + ‖p.1‖
  let ww : X.H × (X.H × X.H) → ℝ := fun p => ‖p.2‖
  have hx0 : ∀ p ∈ S, 0 ≤ wx p := fun p _ => zero_le_one.trans (wt_one X p.1)
  have hw0 : ∀ p ∈ S, 0 ≤ ww p := fun p _ => norm_nonneg _
  have h10 : ∀ p ∈ S, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hI : ∀ (σ : X.Φ) a b, IsWeightedSmooth X.cone B S (fun _ => (1 : ℝ)) (fun y _ => (hm (y σ))⁻¹ a b) :=
    fun σ a b => cl_smooth hU hB hBc (contDiffOn_hm_inv_apply X σ a b)
  have hX : ∀ (σ : X.Φ) a b, IsWeightedSmooth X.cone B S wx (fun _ p => hm (p.1 σ) a b) :=
    fun σ a b => cl_par hx0 (fun p => hm (p.1 σ) a b) 2 (fun p _ => norm_hm_apply_le X p.1 σ a b)
  have hW : ∀ (σ : X.Φ) a b (f : X.H × X.H → X.H), (∀ w, ‖f w‖ ≤ ‖w‖) →
      IsWeightedSmooth X.cone B S ww (fun _ p => hm (f p.2 σ) a b) := fun σ a b f hf =>
    cl_par hw0 (fun p => hm (f p.2 σ) a b) 2 (fun p _ => by
      have h1 := ArtinGaloisProofs.GindikinIntegralSplit.norm_hm_entry_le_two_mul_norm (f p.2 σ) a b
      have h2 : ‖f p.2 σ‖ ≤ ‖f p.2‖ := norm_le_pi_norm (f p.2) σ
      have h3 := hf p.2
      show ‖hm (f p.2 σ) a b‖ ≤ 2 * ‖p.2‖
      linarith)
  have key : ∀ (σ : X.Φ) i j, IsWeightedSmooth X.cone B S (fun p => wx p * ww p)
      (fun y p => (hm (p.2.2 σ) * (hm (y σ))⁻¹) i j -
        (hm (p.1 σ) * (hm (y σ))⁻¹ * hm (p.2.1 σ) * (hm (y σ))⁻¹) i j) := by
    intro σ i j
    have t1 := isWeightedSmooth_matrix_mul_apply hU hBc hw0 h10 (hW σ · · Prod.snd (fun w => norm_snd_le w)) (hI σ) i j
    have t2a := isWeightedSmooth_matrix_mul_apply hU hBc hx0 h10 (hX σ) (hI σ)
    have t2b := isWeightedSmooth_matrix_mul_apply hU hBc (fun p hp => mul_nonneg (hx0 p hp) zero_le_one) hw0 t2a
      (hW σ · · Prod.fst (fun w => norm_fst_le w))
    have t2 := isWeightedSmooth_matrix_mul_apply hU hBc (fun p hp => mul_nonneg (mul_nonneg (hx0 p hp) zero_le_one) (hw0 p hp)) h10 t2b
      (hI σ) i j
    refine cl_sub hU hBc (cl_mono t1 fun p hp => ?_) (cl_mono t2 fun p hp => by simp only [mul_one]; rfl)
    have := wt_one X p.1
    have := hw0 p hp
    simp only [mul_one]
    nlinarith
  choose C hC0 hCb using fun (σ : X.Φ) (i j : Fin N) => (key σ i j).2 k
  refine ⟨∑ σ, ∑ i, ∑ j, C σ i j, Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hC0 σ i j, fun y hy x' w σ i j => ?_⟩
  have e : (fun y => X.du y x' 1 w σ i j) = fun y => (fun y (p : X.H × (X.H × X.H)) =>
      (hm (p.2.2 σ) * (hm (y σ))⁻¹) i j - (hm (p.1 σ) * (hm (y σ))⁻¹ * hm (p.2.1 σ) * (hm (y σ))⁻¹) i j) y (x', w) :=
    funext fun y => du_one_apply X y x' w σ i j
  rw [e]
  have hb := hCb σ i j y hy (x', w) (mem_univ _)
  have hle : C σ i j ≤ ∑ σ, ∑ i, ∑ j, C σ i j :=
    (sum_bound (fun j => C σ i j) j (hC0 σ i)).trans ((sum_bound (fun i => ∑ j, C σ i j) i
      (fun i => Finset.sum_nonneg fun j _ => hC0 σ i j)).trans (sum_bound (fun σ => ∑ i, ∑ j, C σ i j) σ
      (fun σ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 σ i j)))
  calc _ ≤ C σ i j * (wx (x', w) * ww (x', w)) := hb
    _ ≤ (∑ σ, ∑ i, ∑ j, C σ i j) * (wx (x', w) * ww (x', w)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg (hx0 _ (mem_univ _)) (hw0 _ (mem_univ _)))
    _ = _ := by simp only [wx, ww]; ring

end ArtinGaloisProofs.z6ker
