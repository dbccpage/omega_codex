import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.DifferentialBounds
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem cst_le (a b : X.δ) : ‖∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ),
    (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun σ _ => by rw [Matrix.one_apply]; split_ifs <;> simp)

theorem Q_bd {n : ℕ} {R : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → MvPolynomial (Fin N × Fin N) ℂ}
    (hQ : ∀ x ∈ X.cone, ∀ x' ∈ X.cone, ∀ a b : X.δ, X.Q x x' 1 a b =
      ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ((∏ σ : X.Φ, ((hm (x σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (x σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) *
        ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)))
    {D : ∀ σ : X.Φ, Fin (X.d σ) → Fin (X.d σ) → ℕ}
    (hD : ∀ σ b a, ∀ (U B : Set X.H) (S : Set X.H) (wt : X.H → ℝ) (v : Fin N × Fin N → X.H → X.H → ℂ),
      IsOpen U → B ⊆ U → (∀ p ∈ S, 1 ≤ wt p) → (∀ i, IsWeightedSmooth U B S wt (v i)) →
      IsWeightedSmooth U B S (fun p => wt p ^ D σ b a) (fun y p => MvPolynomial.eval (fun i => v i y p) (R σ b a)))
    {B : Set X.H} (hB : IsCompact B) (hBc : B ⊆ X.cone) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ B, ∀ x' ∈ X.cone, ∀ a b : X.δ,
      ‖iteratedFDeriv ℝ k (fun y => X.Q y x' 1 a b) y‖ ≤
        C * X.sz x' ^ (N * Fintype.card X.Φ * n + ∑ σ, ∑ b, ∑ a, D σ b a) := by
  have hU := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  have h1 : ∀ x' ∈ X.cone, (1 : ℝ) ≤ 1 + ‖x'‖ := fun x' _ => wt_one X x'
  have hv : ∀ (σ : X.Φ) (q : Fin N × Fin N), IsWeightedSmooth X.cone B X.cone (fun x' : X.H => 1 + ‖x'‖)
      (fun y x' => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) := fun σ q => by
    simpa only [Matrix.mul_apply] using cl_U X hB hBc σ q.1 q.2
  have hfac : ∀ (a b : X.δ) (σ : X.Φ), IsWeightedSmooth X.cone B X.cone (fun x' : X.H => (1 + ‖x'‖) ^ D σ (b σ) (a σ))
      (fun y x' => (hm (y σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ))) := by
    intro a b σ
    have e1 := hD σ (b σ) (a σ) X.cone B X.cone (fun x' => 1 + ‖x'‖)
      (fun q y x' => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) hU hBc h1 (hv σ)
    have e2 : IsWeightedSmooth X.cone B X.cone (fun _ : X.H => (1 : ℝ)) (fun y _ => (hm (y σ)).det ^ n) :=
      cl_smooth hU hB hBc (((contDiff_det_hm X σ).pow n).contDiffOn)
    exact cl_mono (cl_mul hU hBc (fun _ _ => zero_le_one) e2 e1) (fun x' _ => by rw [one_mul])
  have hG : ∀ a b : X.δ, IsWeightedSmooth X.cone B X.cone (fun x' : X.H => (1 + ‖x'‖) ^ (∑ σ, D σ (b σ) (a σ)))
      (fun y x' => ∏ σ : X.Φ, ((hm (y σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) :=
    fun a b => cl_prod hU hBc h1 _ _ (fun σ _ => hfac a b σ)
  choose C hC0 hCb using fun (a b : X.δ) => (hG a b).2 k
  have hCs : 0 ≤ ∑ a, ∑ b, C a b := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 a b
  refine ⟨(N.factorial : ℝ) ^ (Fintype.card X.Φ * n) * ∑ a, ∑ b, C a b, by positivity,
    fun y hy x' hx' a b => ?_⟩
  have hyc := hBc hy
  set c0 : ℂ := ((∏ σ : X.Φ, (hm (x' σ)).det) ^ n)⁻¹ * ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ),
    (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ) with hc0
  have heq : (fun y => X.Q y x' 1 a b) =ᶠ[𝓝 y] c0 • (fun y => ∏ σ : X.Φ, ((hm (y σ)).det ^ n *
      MvPolynomial.eval (fun q => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) :=
    Filter.eventually_of_mem (hU.mem_nhds hyc) (fun z hz => by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [hQ z hz x' hx' a b, hc0]; ring)
  have hcd := (((hG a b).1 x' hx').contDiffAt (hU.mem_nhds hyc)).of_le (le_inf k)
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_const_smul_apply hcd, norm_smul]
  have hsz1 := one_le_sz X x'
  have hc0b : ‖c0‖ ≤ (N.factorial : ℝ) ^ (Fintype.card X.Φ * n) * X.sz x' ^ (N * Fintype.card X.Φ * n) := by
    rw [hc0, norm_mul, ← inv_pow, norm_pow]
    have e1 := pow_le_pow_left₀ (norm_nonneg _) (inv_det_bd X x') n
    have e2 := cst_le X a b
    calc ‖(∏ σ : X.Φ, (hm (x' σ)).det)⁻¹‖ ^ n * ‖∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ),
          (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ)‖
        ≤ ((N.factorial : ℝ) ^ Fintype.card X.Φ * X.sz x' ^ (N * Fintype.card X.Φ)) ^ n * 1 :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_one, mul_pow, ← pow_mul, ← pow_mul]
  have he : ∑ σ, D σ (b σ) (a σ) ≤ ∑ σ, ∑ b, ∑ a, D σ b a :=
    Finset.sum_le_sum fun σ _ => (Finset.single_le_sum (f := fun a => D σ (b σ) a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (a σ))).trans (Finset.single_le_sum (f := fun b => ∑ a, D σ b a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (b σ)))
  have hw : (1 + ‖x'‖) ^ (∑ σ, D σ (b σ) (a σ)) ≤ X.sz x' ^ (∑ σ, ∑ b, ∑ a, D σ b a) :=
    (pow_le_pow_left₀ (zero_le_one.trans (wt_one X x')) (le_sz X x') _).trans (pow_le_pow_right₀ hsz1 he)
  have hGb := hCb a b y hy x' hx'
  have hCle : C a b ≤ ∑ a, ∑ b, C a b :=
    (sum_bound (fun b => C a b) b (hC0 a)).trans (sum_bound (fun a => ∑ b, C a b) a
      (fun a => Finset.sum_nonneg fun b _ => hC0 a b))
  calc ‖c0‖ * ‖iteratedFDeriv ℝ k (fun y => ∏ σ : X.Φ, ((hm (y σ)).det ^ n *
        MvPolynomial.eval (fun q => (hm (x' σ) * (hm (y σ))⁻¹) q.1 q.2) (R σ (b σ) (a σ)))) y‖
      ≤ ((N.factorial : ℝ) ^ (Fintype.card X.Φ * n) * X.sz x' ^ (N * Fintype.card X.Φ * n)) *
          ((∑ a, ∑ b, C a b) * X.sz x' ^ (∑ σ, ∑ b, ∑ a, D σ b a)) := by
        refine mul_le_mul hc0b (hGb.trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul hCle hw (by positivity) hCs
    _ = _ := by rw [pow_add]; ring

end ArtinGaloisProofs.z6ker
