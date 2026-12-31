import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.GammaDuplication

open Filter Complex Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ParameterGodementJacquet

theorem arch (hdvR : RealGammaQuotientDeterminesEntries) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) {ι ι' : Type} [Fintype ι] [Fintype ι'] (hcard : Fintype.card ι' = Fintype.card ι) (x : ι → CharacterEntry)
    (hx : ∀ τ, ((x τ).1 = 0 ∨ (x τ).1 = 1) ∧ (x τ).2.re = 0) (H1 H1' Hη Hη' : ℂ → ℂ)
    (d1 : Differentiable ℂ H1) (d1' : Differentiable ℂ H1') (dη : Differentiable ℂ Hη) (dη' : Differentiable ℂ Hη')
    (n1 : ∃ s, H1 s ≠ 0) (n1' : ∃ s, H1' s ≠ 0) (nη : ∃ s, Hη s ≠ 0) (nη' : ∃ s, Hη' s ≠ 0)
    (c1 b1 cη bη cK bK : ℂ) (hc1 : c1 ≠ 0) (hcη : cη ≠ 0) (hcK : cK ≠ 0)
    (f1 : ∀ s, H1 s * ∏ _i : ι, GaussianGammaProductRight ℝ ([(0, 0)] : List CharacterEntry) s = c1 * exp (b1 * s) * H1' (1 - s) * ∏ _i : ι, GaussianGammaProductLeft ℝ ([(0, 0)] : List CharacterEntry) s)
    (fη : ∀ s, Hη s * ∏ i : ι, GaussianGammaProductRight ℝ ([x i] : List CharacterEntry) s = cη * exp (bη * s) * Hη' (1 - s) * ∏ i : ι, GaussianGammaProductLeft ℝ ([x i] : List CharacterEntry) s)
    (fK : ∀ s, H1 s * Hη s * ∏ _w : ι', GaussianGammaProductRight ℂ ([(0, 0)] : List CharacterEntry) s = cK * exp (bK * s) * (H1' (1 - s) * Hη' (1 - s)) * ∏ _w : ι', GaussianGammaProductLeft ℂ ([(0, 0)] : List CharacterEntry) s) :
    ∀ τ, x τ = (1, 0) := by
  set d := Fintype.card ι with hd
  simp only [Multiset.coe_singleton, Finset.prod_const, Finset.card_univ, hcard, ← hd] at f1 fη fK
  have h1s : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have sw : ∀ {f : ℂ → ℂ}, (∃ s, f s ≠ 0) → ∃ s, f (1 - s) ≠ 0 := fun ⟨s, hs⟩ => ⟨1 - s, by rwa [sub_sub_cancel]⟩
  have DL : ∀ (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry), Differentiable ℂ (GaussianGammaProductLeft 𝕜 L) := fun 𝕜 _ L => (heb 𝕜 L).1
  have DR : ∀ (𝕜 : Type) [RCLike 𝕜] (L : Multiset CharacterEntry), Differentiable ℂ (GaussianGammaProductRight 𝕜 L) := fun 𝕜 _ L => (heb 𝕜 L).2.1
  have DXL : Differentiable ℂ fun s => ∏ i : ι, GaussianGammaProductLeft ℝ {x i} s := Differentiable.fun_finsetProd fun i _ => DL ℝ _
  have DXR : Differentiable ℂ fun s => ∏ i : ι, GaussianGammaProductRight ℝ {x i} s := Differentiable.fun_finsetProd fun i _ => DR ℝ _
  have eK : Differentiable ℂ fun s : ℂ => cK * exp (bK * s) := by fun_prop
  have e1η : Differentiable ℂ fun s : ℂ => c1 * cη * (exp (b1 * s) * exp (bη * s)) := by fun_prop
  set Z : ℂ → ℂ := fun s => cK * exp (bK * s) * GaussianGammaProductLeft ℂ {(0, 0)} s ^ d * GaussianGammaProductRight ℝ {(0, 0)} s ^ d * (∏ i : ι, GaussianGammaProductRight ℝ {x i} s) -
    c1 * cη * (exp (b1 * s) * exp (bη * s)) * GaussianGammaProductRight ℂ {(0, 0)} s ^ d * GaussianGammaProductLeft ℝ {(0, 0)} s ^ d * (∏ i : ι, GaussianGammaProductLeft ℝ {x i} s) with hZ
  have dZ : Differentiable ℂ Z :=
    (((eK.mul ((DL ℂ _).pow d)).mul ((DR ℝ _).pow d)).mul DXR).sub (((e1η.mul ((DR ℂ _).pow d)).mul ((DL ℝ _).pow d)).mul DXL)
  have z0 : ∀ s, H1 s * (Hη s * (H1' (1 - s) * (Hη' (1 - s) * Z s))) = 0 := by
    intro s
    rw [hZ]; beta_reduce
    linear_combination (-(H1 s * GaussianGammaProductRight ℝ {(0, 0)} s ^ d * (Hη s * ∏ i : ι, GaussianGammaProductRight ℝ {x i} s))) * fK s +
      (H1 s * Hη s * GaussianGammaProductRight ℂ {(0, 0)} s ^ d * (Hη s * ∏ i : ι, GaussianGammaProductRight ℝ {x i} s)) * f1 s +
      (H1 s * Hη s * GaussianGammaProductRight ℂ {(0, 0)} s ^ d * (c1 * exp (b1 * s) * H1' (1 - s) * GaussianGammaProductLeft ℝ {(0, 0)} s ^ d)) * fη s
  have dA := (dη'.comp h1s).mul dZ
  have dB := (d1'.comp h1s).mul dA
  have dC := dη.mul dB
  have z1 := cancel d1 dC n1 z0
  have z2 := cancel dη dB nη z1
  have z3 := cancel (d1'.comp h1s) dA (sw n1') z2
  have z4 : ∀ s, Z s = 0 := cancel (dη'.comp h1s) dZ (sw nη') z3
  set W : ℂ → ℂ := fun s => cK * exp (bK * s) * GaussianGammaProductRight ℝ {(0, 0)} s ^ d * (∏ i : ι, GaussianGammaProductRight ℝ {x i} s) * GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s ^ d -
    c1 * cη * (exp (b1 * s) * exp (bη * s)) * I ^ d * GaussianGammaProductRight ℝ {(0, 0), (1, 0)} s ^ d * GaussianGammaProductLeft ℝ {(0, 0)} s ^ d * (∏ i : ι, GaussianGammaProductLeft ℝ {x i} s) with hW
  have dW : Differentiable ℂ W :=
    (((eK.mul ((DR ℝ _).pow d)).mul DXR).mul ((DL ℝ _).pow d)).sub
      ((((e1η.mul (differentiable_const _)).mul ((DR ℝ _).pow d)).mul ((DL ℝ _).pow d)).mul DXL)
  have w0 : ∀ s, GaussianGammaProductLeft ℂ {(0, 0)} s ^ d * W s = 0 := by
    intro s
    have hdup : GaussianGammaProductRight ℂ {(0, 0)} s ^ d * GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s ^ d = I ^ d * (GaussianGammaProductLeft ℂ {(0, 0)} s ^ d * GaussianGammaProductRight ℝ {(0, 0), (1, 0)} s ^ d) := by
      rw [← mul_pow, dup, mul_pow, mul_pow]
    have := z4 s
    rw [hZ] at this; beta_reduce at this
    rw [hW]; beta_reduce
    linear_combination (GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s ^ d) * this +
      (c1 * cη * (exp (b1 * s) * exp (bη * s)) * GaussianGammaProductLeft ℝ {(0, 0)} s ^ d * (∏ i : ι, GaussianGammaProductLeft ℝ {x i} s)) * hdup
  have w1 : ∀ s, W s = 0 := cancel ((DL ℂ _).pow d) dW (by obtain ⟨s, hs⟩ := exists_EL_complex_ne_zero; exact ⟨s, pow_ne_zero _ hs⟩) w0
  have hId : (I : ℂ) ^ d ≠ 0 := pow_ne_zero _ I_ne_zero
  have hRR := hdvR (d • {(0, 0), (1, 0)}) (d • {(0, 0)} + ∑ i : ι, {x i}) (cK / (c1 * cη * I ^ d)) (bK - b1 - bη)
    (div_ne_zero hcK (mul_ne_zero (mul_ne_zero hc1 hcη) hId)) (by
      intro y hy
      rcases Multiset.mem_add.1 hy with hy | hy
      · have := Multiset.mem_of_mem_nsmul hy
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
        rcases this with rfl | rfl <;> norm_num
      · rcases Multiset.mem_add.1 hy with hy | hy
        · have := Multiset.mem_of_mem_nsmul hy
          simp only [Multiset.mem_singleton] at this
          subst this; norm_num
        · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hy
          rw [Multiset.mem_singleton] at hi
          subst hi
          exact ⟨(hx i).1, by rw [(hx i).2]; norm_num⟩) (by
      intro s
      rw [ER_nsmul_eq_pow, EL_nsmul_eq_pow, EL_multiset_add, ER_multiset_add, EL_nsmul_eq_pow, ER_nsmul_eq_pow, EL_sum_eq_prod₂, ER_sum_eq_prod₃]
      have := w1 s
      rw [hW] at this; beta_reduce at this
      have hexp : exp ((bK - b1 - bη) * s) * (exp (b1 * s) * exp (bη * s)) = exp (bK * s) := by
        rw [← exp_add, ← exp_add]; ring_nf
      have hne : c1 * cη * I ^ d ≠ 0 := mul_ne_zero (mul_ne_zero hc1 hcη) hId
      have hee : exp (b1 * s) * exp (bη * s) ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
      refine mul_left_cancel₀ (mul_ne_zero hne hee) ?_
      rw [← hexp] at this
      have hq : c1 * cη * I ^ d * (cK / (c1 * cη * I ^ d)) = cK := mul_div_cancel₀ _ hne
      linear_combination (-1 : ℂ) * this - (exp (b1 * s) * exp (bη * s) * exp ((bK - b1 - bη) * s) * GaussianGammaProductLeft ℝ {(0, 0), (1, 0)} s ^ d *
        GaussianGammaProductRight ℝ {(0, 0)} s ^ d * ∏ i : ι, GaussianGammaProductRight ℝ {x i} s) * hq)
  have hsum : ∑ i : ι, ({x i} : Multiset CharacterEntry) = d • {(1, 0)} := by
    have e : (d • ({(0, 0), (1, 0)} : Multiset CharacterEntry)) = d • {(0, 0)} + d • {(1, 0)} := by
      rw [← nsmul_add]; rfl
    rw [e] at hRR
    exact (add_left_cancel hRR).symm
  intro τ
  have : x τ ∈ ∑ i : ι, ({x i} : Multiset CharacterEntry) := Multiset.mem_sum.2 ⟨τ, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  rw [hsum] at this
  exact Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul this)
end GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter
