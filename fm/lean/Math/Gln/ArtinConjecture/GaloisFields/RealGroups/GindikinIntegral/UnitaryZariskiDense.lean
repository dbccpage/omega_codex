import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.SchurLemma
set_option autoImplicit false
open Matrix Complex MvPolynomial
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

theorem circle_infinite : {z : ℂ | z * starRingEnd ℂ z = 1}.Infinite := by
  let f : ℝ → ℂ := fun t => (1 + t * I) / (1 - t * I)
  have hne : ∀ t : ℝ, (1 - t * I : ℂ) ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
  have hinj : Function.Injective f := by
    intro t s h
    simp only [f] at h
    rw [div_eq_div_iff (hne t) (hne s)] at h
    have := congrArg Complex.im h
    simp at this
    linarith
  refine Set.infinite_of_injective_forall_mem hinj fun t => ?_
  simp only [Set.mem_ofPred_eq, f, map_div₀, map_add, map_sub, map_one, map_mul, conj_ofReal, conj_I]
  rw [div_mul_div_comm, div_eq_one_iff_eq]
  · ring
  · rw [mul_ne_zero_iff]; refine ⟨hne t, ?_⟩
    intro h; have := congrArg Complex.re h; simp at this

theorem torus_zero {N : ℕ} (Q : MvPolynomial (Fin N × Fin N) ℂ)
    (hQ : ∀ u : Matrix (Fin N) (Fin N) ℂ, u * uᴴ = 1 → eval (fun x => u x.1 x.2) Q = 0)
    (a b : Matrix (Fin N) (Fin N) ℂ) (ha : a * aᴴ = 1) (hb : b * bᴴ = 1) (z : Fin N → ℂ) :
    eval (fun x => (a * diagonal z * b) x.1 x.2) Q = 0 := by
  set Q' : MvPolynomial (Fin N) ℂ := bind₁ (fun x : Fin N × Fin N => ∑ k, C (a x.1 k * b k x.2) * X k) Q
  have hev : ∀ z : Fin N → ℂ, eval z Q' = eval (fun x => (a * diagonal z * b) x.1 x.2) Q := by
    intro z
    simp only [Q']
    rw [hom_bind₁]
    have hc : (eval z).comp C = RingHom.id ℂ := by ext; simp
    rw [hc]
    show eval _ Q = eval _ Q
    congr 2
    funext x
    simp only [map_sum, map_mul, eval_C, eval_X]
    rw [mul_apply]
    simp only [mul_diagonal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h0 : Q' = 0 := by
    refine funext_set (fun _ => {z : ℂ | z * starRingEnd ℂ z = 1}) (fun _ => circle_infinite) fun y hy => ?_
    rw [hev, map_zero]
    apply hQ
    have hD : diagonal y * (diagonal y)ᴴ = 1 := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact hy i (Set.mem_univ i)
    rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, mul_assoc, ← mul_assoc b, hb, one_mul, ← mul_assoc a,
      ← mul_assoc (a * diagonal y), mul_assoc a, hD, mul_one, ha]
  rw [← hev, h0, map_zero]

theorem unitary_dense {N : ℕ} (Q : MvPolynomial (Fin N × Fin N) ℂ)
    (hQ : ∀ u : Matrix (Fin N) (Fin N) ℂ, u * uᴴ = 1 → eval (fun x => u x.1 x.2) Q = 0)
    (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det ≠ 0) : eval (fun x => g x.1 x.2) Q = 0 := by
  have hU : IsUnit g := (isUnit_iff_isUnit_det g).2 (isUnit_iff_ne_zero.2 hg)
  have hH : (star g * 1 * g).PosDef := (hU.posDef_star_left_conjugate_iff).2 PosDef.one
  obtain ⟨V, lam, hspec, hpos⟩ : ∃ (V : unitaryGroup (Fin N) ℂ) (lam : Fin N → ℝ),
      star g * 1 * g = (V : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star (V : Matrix (Fin N) (Fin N) ℂ) ∧
      ∀ i, 0 < lam i := by
    refine ⟨hH.1.eigenvectorUnitary, hH.1.eigenvalues, ?_, hH.eigenvalues_pos⟩
    have h := hH.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set z : Fin N → ℂ := fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
  have hz : ∀ i, z i ≠ 0 := fun i => by
    simp only [z, ne_eq, ofReal_eq_zero]; exact (Real.sqrt_pos.2 (hpos i)).ne'
  have hVV : (V : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.mul_star_self_of_mem V.2
  have hVV' : star (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.star_mul_self_of_mem V.2
  set a := g * (V : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => (z i)⁻¹)
  set b := star (V : Matrix (Fin N) (Fin N) ℂ)
  have hdz : diagonal (fun i => (z i)⁻¹) * diagonal z = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hz i)
  have hg' : a * diagonal z * b = g := by
    simp only [a, b]; rw [mul_assoc g, mul_assoc g, mul_assoc (V : Matrix (Fin N) (Fin N) ℂ), hdz, mul_one, mul_assoc, hVV, mul_one]
  have hb : b * bᴴ = 1 := by simp only [b]; rw [← star_eq_conjTranspose, star_star, hVV']
  set Kinv := (V : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)⁻¹) * star (V : Matrix (Fin N) (Fin N) ℂ)
  have hHK : (star g * 1 * g) * Kinv = 1 := by
    rw [hspec]
    simp only [Kinv]
    have hd : (diagonal fun i => ((lam i : ℝ) : ℂ)) * diagonal (fun i => ((lam i : ℝ) : ℂ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      exact mul_inv_cancel₀ (by exact_mod_cast (hpos i).ne')
    calc (V : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star (V : Matrix (Fin N) (Fin N) ℂ) *
          ((V : Matrix (Fin N) (Fin N) ℂ) * diagonal (fun i => ((lam i : ℝ) : ℂ)⁻¹) * star (V : Matrix (Fin N) (Fin N) ℂ))
        = (V : Matrix (Fin N) (Fin N) ℂ) * (diagonal (fun i => ((lam i : ℝ) : ℂ)) * (star (V : Matrix (Fin N) (Fin N) ℂ) *
          (V : Matrix (Fin N) (Fin N) ℂ)) * diagonal (fun i => ((lam i : ℝ) : ℂ)⁻¹)) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV', mul_one, hd, mul_one, hVV]
  have hdiag : diagonal (fun i => (z i)⁻¹) * (diagonal (fun i => (z i)⁻¹))ᴴ =
      diagonal (fun i => ((lam i : ℝ) : ℂ)⁻¹) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]; congr 1; funext i
    simp only [z, Pi.star_apply, star_inv₀, Complex.star_def, conj_ofReal]
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (hpos i).le]
  have ha : a * aᴴ = 1 := by
    have h2 : star g * (g * Kinv) = 1 := by rw [← hHK]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have h3 : g * Kinv * star g = 1 := mul_eq_one_comm.1 h2
    have h4 : a * aᴴ = g * ((V : Matrix (Fin N) (Fin N) ℂ) * ((diagonal (fun i => (z i)⁻¹) *
        (diagonal (fun i => (z i)⁻¹))ᴴ) * ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ * gᴴ))) := by
      simp only [a, conjTranspose_mul, Matrix.mul_assoc]
    rw [h4, hdiag, ← h3]
    simp only [Kinv, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [← hg']
  exact torus_zero Q hQ a b ha hb z

theorem unitaryZariskiDense_holds : UnitaryZariskiDense := by
  intro N d w ξ' hw M hM g
  obtain ⟨⟨m, P, hP⟩, -, -⟩ := hw
  set Q : Fin d → Fin d → MvPolynomial (Fin N × Fin N) ℂ := fun i j => ∑ l, (P i l * C (M l j) - C (M i l) * P l j)
  have hQg : ∀ (h : GL (Fin N) ℂ) i j, eval (fun x => h.val x.1 x.2) (Q i j) =
      h.val.det ^ m * ((ξ' h * M) i j - (M * ξ' h) i j) := by
    intro h i j
    simp only [Q, map_sum, map_sub, map_mul, eval_C, ← hP, mul_apply]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hgd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  ext i j
  have hz : eval (fun x => g.val x.1 x.2) (Q i j) = 0 := by
    refine unitary_dense (Q i j) (fun u hu => ?_) g.val hgd
    have hud : u.det ≠ 0 := by
      intro h; have := congrArg Matrix.det hu; rw [det_mul, h, zero_mul, det_one] at this; exact zero_ne_one this
    have h1 := hQg (GeneralLinearGroup.mkOfDetNeZero u hud) i j
    rw [hM _ hu, sub_self, mul_zero] at h1
    exact h1
  rw [hQg g i j] at hz
  exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hgd))

theorem schurU_holds : SchurU := schurU_of unitaryZariskiDense_holds

end ArtinGaloisProofs.GindikinIntegralSplit
