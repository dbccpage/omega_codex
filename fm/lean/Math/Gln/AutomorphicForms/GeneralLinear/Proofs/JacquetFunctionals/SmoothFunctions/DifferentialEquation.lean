import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InfinitesimalEquivariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetDifferentialEquation
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.NilpotentTaylorExpansion GeneralLinearForms.Proofs₂.ElementaryMatrixExponentials GeneralLinearForms.Proofs₂.JacquetUnipotentEquivariance GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem hasDerivAt_functional_translate_exp_zero (hk1d : InducedSpaceStability) (h3 : SmoothNormPolynomialGrowth) (h5 : SquareZeroTaylorFormula) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (hC : Ctk (NormalisedPrincipalSeries M) l) (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries M)
    (X : Matrix (Fin n) (Fin n) 𝕜) (hX2 : X * X = 0) (hXe : ∀ i j, ‖X i j‖ ≤ 1) : HasDerivAt (fun t : ℝ => l (fun x => f (x * ex ((t : 𝕜) • X)))) (l (li X f)) 0 := by
  obtain ⟨N, C, hN⟩ := hC
  obtain ⟨A, hA⟩ := h5 𝕜 n M 0 N
  obtain ⟨_, _, hk⟩ := h3 𝕜 n M 0 (N + 2)
  obtain ⟨B, hB⟩ := (hk M (fun i _ => by simp) f hf).1
  refine deriv_of_sq _ _ (C * (A * B)) fun t ht => ?_
  have h1 := (hA M (fun i _ => by simp) f hf B X t hX2 hXe ht hB).2
  have hm : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) ∈ NormalisedPrincipalSeries (n := n) M := by
    have e : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) = (-(t : ℂ)) • li X f + ((-1 : ℂ) • f + fun x => f (x * ex ((t : 𝕜) • X))) := by
      funext x; simp; ring
    rw [e]
    exact (hk1d 𝕜 n M _ _ ((hk1d 𝕜 n M f f hf hf).2.1 X) ((hk1d 𝕜 n M _ _ hf ((hk1d 𝕜 n M f f hf hf).2.2.2.2 _)).1 (-1))).1 _
  have h2 := hN _ hm _ h1
  have e0 : ex (((0 : ℝ) : 𝕜) • X) = 1 := by
    apply Units.ext
    have : (ex (((0 : ℝ) : 𝕜) • X)).val = NormedSpace.exp (((0 : ℝ) : 𝕜) • X) := IsUnit.unit_spec _
    rw [this]; simp
  have e : l (fun x => f (x * ex ((t : 𝕜) • X))) - l (fun x => f (x * ex (((0 : ℝ) : 𝕜) • X))) - t * l (li X f) = l (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) := by
    have e' : (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) = (fun x => f (x * ex ((t : 𝕜) • X))) - f - (t : ℂ) • li X f := by
      funext x; simp
    rw [e', map_sub, map_sub, map_smul, e0]; simp
  rw [e]
  calc _ ≤ C * (A * t ^ 2 * B) := h2
    _ = _ := by ring

theorem ex_add (X : Matrix (Fin n) (Fin n) 𝕜) (hX2 : X * X = 0) (s t : ℝ) : ex (((s + t : ℝ) : 𝕜) • X) = ex ((s : 𝕜) • X) * ex ((t : 𝕜) • X) := by
  have hv : ∀ u : ℝ, (ex ((u : 𝕜) • X)).val = 1 + (u : 𝕜) • X := fun u => by
    have : (ex ((u : 𝕜) • X)).val = NormedSpace.exp ((u : 𝕜) • X) := IsUnit.unit_spec _
    rw [this, exp_sq_zero]
    rw [Matrix.smul_mul, Matrix.mul_smul, hX2]; simp
  apply Units.ext
  have h0 : ((s : 𝕜) • X) * ((t : 𝕜) • X) = 0 := by rw [Matrix.smul_mul, Matrix.mul_smul, hX2]; simp
  rw [Units.val_mul, hv, hv, hv, add_mul, mul_add, mul_add, h0]
  simp only [one_mul, mul_one, add_zero]
  push_cast
  rw [add_smul]
  abel

theorem additiveCharacter_add (u v : 𝕜) : ek (u + v) = ek u * ek v := by
  unfold ek
  rw [← Complex.exp_add]
  congr 1
  rw [map_add]; push_cast; ring

theorem elem (hk1d : InducedSpaceStability) (h3 : SmoothNormPolynomialGrowth) (h5 : SquareZeroTaylorFormula) (c : 𝕜) (M : List CharacterEntry) (l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ) (hC : Ctk (NormalisedPrincipalSeries M) l) (hL : TpL c (NormalisedPrincipalSeries M) l)
    (f : GL (Fin n) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries M) (a b : Fin n) (z : 𝕜) (hab : a < b) :
    l (fun x => f (x * ex (single a b z))) = ek (c * sup 0 (ex (single a b z))) * l f := by
  set r : ℝ := ‖z‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  set z₁ : 𝕜 := ((r⁻¹ : ℝ) : 𝕜) * z with hz₁
  have hz1 : ‖z₁‖ ≤ 1 := by
    rw [hz₁, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr0), inv_mul_le_iff₀ hr0]
    linarith
  set X := (single a b z₁ : Matrix (Fin n) (Fin n) 𝕜) with hX
  have hX2 : X * X = 0 := sq0 a b z₁ hab.ne
  have hXe : ∀ i j, ‖X i j‖ ≤ 1 := fun i j => by
    rw [hX, Matrix.single_apply]; split_ifs
    · exact hz1
    · simp
  set κ : ℂ := (if a.val + 1 = b.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * z₁) : ℝ) else 0) with hκ
  set φ : ℝ → ℂ := fun t => l (fun x => f (x * ex ((t : 𝕜) • X))) with hφ
  have hd : ∀ t : ℝ, HasDerivAt φ (κ * φ t) t := by
    intro t
    have hg : (fun x => f (x * ex ((t : 𝕜) • X))) ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.2.2.2 _
    have h0 := hasDerivAt_functional_translate_exp_zero hk1d h3 h5 M l hC _ hg X hX2 hXe
    rw [hL _ hg a b z₁ hab] at h0
    have h1 : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun s : ℝ => l (fun x => f (x * ex ((s : 𝕜) • X) * ex ((t : 𝕜) • X)))) (κ * φ t) (t - t) := by rw [sub_self]; exact h0
    have h2 := HasDerivAt.scomp (g₁ := fun s : ℝ => l (fun x => f (x * ex ((s : 𝕜) • X) * ex ((t : 𝕜) • X)))) (h := fun u : ℝ => u - t) t h0' h1
    simp only [one_smul] at h2
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [hφ, Function.comp]
    congr 1
    funext x
    rw [mul_assoc, ← ex_add X hX2, sub_add_cancel]
  have hconst : ∀ t : ℝ, φ t * exp (-(κ * t)) = φ 0 * exp (-(κ * (0 : ℝ))) := by
    have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ t * exp (-(κ * t))) 0 t := by
      intro t
      have e1 : HasDerivAt (fun t : ℝ => -(κ * (t : ℂ))) (-κ) t := by
        have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul κ
        have h' : HasDerivAt (fun y : ℝ => κ * (y : ℂ)) κ t := by simpa using h
        have h'' := h'.const_mul (-1 : ℂ)
        simpa [neg_mul] using h''
      have := (hd t).mul e1.cexp
      have e2 : κ * φ t * exp (-(κ * t)) + φ t * (exp (-(κ * t)) * -κ) = 0 := by ring
      rw [e2] at this
      exact this
    intro t
    exact is_const_of_deriv_eq_zero (fun t => (hd2 t).differentiableAt) (fun t => (hd2 t).deriv) t 0
  have hr1 := hconst r
  have hzz : z = ((r : ℝ) : 𝕜) * z₁ := by
    rw [hz₁, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr0.ne']; simp
  have e0 : ex (((0 : ℝ) : 𝕜) • X) = 1 := by
    apply Units.ext
    have : (ex (((0 : ℝ) : 𝕜) • X)).val = NormedSpace.exp (((0 : ℝ) : 𝕜) • X) := IsUnit.unit_spec _
    rw [this]; simp
  have hφ0 : φ 0 = l f := by simp only [hφ, e0, mul_one]
  have hφr : φ r = l (fun x => f (x * ex (single a b z))) := by
    simp only [hφ]
    rw [hX, Matrix.smul_single, smul_eq_mul, ← hzz]
  rw [hφ0, hφr] at hr1
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hr1
  have h3' : l (fun x => f (x * ex (single a b z))) = exp (κ * r) * l f := by
    rw [← hr1, mul_comm (exp (κ * r)), mul_assoc, ← Complex.exp_add]; simp
  rw [h3', (uni_ex a b z hab).2]
  congr 1
  unfold ek
  by_cases hab' : a.val + 1 = b.val
  · simp only [hκ, hab', if_true]
    have : (RCLike.re (c * z) : ℝ) = r * RCLike.re (c * z₁) := by
      rw [hzz, mul_left_comm, RCLike.re_ofReal_mul]
    rw [this]; push_cast; ring_nf
  · simp [hκ, hab']

theorem sup_mul (y : GL (Fin n) 𝕜) (hy : Uni y) (a b : Fin n) (z : 𝕜) (hab : a < b) : Uni (y * ex (single a b z)) ∧ sup 0 (y * ex (single a b z)) = sup 0 y + sup 0 (ex (single a b z)) := by
  refine ⟨fun i j hji => ?_, ?_⟩
  · rw [mul_ex _ _ _ _ hab.ne, hy i j hji]
    by_cases hj : j = b
    · subst hj
      have : a < i := lt_of_lt_of_le hab hji
      rw [if_pos rfl, hy i a this.le, if_neg this.ne']; simp
    · rw [if_neg hj, add_zero]
  · rw [(uni_ex a b z hab).2]
    unfold sup
    simp only [mul_ex _ _ _ _ hab.ne]
    have e : ∀ i j : Fin n, (if 0 ≤ i.val ∧ i.val + 1 = j.val then y.val i j + (if j = b then y.val i a * z else 0) else 0) =
        (if 0 ≤ i.val ∧ i.val + 1 = j.val then y.val i j else 0) + (if i = a ∧ j = b ∧ a.val + 1 = b.val then z else 0) := by
      intro i j
      by_cases hc : 0 ≤ i.val ∧ i.val + 1 = j.val
      · rw [if_pos hc, if_pos hc]
        congr 1
        by_cases hj : j = b
        · subst hj
          rw [if_pos rfl]
          by_cases hi : i = a
          · subst hi; rw [hy i i le_rfl, if_pos rfl, one_mul, if_pos ⟨rfl, rfl, hc.2⟩]
          · have hai : a ≤ i := by
              have h1 : a.val < j.val := hab
              exact Fin.le_def.mpr (by omega)
            rw [hy i a hai, if_neg hi, zero_mul, if_neg (fun h => hi h.1)]
        · rw [if_neg hj, if_neg (fun h => hj h.2.1)]
      · rw [if_neg hc, if_neg hc, zero_add, if_neg]
        rintro ⟨rfl, rfl, h⟩
        exact hc ⟨Nat.zero_le _, h⟩
    simp only [e, Finset.sum_add_distrib]
    congr 1
    by_cases hab' : a.val + 1 = b.val
    · rw [if_pos hab', Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp [hab']
      · intro j _ hj; simp [hj]
      · simp
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · simp
    · rw [if_neg hab']
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hab']

theorem main : LieDerivativeRules → InducedSpaceStability → SmoothNormPolynomialGrowth → SquareZeroTaylorFormula → ElementaryMatricesGenerateUnipotent → WhittakerTypeOfLieType := by
  intro _ hk1d h3 h5 hel 𝕜 _ n c M l hC hL
  have key : ∀ y : GL (Fin n) 𝕜, Uni y → (Uni y ∧ ∀ f ∈ NormalisedPrincipalSeries (n := n) M, l (fun x => f (x * y)) = ek (c * sup 0 y) * l f) := by
    refine (hel 𝕜 n).2 (fun y => Uni y ∧ ∀ f ∈ NormalisedPrincipalSeries (n := n) M, l (fun x => f (x * y)) = ek (c * sup 0 y) * l f) ⟨?_, ?_⟩ ?_
    · intro i j _; simp [Matrix.one_apply]
    · intro f _
      have : sup 0 (1 : GL (Fin n) 𝕜) = (0 : 𝕜) := by
        unfold sup
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hc : 0 ≤ i.val ∧ i.val + 1 = j.val
        · have : i ≠ j := fun e => by subst e; omega
          simp [Matrix.one_apply, this]
        · rw [if_neg hc]
      rw [this]; simp [ek]
    · intro y a b z hab ⟨hy, hP⟩
      obtain ⟨u1, u2⟩ := sup_mul y hy a b z hab
      refine ⟨u1, fun f hf => ?_⟩
      have hg : (fun x => f (x * ex (single a b z))) ∈ NormalisedPrincipalSeries (n := n) M := (hk1d 𝕜 n M f f hf hf).2.2.2.2 _
      have := hP _ hg
      simp only [mul_assoc] at this
      rw [this, elem hk1d h3 h5 c M l hC hL f hf a b z hab, u2, mul_add, additiveCharacter_add]; ring
  intro f hf y hy
  exact (key y hy).2 f hf

end GeneralLinearForms.Proofs₂.JacquetDifferentialEquation
