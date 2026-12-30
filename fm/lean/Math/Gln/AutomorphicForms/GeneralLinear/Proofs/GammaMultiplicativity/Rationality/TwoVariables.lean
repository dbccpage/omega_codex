import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EqualRoots

open Complex Polynomial Filter
open scoped Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TwoVariableRationality

lemma an {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  (hf.differentiableOn).analyticOnNhd isOpen_univ

lemma mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : (fun s => f s * g s) ≠ 0 := by
  intro h
  rcases (an hf).eq_zero_or_eq_zero_of_mul_eq_zero (an hg) (fun z _ => congrFun h z) isPreconnected_univ with h | h
  · exact f0 (funext fun z => h z (Set.mem_univ z))
  · exact g0 (funext fun z => h z (Set.mem_univ z))

lemma dX {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact (differentiable_id.neg).const_cpow (Or.inl this)

lemma dP {q : ℝ} (hq : 1 < q) (D : ℂ[X]) (ζ : ℂ) :
    Differentiable ℂ (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) :=
  D.differentiable.comp ((dX hq).const_mul ζ)

lemma dE (b : ℂ) : Differentiable ℂ (fun s : ℂ => exp (b * s)) :=
  (differentiable_id.const_mul b).cexp

lemma nz {q : ℝ} (hq : 1 < q) {D : ℂ[X]} (hD : D ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) ≠ 0 := by
  intro h
  apply hD
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ζ * (q : ℂ) ^ n) ?_ ?_
  · intro m n hmn
    have h1 : (q : ℂ) ^ m = (q : ℂ) ^ n := mul_left_cancel₀ hζ hmn
    have h2 : q ^ m = q ^ n := by exact_mod_cast h1
    exact pow_right_injective₀ (by linarith) (by linarith) h2
  · intro n
    have := congrFun h (-(n : ℂ))
    simpa [Polynomial.IsRoot] using this

lemma step (hdom : St_dom) (hcr : EntireCrossElimination) (σ : ℝ) (I U I0 U0 jR jL j0 aR bR aL bL pz p0 qz q0 Pz P0 Qz Q0 : ℂ → ℂ) (cR bRr cL bLl c10 b10 c30 b30 : ℂ)
    (dI : Differentiable ℂ I) (dU : Differentiable ℂ U) (dI0 : Differentiable ℂ I0) (dU0 : Differentiable ℂ U0) (djR : Differentiable ℂ jR) (djL : Differentiable ℂ jL)
    (dj0 : Differentiable ℂ j0) (dpz : Differentiable ℂ pz) (dp0 : Differentiable ℂ p0) (dqz : Differentiable ℂ qz) (dq0 : Differentiable ℂ q0)
    (dPz : Differentiable ℂ Pz) (dP0 : Differentiable ℂ P0) (dQz : Differentiable ℂ Qz) (dQ0 : Differentiable ℂ Q0)
    (nI : I ≠ 0) (nU : U ≠ 0) (nI0 : I0 ≠ 0) (nU0 : U0 ≠ 0) (nq0 : q0 ≠ 0)
    (hR : ∀ s : ℂ, σ < s.re → I s * pz s * aR s = cR * exp (bRr * s) * jR s * U s * qz s * bR s)
    (hR0 : ∀ s : ℂ, σ < s.re → I0 s * p0 s * aR s = c10 * exp (b10 * s) * U0 s * q0 s * bR s ∧ (I0 s ≠ 0 → U0 s ≠ 0 → q0 s ≠ 0 → aR s ≠ 0))
    (hL : ∀ s : ℂ, s.re < -σ → I s * Qz s * aL s = cL * exp (bLl * s) * U s * Pz s * jL s * bL s)
    (hL0 : ∀ s : ℂ, s.re < -σ → I0 s * Q0 s * aL s = c30 * exp (b30 * s) * U0 s * P0 s * j0 s * bL s ∧ (U0 s ≠ 0 → aL s ≠ 0)) :
    ∀ s, c10 * exp (b10 * s) * cL * exp (bLl * s) * pz s * Pz s * jL s * q0 s * Q0 s = cR * exp (bRr * s) * c30 * exp (b30 * s) * jR s * qz s * Qz s * P0 s * p0 s * j0 s := by
  have dc : ∀ c : ℂ, Differentiable ℂ (fun _ : ℂ => c) := fun c => differentiable_const c
  have i1 := hcr {s : ℂ | σ < s.re} (fun s => I s * pz s) (fun s => I0 s * p0 s) (fun s => cR * exp (bRr * s) * jR s * U s * qz s) (fun s => c10 * exp (b10 * s) * U0 s * q0 s)
    (fun s => I0 s * U0 s * q0 s) aR bR (isOpen_lt continuous_const Complex.continuous_re) ⟨((σ + 1 : ℝ) : ℂ), by simp⟩ (dI.mul dpz) (dI0.mul dp0)
    (((((dc cR).mul (dE bRr)).mul djR).mul dU).mul dqz) ((((dc c10).mul (dE b10)).mul dU0).mul dq0) ((dI0.mul dU0).mul dq0)
    (mul_ne (dI0.mul dU0) dq0 (mul_ne dI0 dU0 nI0 nU0) nq0)
    (fun s hs => ⟨hR s hs, (hR0 s hs).1, fun hN => (hR0 s hs).2 (left_ne_zero_of_mul (left_ne_zero_of_mul hN)) (right_ne_zero_of_mul (left_ne_zero_of_mul hN)) (right_ne_zero_of_mul hN)⟩)
  have i2 := hcr {s : ℂ | s.re < -σ} (fun s => I s * Qz s) (fun s => I0 s * Q0 s) (fun s => cL * exp (bLl * s) * U s * Pz s * jL s) (fun s => c30 * exp (b30 * s) * U0 s * P0 s * j0 s)
    U0 aL bL (isOpen_lt Complex.continuous_re continuous_const) ⟨((-σ - 1 : ℝ) : ℂ), by simp⟩ (dI.mul dQz) (dI0.mul dQ0)
    (((((dc cL).mul (dE bLl)).mul dU).mul dPz).mul djL) (((((dc c30).mul (dE b30)).mul dU0).mul dP0).mul dj0) dU0 nU0
    (fun s hs => ⟨hL s hs, (hL0 s hs).1, (hL0 s hs).2⟩)
  refine hdom (fun s => I s * I0 s * U s * U0 s) _ _ (((dI.mul dI0).mul dU).mul dU0)
    (((((((((dc c10).mul (dE b10)).mul (dc cL)).mul (dE bLl)).mul dpz).mul dPz).mul djL).mul dq0).mul dQ0)
    ((((((((((dc cR).mul (dE bRr)).mul (dc c30)).mul (dE b30)).mul djR).mul dqz).mul dQz).mul dP0).mul dp0).mul dj0)
    (mul_ne ((dI.mul dI0).mul dU) dU0 (mul_ne (dI.mul dI0) dU (mul_ne dI dI0 nI nI0) nU) nU0) ?_
  intro s
  have e1 := i1 s
  have e2 := i2 s
  linear_combination (I0 s * Q0 s * (cL * exp (bLl * s) * U s * Pz s * jL s)) * e1 - (I0 s * p0 s * (cR * exp (bRr * s) * jR s * U s * qz s)) * e2

theorem main : St_dom → EntireCrossElimination → St_two := by
  intro hdom hcr q σ Pg Qg PΓ QΓ aR bR aL bL ζ ζ₀ j j₀ hq hQg hζ hζ₀ hG hG0
  obtain ⟨I₁, I₂, U, j', c₁, c₂, c₃, c₄, b₁, b₂, b₃, b₄, dI₁, dI₂, dU, dj, dj', nI₁, nI₂, nU, hc₁, hc₂, hc₃, hc₄, hR, hL⟩ := hG
  obtain ⟨J₁, J₂, U0, k', d₁, d₂, d₃, d₄, f₁, f₂, f₃, f₄, dJ₁, dJ₂, dU0, dj₀, dk', nJ₁, nJ₂, nU0, hd₁, hd₂, hd₃, hd₄, hR0, hL0⟩ := hG0
  have d1 : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const 1
  have A := step hdom hcr σ I₁ U J₁ U0 (fun _ => 1) j j₀ aR bR aL bL _ _ _ _ _ _ _ _ c₁ b₁ c₃ b₃ d₁ f₁ d₃ f₃ dI₁ dU dJ₁ dU0 d1 dj dj₀
    (dP hq Pg ζ) (dP hq Pg ζ₀) (dP hq Qg ζ) (dP hq Qg ζ₀) (dP hq PΓ ζ) (dP hq PΓ ζ₀) (dP hq QΓ ζ) (dP hq QΓ ζ₀) nI₁ nU nJ₁ nU0 (nz hq hQg hζ₀)
    (fun s hs => by rw [(hR s hs).1]; ring) (fun s hs => ⟨(hR0 s hs).1, (hR0 s hs).2.2⟩) (fun s hs => (hL s hs).1) (fun s hs => ⟨(hL0 s hs).1, (hL0 s hs).2.2⟩)
  have B := step hdom hcr σ I₂ U J₁ U0 j' (fun _ => 1) j₀ aR bR aL bL _ _ _ _ _ _ _ _ c₂ b₂ c₄ b₄ d₁ f₁ d₃ f₃ dI₂ dU dJ₁ dU0 dj' d1 dj₀
    (dP hq Pg ζ) (dP hq Pg ζ₀) (dP hq Qg ζ) (dP hq Qg ζ₀) (dP hq PΓ ζ) (dP hq PΓ ζ₀) (dP hq QΓ ζ) (dP hq QΓ ζ₀) nI₂ nU nJ₁ nU0 (nz hq hQg hζ₀)
    (fun s hs => (hR s hs).2.1) (fun s hs => ⟨(hR0 s hs).1, (hR0 s hs).2.2⟩) (fun s hs => by rw [(hL s hs).2.1]; ring) (fun s hs => ⟨(hL0 s hs).1, (hL0 s hs).2.2⟩)
  refine ⟨⟨c₁ * d₃ / (d₁ * c₃), b₁ + f₃ - f₁ - b₃, div_ne_zero (mul_ne_zero hc₁ hd₃) (mul_ne_zero hd₁ hc₃), ?_⟩,
    j', c₂ * d₃ / (d₁ * c₄), b₂ + f₃ - f₁ - b₄, dj', div_ne_zero (mul_ne_zero hc₂ hd₃) (mul_ne_zero hd₁ hc₄), ?_⟩
  · intro s
    have := A s
    simp only [eval_mul]
    rw [show (b₁ + f₃ - f₁ - b₃) * s = b₁ * s + f₃ * s + -(f₁ * s) + -(b₃ * s) by ring, exp_add, exp_add, exp_add, exp_neg, exp_neg]
    have h1 := exp_ne_zero (f₁ * s)
    have h2 := exp_ne_zero (b₃ * s)
    have k1 : (c₁ * d₃ / (d₁ * c₃)) * (d₁ * c₃) = c₁ * d₃ := div_mul_cancel₀ _ (mul_ne_zero hd₁ hc₃)
    have k2 := mul_inv_cancel₀ h1
    have k3 := mul_inv_cancel₀ h2
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd₁ hc₃) (mul_ne_zero h1 h2))
    have e : d₁ * c₃ * (exp (f₁ * s) * exp (b₃ * s)) * (c₁ * d₃ / (d₁ * c₃) * (exp (b₁ * s) * exp (f₃ * s) * (exp (f₁ * s))⁻¹ * (exp (b₃ * s))⁻¹) * (eval (ζ * (q : ℂ) ^ (-s)) QΓ * eval (ζ * (q : ℂ) ^ (-s)) Qg) * (eval (ζ₀ * (q : ℂ) ^ (-s)) PΓ * eval (ζ₀ * (q : ℂ) ^ (-s)) Pg * j₀ s))
        = ((c₁ * d₃ / (d₁ * c₃)) * (d₁ * c₃)) * (exp (f₁ * s) * (exp (f₁ * s))⁻¹) * (exp (b₃ * s) * (exp (b₃ * s))⁻¹) * (exp (b₁ * s) * exp (f₃ * s) * (eval (ζ * (q : ℂ) ^ (-s)) QΓ * eval (ζ * (q : ℂ) ^ (-s)) Qg) * (eval (ζ₀ * (q : ℂ) ^ (-s)) PΓ * eval (ζ₀ * (q : ℂ) ^ (-s)) Pg * j₀ s)) := by ring
    rw [e, k1, k2, k3]
    linear_combination this
  · intro s
    have := B s
    simp only [eval_mul]
    rw [show (b₂ + f₃ - f₁ - b₄) * s = b₂ * s + f₃ * s + -(f₁ * s) + -(b₄ * s) by ring, exp_add, exp_add, exp_add, exp_neg, exp_neg]
    have h1 := exp_ne_zero (f₁ * s)
    have h2 := exp_ne_zero (b₄ * s)
    have k1 : (c₂ * d₃ / (d₁ * c₄)) * (d₁ * c₄) = c₂ * d₃ := div_mul_cancel₀ _ (mul_ne_zero hd₁ hc₄)
    have k2 := mul_inv_cancel₀ h1
    have k3 := mul_inv_cancel₀ h2
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hd₁ hc₄) (mul_ne_zero h1 h2))
    have e : d₁ * c₄ * (exp (f₁ * s) * exp (b₄ * s)) * (c₂ * d₃ / (d₁ * c₄) * (exp (b₂ * s) * exp (f₃ * s) * (exp (f₁ * s))⁻¹ * (exp (b₄ * s))⁻¹) * j' s * (eval (ζ * (q : ℂ) ^ (-s)) QΓ * eval (ζ * (q : ℂ) ^ (-s)) Qg) * (eval (ζ₀ * (q : ℂ) ^ (-s)) PΓ * eval (ζ₀ * (q : ℂ) ^ (-s)) Pg * j₀ s))
        = ((c₂ * d₃ / (d₁ * c₄)) * (d₁ * c₄)) * (exp (f₁ * s) * (exp (f₁ * s))⁻¹) * (exp (b₄ * s) * (exp (b₄ * s))⁻¹) * (exp (b₂ * s) * exp (f₃ * s) * j' s * (eval (ζ * (q : ℂ) ^ (-s)) QΓ * eval (ζ * (q : ℂ) ^ (-s)) Qg) * (eval (ζ₀ * (q : ℂ) ^ (-s)) PΓ * eval (ζ₀ * (q : ℂ) ^ (-s)) Pg * j₀ s)) := by ring
    rw [e, k1, k2, k3]
    linear_combination this

end GeneralLinearForms.Proofs₂.TwoVariableRationality
