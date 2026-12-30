import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.EqualRoots

open Complex Polynomial Filter
open scoped Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaAnalyticNonvanishing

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

lemma mono {q σ σ' : ℝ} {Pg Qg PΓ QΓ : ℂ[X]} {aR bR aL bL : ℂ → ℂ} {ζ : ℂ} {j : ℂ → ℂ} (h : EntireFunctionIdentities q σ Pg Qg PΓ QΓ aR bR aL bL ζ j) (hle : σ ≤ σ') :
    EntireFunctionIdentities q σ' Pg Qg PΓ QΓ aR bR aL bL ζ j := by
  obtain ⟨I₁, I₂, U, j', c₁, c₂, c₃, c₄, b₁, b₂, b₃, b₄, dI₁, dI₂, dU, dj, dj', nI₁, nI₂, nU, hc₁, hc₂, hc₃, hc₄, hR, hL⟩ := h
  exact ⟨I₁, I₂, U, j', c₁, c₂, c₃, c₄, b₁, b₂, b₃, b₄, dI₁, dI₂, dU, dj, dj', nI₁, nI₂, nU, hc₁, hc₂, hc₃, hc₄,
    fun s hs => hR s (lt_of_le_of_lt hle hs), fun s hs => hL s (by linarith)⟩

lemma differentiable_and_ne_zero_of_gluing {q σ : ℝ} (hq : 1 < q) {Pg Qg PΓ QΓ : ℂ[X]} {aR bR aL bL : ℂ → ℂ} {ζ : ℂ} {j : ℂ → ℂ} (hζ : ζ ≠ 0) (hQΓ : QΓ ≠ 0) (h : EntireFunctionIdentities q σ Pg Qg PΓ QΓ aR bR aL bL ζ j) :
    Differentiable ℂ j ∧ j ≠ 0 := by
  obtain ⟨I₁, I₂, U, j', c₁, c₂, c₃, c₄, b₁, b₂, b₃, b₄, dI₁, dI₂, dU, dj, dj', nI₁, nI₂, nU, hc₁, hc₂, hc₃, hc₄, hR, hL⟩ := h
  refine ⟨dj, fun h0 => ?_⟩
  have dF : Differentiable ℂ (fun s => U s * I₁ s * QΓ.eval (ζ * (q : ℂ) ^ (-s))) := (dU.mul dI₁).mul (dP hq QΓ ζ)
  have nF := mul_ne (dU.mul dI₁) (dP hq QΓ ζ) (mul_ne dU dI₁ nU nI₁) (nz hq hQΓ hζ)
  apply nF
  refine (an dF).eq_of_eventuallyEq (an (differentiable_const 0)) (z₀ := ((-σ - 1 : ℝ) : ℂ)) ?_
  have ho : IsOpen {s : ℂ | s.re < -σ} := isOpen_lt Complex.continuous_re continuous_const
  filter_upwards [ho.mem_nhds (show (((-σ - 1 : ℝ) : ℂ)).re < -σ by simp)] with s hs
  obtain ⟨e1, -, e3⟩ := hL s hs
  by_cases hU : U s = 0
  · simp [hU]
  · have ha := e3 hU
    rw [h0] at e1
    simp only [Pi.zero_apply, mul_zero, zero_mul] at e1
    rcases mul_eq_zero.mp e1 with h | h
    · show U s * I₁ s * _ = 0
      rw [mul_assoc, h, mul_zero]
    · exact absurd h ha

theorem main : ZerosUnderRotationsNonzero → St_two → St_core := by
  intro hbox htwo q Pg Qg PΓ QΓ aR bR aL bL Z hq hPg hQg hPΓ hQΓ hZ hZ1 hGl z hz
  have hζ0 : ∀ ζ ∈ Z, ζ ≠ 0 := fun ζ hζ h0 => by
    have := hZ1 ζ hζ; rw [h0] at this; simp at this
  obtain ⟨ζ₀, hζ₀⟩ := hZ.nonempty
  obtain ⟨σ₀, j₀, G0⟩ := hGl ζ₀ hζ₀
  obtain ⟨dj₀, nj₀⟩ := differentiable_and_ne_zero_of_gluing hq (hζ0 ζ₀ hζ₀) hQΓ G0
  have key : ∀ ζ ∈ Z, ∃ j : ℂ → ℂ, Differentiable ℂ j ∧ _ := fun ζ hζ => by
    obtain ⟨σ, j, G⟩ := hGl ζ hζ
    exact ⟨j, (differentiable_and_ne_zero_of_gluing hq (hζ0 ζ hζ) hQΓ G).1, htwo q (max σ σ₀) Pg Qg PΓ QΓ aR bR aL bL ζ ζ₀ j j₀ hq hQg (hζ0 ζ hζ) (hζ0 ζ₀ hζ₀) (mono G (le_max_left _ _)) (mono G0 (le_max_right _ _))⟩
  refine hbox (PΓ * Pg) (QΓ * Qg) (fun s => (PΓ * Pg).eval (ζ₀ * (q : ℂ) ^ (-s)) * j₀ s) (fun s => (QΓ * Qg).eval (ζ₀ * (q : ℂ) ^ (-s))) q Z hq (mul_ne_zero hPΓ hPg) (mul_ne_zero hQΓ hQg)
    ((dP hq _ ζ₀).mul dj₀) (dP hq _ ζ₀) (mul_ne (dP hq _ ζ₀) dj₀ (nz hq (mul_ne_zero hPΓ hPg) (hζ0 ζ₀ hζ₀)) nj₀) (nz hq (mul_ne_zero hQΓ hQg) (hζ0 ζ₀ hζ₀)) hZ hZ1 ?_ ?_ z hz
  · intro ζ hζ
    obtain ⟨j, dj, ⟨c, b, hc, h⟩, -⟩ := key ζ hζ
    exact ⟨j, c, b, dj, hc, h⟩
  · intro ζ hζ
    obtain ⟨j, dj, -, j', c, b, dj', hc, h⟩ := key ζ hζ
    exact ⟨j', c, b, dj', hc, h⟩

end GeneralLinearForms.Proofs₂.GammaAnalyticNonvanishing
