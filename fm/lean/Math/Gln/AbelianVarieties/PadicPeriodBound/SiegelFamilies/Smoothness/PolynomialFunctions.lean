import Mathlib

open Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

variable (V) in
def Pol : Subalgebra ℂ (V → ℂ) := Algebra.adjoin ℂ (Set.range fun l : V →L[ℂ] ℂ => (l : V → ℂ))

theorem pol_lin (l : V →L[ℂ] ℂ) : (l : V → ℂ) ∈ Pol V := Algebra.subset_adjoin ⟨l, rfl⟩

theorem pol_const (c : ℂ) : (fun _ : V => c) ∈ Pol V := (Pol V).algebraMap_mem c

theorem pol_ind {p : (V → ℂ) → Prop} (h1 : ∀ l : V →L[ℂ] ℂ, p l) (h2 : ∀ c : ℂ, p fun _ => c)
    (h3 : ∀ f g, p f → p g → p (f + g)) (h4 : ∀ f g, p f → p g → p (f * g)) {f : V → ℂ} (hf : f ∈ Pol V) : p f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact h1 l
  | algebraMap c => exact h2 c
  | add x y _ _ hx hy => exact h3 _ _ hx hy
  | mul x y _ _ hx hy => exact h4 _ _ hx hy

theorem pol_comp {f : W → ℂ} (hf : f ∈ Pol W) (L : V →L[ℂ] W) (w : W) : (fun v => f (w + L v)) ∈ Pol V := by
  refine pol_ind (p := fun f => (fun v => f (w + L v)) ∈ Pol V) ?_ ?_ ?_ ?_ hf
  · intro l
    have := (Pol V).add_mem (pol_const (l w)) (pol_lin (l.comp L))
    convert this using 1
    ext v
    simp
  · exact fun c => pol_const c
  · exact fun f g a b => (Pol V).add_mem a b
  · exact fun f g a b => (Pol V).mul_mem a b

theorem analyticAt_polynomialFunction {f : V → ℂ} (hf : f ∈ Pol V) (v : V) : AnalyticAt ℂ f v := by
  refine pol_ind (p := fun f => AnalyticAt ℂ f v) ?_ ?_ ?_ ?_ hf
  · exact fun l => l.analyticAt v
  · exact fun c => analyticAt_const
  · exact fun f g a b => a.add b
  · exact fun f g a b => a.mul b

theorem pol_cont {f : V → ℂ} (hf : f ∈ Pol V) : Continuous f :=
  continuous_iff_continuousAt.2 fun v => (analyticAt_polynomialFunction hf v).continuousAt

theorem pol_eval {σ : Type} [Fintype σ] (F : MvPolynomial σ ℂ) : (fun x : σ → ℂ => MvPolynomial.eval x F) ∈ Pol (σ → ℂ) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa using pol_const (V := σ → ℂ) c
  | add p q a b =>
    convert (Pol (σ → ℂ)).add_mem a b using 1
    ext x
    simp
  | mul_X p i a =>
    convert (Pol (σ → ℂ)).mul_mem a (pol_lin (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) i)) using 1
    ext x
    simp

theorem lin_eval {σ : Type} [Fintype σ] (l : (σ → ℂ) →L[ℂ] ℂ) : ∃ F : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x F = l x := by
  classical
  refine ⟨∑ i, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i, fun x => ?_⟩
  have hx : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp [mul_comm]

theorem pol_mv {σ : Type} [Fintype σ] {f : (σ → ℂ) → ℂ} (hf : f ∈ Pol (σ → ℂ)) :
    ∃ F : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x F = f x := by
  refine pol_ind (p := fun f => ∃ F : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x F = f x) ?_ ?_ ?_ ?_ hf
  · exact lin_eval
  · exact fun c => ⟨MvPolynomial.C c, fun x => by simp⟩
  · rintro f g ⟨F, a⟩ ⟨G, b⟩
    exact ⟨F + G, fun x => by simp [a, b]⟩
  · rintro f g ⟨F, a⟩ ⟨G, b⟩
    exact ⟨F * G, fun x => by simp [a, b]⟩

theorem pol_one {f : ℂ → ℂ} (hf : f ∈ Pol ℂ) : ∃ F : Polynomial ℂ, ∀ x, F.eval x = f x := by
  refine pol_ind (p := fun f => ∃ F : Polynomial ℂ, ∀ x, F.eval x = f x) ?_ ?_ ?_ ?_ hf
  · refine fun l => ⟨Polynomial.C (l 1) * Polynomial.X, fun x => ?_⟩
    have := l.map_smul x 1
    simp only [smul_eq_mul, mul_one] at this
    rw [this, mul_comm x]
    simp
  · exact fun c => ⟨Polynomial.C c, fun x => by simp⟩
  · rintro f g ⟨F, a⟩ ⟨G, b⟩
    exact ⟨F + G, fun x => by simp [a, b]⟩
  · rintro f g ⟨F, a⟩ ⟨G, b⟩
    exact ⟨F * G, fun x => by simp [a, b]⟩

theorem pol_fin {f : ℂ → ℂ} (hf : f ∈ Pol ℂ) {t : ℂ} (ht : f t ≠ 0) : {x | f x = 0}.Finite := by
  obtain ⟨F, hF⟩ := pol_one hf
  have h0 : F ≠ 0 := by
    rintro rfl
    exact ht (by simpa using (hF t).symm)
  refine (Polynomial.finite_setOf_isRoot h0).subset fun x hx => ?_
  exact (hF x).trans hx

theorem pol_diag [FiniteDimensional ℂ V] {k : ℕ} (p : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) ℂ) :
    (fun v => p fun _ => v) ∈ Pol V := by
  classical
  let b := Module.finBasis ℂ V
  have : (fun v => p fun _ => v) = ∑ s : Fin k → Fin (Module.finrank ℂ V),
      (∏ i, ((LinearMap.toContinuousLinearMap (b.coord (s i)) : V →L[ℂ] ℂ) : V → ℂ)) * fun _ => p fun i => b (s i) := by
    ext v
    have h1 : (fun _ : Fin k => v) = fun _ : Fin k => ∑ j, b.repr v j • b j := by
      ext
      rw [b.sum_repr]
    rw [h1, p.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [p.map_smul_univ]
    simp [Finset.prod_apply]
  rw [this]
  exact Subalgebra.sum_mem _ fun s _ => (Pol V).mul_mem (Subalgebra.prod_mem _ fun i _ => pol_lin _) (pol_const _)

theorem pol_zero {f : V → ℂ} (hf : f ∈ Pol V) {v : V} (h : ∀ᶠ x in 𝓝 v, f x = 0) (w : V) : f w = 0 :=
  AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ) (fun x _ => analyticAt_polynomialFunction hf x)
    isPreconnected_univ (Set.mem_univ v) h (Set.mem_univ w)

theorem polynomialFunction_frequently_ne_zero {f : V → ℂ} (hf : f ∈ Pol V) {w : V} (hw : f w ≠ 0) (v : V) : ∃ᶠ x in 𝓝 v, f x ≠ 0 := by
  intro h
  exact hw (pol_zero hf (h.mono fun x hx => not_not.1 hx) w)

end MumfordTateTateForms.LG.LevelRing.E
