import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements

set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

open Polynomial

namespace ValuationRingRoots

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem aevalAeval_eq_eval_aeval_coe (x y : A) (p : K[X][X]) : aevalAeval x y p = eval₂ ((aeval x : K[X] →ₐ[K] A) : K[X] →+* A) y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]; rfl

theorem algHom_comp_aeval (f : A →ₐ[K] B) (x : A) : (f : A →+* B).comp ((aeval x : K[X] →ₐ[K] A) : K[X] →+* A) =
    ((aeval (f x) : K[X] →ₐ[K] B) : K[X] →+* B) := RingHom.ext fun q => (aeval_algHom_apply f x q).symm

theorem algHom_map_aevalAeval₂ (f : A →ₐ[K] B) (x y : A) (p : K[X][X]) : f (aevalAeval x y p) = aevalAeval (f x) (f y) p := by
  rw [aevalAeval_eq_eval_aeval_coe, aevalAeval_eq_eval_aeval_coe, ← algHom_comp_aeval]
  exact hom_eval₂ p _ (f : A →+* B) y

theorem exists_finite_classes_polynomial_approximation (hN : HilbertianFields.NewtonPolynomialApproximation) {Ω : Type} [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (hK : ∀ c, algebraMap K Ω c ∈ O)
    {t : Ω} (t0 : t ≠ 0) (ht : t⁻¹ ∉ O) {h : K[X][X]} (hm : h.Monic) (hs : (h.map (evalRingHom 0)).Separable) (N : ℕ) :
    ∃ (ι : Type) (R : Set ι) (ρ : Ω → ι), R.Finite ∧ (∀ (c : K) x, aevalAeval (c • t) x h = 0 → ρ x ∈ R) ∧
      ∀ (c₀ : K) x₀, aevalAeval (c₀ • t) x₀ h = 0 → ∃ Y : Polynomial Ω, ∀ (c : K) x, aevalAeval (c • t) x h = 0 →
        ρ x = ρ x₀ → (x - Y.eval (algebraMap K Ω c)) / t ^ N ∈ O := by
  classical
  letI : Algebra K O := ((algebraMap K Ω).codRestrict O.toSubring hK).toAlgebra
  let f : O →ₐ[K] Ω := ⟨algebraMap O Ω, fun _ => rfl⟩
  let π : O →ₐ[K] IsLocalRing.ResidueField O := ⟨IsLocalRing.residue O, fun _ => rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s : O, f s = t := ⟨⟨t, (O.mem_or_inv_mem t).resolve_right ht⟩, rfl⟩
  have hu : ¬ IsUnit s := fun u => by
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 u
    have : f s * f w = 1 := by rw [← map_mul, hw, map_one]
    exact ht (by rw [← eq_inv_of_mul_eq_one_right this]; exact w.2)
  have up : ∀ (c : K) x, aevalAeval (c • f s) x h = 0 → ∃ y : O, f y = x ∧ aevalAeval (c • s) y h = 0 := fun c x e => by
    obtain ⟨y, rfl⟩ : ∃ y : O, algebraMap O Ω y = x := IsIntegrallyClosed.isIntegral_iff.1
      ⟨h.map ((aeval (c • s) : K[X] →ₐ[K] O) : K[X] →+* O), hm.map _, by
        rw [eval₂_map]
        rw [aevalAeval_eq_eval_aeval_coe, ← map_smul, ← algHom_comp_aeval] at e
        exact e⟩
    refine ⟨y, rfl, Subtype.val_injective ?_⟩
    have := algHom_map_aevalAeval₂ f (c • s) y h
    rw [map_smul] at this
    exact this.trans e
  have hρ : ∀ y : O, (if hx : f y ∈ O then π ⟨f y, hx⟩ else 0) = π y := fun y => dite_eq_left y.2
  have z : ∀ y : O, π y = 0 ↔ ¬ IsUnit y := fun y => IsLocalRing.residue_eq_zero_iff y
  refine ⟨_, {y | aevalAeval 0 y h = 0}, fun x => if hx : x ∈ O then π ⟨x, hx⟩ else 0, ?_, fun c x e => ?_,
    fun c₀ x₀ e₀ => ?_⟩
  · refine (finite_setOfPred_isRoot (hm.map ((aeval 0 : K[X] →ₐ[K] IsLocalRing.ResidueField O) :
      K[X] →+* IsLocalRing.ResidueField O)).ne_zero).subset fun y hy => ?_
    exact (eval_map _ y).trans ((aevalAeval_eq_eval_aeval_coe 0 y h).symm.trans hy)
  · obtain ⟨y, rfl, e'⟩ := up c x e
    have := algHom_map_aevalAeval₂ π (c • s) y h
    rw [e', map_zero, map_smul, (z s).2 hu, smul_zero] at this
    exact (congrArg (fun w => aevalAeval 0 w h) (hρ y)).trans this.symm
  · obtain ⟨β, rfl, -⟩ := up c₀ x₀ e₀
    obtain ⟨Y, hY⟩ := hN K O s β N h hu hs
    refine ⟨Y.map (f : O →+* Ω), fun c x e r => ?_⟩
    obtain ⟨y, rfl, e'⟩ := up c x e
    obtain ⟨w, hw⟩ := hY c y e' ((z _).1 (by rw [map_sub, sub_eq_zero, ← hρ y, ← hρ β]; exact r))
    have k : (Y.map (f : O →+* Ω)).eval (algebraMap K Ω c) = f (Y.eval (algebraMap K O c)) := by
      rw [eval_map]
      exact eval₂_at_apply (f : O →+* Ω) (algebraMap K O c)
    rw [k, ← map_sub, hw, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero N t0)]
    exact w.2

end ValuationRingRoots

theorem polynomialRootOfValuationRings_of_newton_of_lagrange (h1 : HilbertianFields.NewtonPolynomialApproximation) (h2 : HilbertianFields.LagrangeInterpolationOfApproximants) (h3 : HilbertianFields.PolynomialRootDescent) : HilbertianFields.PolynomialRootOfValuationRings := by
  intro K Ω J _ _ _ _ O t h C ξ N hA hK t0 ht hm hs hC hξ hΔ
  choose ι R ρ r1 r2 r3 using fun j => ValuationRingRoots.exists_finite_classes_polynomial_approximation h1 (O j) (hK j) t0 (ht j) hm hs N
  obtain ⟨y, hy⟩ : ∃ y : ∀ j, ι j, {c | c ∈ C ∧ ∀ j, ρ j (ξ c) = y j}.Infinite := by
    by_contra H
    refine hC (((Set.Finite.pi' r1).biUnion fun y _ => not_not.1 fun h' => H ⟨y, h'⟩).subset fun c hc => ?_)
    exact Set.mem_biUnion (x := fun j => ρ j (ξ c)) (fun j => r2 j c _ (hξ c hc)) ⟨hc, fun _ => rfl⟩
  obtain ⟨c₀, c1, c2⟩ := hy.nonempty
  choose Y hY using fun j => r3 j c₀ _ (hξ c₀ c1)
  obtain ⟨D, hD⟩ := Finite.exists_le fun j => (Y j).natDegree
  let W : J → Submodule K Ω := fun j =>
    { carrier := {Δ | Δ / t ^ N ∈ O j}
      add_mem' := fun {a b} ha hb => by
        show (a + b) / t ^ N ∈ O j
        rw [add_div]; exact add_mem ha hb
      zero_mem' := by
        show 0 / t ^ N ∈ O j
        rw [zero_div]; exact zero_mem _
      smul_mem' := fun c a ha => by
        show c • a / t ^ N ∈ O j
        rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (hK j c) ha }
  obtain ⟨φ, hφ⟩ := h2 K Ω J _ ξ W Y D hy hD (fun j c hc => hY j c _ (hξ c hc.1) ((hc.2 j).trans (c2 j).symm))
    fun Δ m => hΔ Δ (Submodule.span_mono (Set.image_mono fun c hc => hc.1) m)
  exact h3 K Ω _ t φ h hA hy t0 hm fun c hc => by rw [hφ c hc]; exact hξ c hc.1

end HilbertianFields.HilbertianProofs
