import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

theorem mvPolynomial_eq_zero_of_eval_comp_eq_zero {H : Type*} [Field H] {K0 : Type*} [Field K0] [Infinite K0]
    (κ : K0 →+* H) {n : ℕ} (P : MvPolynomial (Fin n) H)
    (h : ∀ w : Fin n → K0, MvPolynomial.eval (κ ∘ w) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.range κ)
    (fun _ => Set.infinite_range_of_injective κ.injective) (fun x hx => ?_)
  choose w hw using fun i => hx i (Set.mem_univ i)
  have hxw : x = κ ∘ w := funext fun i => (hw i).symm
  subst hxw
  rw [h w, map_zero]

theorem exists_eval_comp_ne_zero_of_infinite {H : Type*} [Field H] {K0 : Type*} [Field K0] [Infinite K0] (κ : K0 →+* H)
    {n : ℕ} (G : MvPolynomial (Fin n) H) (hG : G ≠ 0) :
    ∃ w : Fin n → K0, MvPolynomial.eval (κ ∘ w) G ≠ 0 := by
  by_contra hne
  exact hG (mvPolynomial_eq_zero_of_eval_comp_eq_zero κ G fun w => by_contra fun hw => hne ⟨w, hw⟩)

theorem coeff_mem_subfield_of_eval_mem_off_zero_set {H : Type*} [Field H] (F : Subfield H) {K0 : Type*} [Field K0] [Infinite K0]
    (κ : K0 →+* H) (hκ : ∀ c, κ c ∈ F) {n : ℕ} (Φ G : MvPolynomial (Fin n) H) (hG : G ≠ 0)
    (h : ∀ w : Fin n → K0, MvPolynomial.eval (κ ∘ w) G ≠ 0 → MvPolynomial.eval (κ ∘ w) Φ ∈ F)
    (m : Fin n →₀ ℕ) : Φ.coeff m ∈ F := by
  classical
  by_contra ha
  let p : Submodule F H := LinearMap.range (Algebra.linearMap F H)
  have hx : Φ.coeff m ∉ p := by
    rintro ⟨t, ht⟩
    apply ha
    rw [← ht]
    exact t.2
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hF : ∀ a ∈ F, f a = 0 := by
    intro a haF
    have hmem : f a ∈ p.map f := Submodule.mem_map_of_mem ⟨⟨a, haF⟩, rfl⟩
    rw [hp] at hmem
    exact (Submodule.mem_bot F).1 hmem
  let Ψ : MvPolynomial (Fin n) H :=
    ∑ s ∈ Φ.support, MvPolynomial.monomial s ((f (Φ.coeff s) : F) : H)
  have hΨc : Ψ.coeff m = ((f (Φ.coeff m) : F) : H) := by
    simp only [Ψ, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, map_zero]
      rfl
  have hev : ∀ w : Fin n → K0,
      MvPolynomial.eval (κ ∘ w) Ψ = ((f (MvPolynomial.eval (κ ∘ w) Φ) : F) : H) := by
    intro w
    have hprod : ∀ s : Fin n →₀ ℕ, (s.prod fun i e => (κ ∘ w) i ^ e) ∈ F := fun s =>
      prod_mem fun i _ => pow_mem (hκ _) _
    conv_rhs => rw [Φ.as_sum]
    simp only [Ψ, map_sum, MvPolynomial.eval_monomial]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsm : Φ.coeff s * (s.prod fun i e => (κ ∘ w) i ^ e) =
        (⟨_, hprod s⟩ : F) • Φ.coeff s := by
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsm, map_smul, smul_eq_mul, Subfield.coe_mul, mul_comm]
  have hzero : Ψ * G = 0 := by
    refine mvPolynomial_eq_zero_of_eval_comp_eq_zero κ _ fun w => ?_
    rw [map_mul]
    by_cases hGw : MvPolynomial.eval (κ ∘ w) G = 0
    · rw [hGw, mul_zero]
    · rw [hev, hF _ (h w hGw)]
      simp
  have hΨ : Ψ = 0 := (mul_eq_zero.1 hzero).resolve_right hG
  apply hf
  have h0 : ((f (Φ.coeff m) : F) : H) = 0 := by rw [← hΨc, hΨ, CompatibilityTheory.MvPolynomial.coeff_zero]
  exact_mod_cast h0

end
