import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Reflection.AdaptedLinearSystem

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm dv RiemannRochSubspace₄)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k} {A B : Type} [Fintype A] [Fintype B]

theorem value_smul_add_sum_at_place {H : Dv k X.F} {ψ : X.F} {e : A → X.F} (hm : ψ ∈ RiemannRochSubspace₄ H) (he : ∀ m : A, e m ∈ RiemannRochSubspace₄ H) {V : Place k X.F}
    (hV : H V = 0) (c : k) (ν : A → k) :
    Val V (c • ψ + ∑ m : A, ν m • e m) (c * vl V ψ + ∑ m : A, ν m * vl V (e m)) :=
  place_val_add₂ (place_val_smul c (val_vl_of_mem (mem_place_of_mem_linearSystem hm hV))) (place_val_sum₂ _ _ _ fun m _ => place_val_smul (ν m) (val_vl_of_mem (mem_place_of_mem_linearSystem (he m) hV)))

theorem sum_class_eq_zero_iff_forall_value_eq_zero [DecidableEq A] {Z P : A ⊕ B → Place k X.F} {ψ : X.F} {H : Dv k X.F} {e : A → X.F} (h0 : ψ ≠ 0)
    (hd : dv k ψ = placeSumDivisor Z - H) (hH : ∀ i : A ⊕ B, H (Z i) = 0) (ho : ∀ i : A ⊕ B, ord (Z i) ψ = 1)
    (he : ∀ m : A, e m ∈ RiemannRochSubspace₄ H) (hv : ∀ i m : A, vl (Z (.inl i)) (e m) = if m = i then 1 else 0)
    (hs : ∀ f ∈ RiemannRochSubspace₄ H, ∃ (c : k) (ν : A → k), f = c • ψ + ∑ m : A, ν m • e m)
    (hP : Function.Injective P) (hPH : ∀ i : A ⊕ B, H (P i) = 0) (l : A → k)
    (hl : ∀ i : A, vl (P (.inl i)) ψ + ∑ m : A, l m * vl (P (.inl i)) (e m) = 0)
    (hi : ∀ ν : A → k, (∀ i : A, ∑ m : A, ν m * vl (P (.inl i)) (e m) = 0) → ν = 0) :
    ∑ i : A ⊕ B, cl (P i) (Z i) = 0 ↔ ∀ j : B, vl (P (.inr j)) ψ + ∑ m : A, l m * vl (P (.inr j)) (e m) = 0 := by
  have hm : ψ ∈ RiemannRochSubspace₄ H := mem_linearSystem_of_neg_le_divisor fun V => by
    rw [hd, Finsupp.sub_apply, Finsupp.neg_apply]; have := placeSumDivisor_nonneg Z V; omega
  rw [sum_class_eq_zero_iff_exists_divisor_eq]
  constructor
  · rintro ⟨f, f0, hf⟩ j
    have h1 : dv k (ψ * f) = placeSumDivisor P - H := by rw [dv_mul_of_ne_zero h0 f0, hd, hf]; abel
    have h2 : ψ * f ∈ RiemannRochSubspace₄ H := mem_linearSystem_of_neg_le_divisor fun V => by
      rw [h1, Finsupp.sub_apply, Finsupp.neg_apply]; have := placeSumDivisor_nonneg P V; omega
    obtain ⟨c, ν, h3⟩ := hs _ h2
    have h4 : ∀ i : A ⊕ B, c * vl (P i) ψ + ∑ m : A, ν m * vl (P i) (e m) = 0 := fun i => by
      refine place_val_unique₃ (value_smul_add_sum_at_place hm he (hPH i) c ν) (place_val_zero_iff.2 (Or.inr ?_))
      rw [← h3, ← FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord, h1, Finsupp.sub_apply, placeSumDivisor_apply_of_injective hP, hPH, sub_zero]
    have h5 : ν - c • l = 0 := hi _ fun i => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]
      linear_combination h4 (.inl i) - c * hl i
    obtain rfl := sub_eq_zero.1 h5
    have hc : c ≠ 0 := fun h => mul_ne_zero h0 f0 (by rw [h3, h]; simp)
    have h6 := h4 (.inr j)
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_add] at h6
    exact (mul_eq_zero.1 h6).resolve_left hc
  · intro hj
    obtain ⟨f, hf⟩ : ∃ f : X.F, f = (1 : k) • ψ + ∑ m : A, l m • e m := ⟨_, rfl⟩
    have f0 : f ≠ 0 := fun h => by
      have h1 : ∀ i : A, l i = 0 := fun i => by
        have h2 := value_smul_add_sum_at_place hm he (hH (.inl i)) 1 l
        rw [← hf, h, vl_eq_of_val (place_val_zero_iff.2 (Or.inr (ho _).ge))] at h2
        simpa [hv] using place_val_unique₃ h2 (place_val_zero _)
      exact h0 (by simpa [h1, h] using hf.symm)
    have h1 : f ∈ RiemannRochSubspace₄ H := hf ▸ add_mem (Submodule.smul_mem _ _ hm)
      (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (he m))
    have h2 := placeSumDivisor_sub_le_divisor hP hPH h1 f0 fun i => by
      have h3 := value_smul_add_sum_at_place hm he (hPH i) 1 l
      rw [← hf, one_mul] at h3
      rcases i with i | j
      · rwa [hl] at h3
      · rwa [hj] at h3
    have h3 := congrArg deg hd
    have h4 := FunctionFieldAdelesRiemannRoch.eq_of_le_of_deg h2 (by
      rw [FunctionFieldAdelesRiemannRoch.deg_principal_divisor_eq_zero₂, FunctionFieldAdelesRiemannRoch.deg_sub, deg_placeSumDivisor] at h3 ⊢; exact h3.le)
    exact ⟨f / ψ, div_ne_zero f0 h0, by rw [dv_div_of_ne_zero f0 h0, ← h4, hd]; abel⟩

end
end AbsoluteGrothendieck.CurvePlaceCharts
