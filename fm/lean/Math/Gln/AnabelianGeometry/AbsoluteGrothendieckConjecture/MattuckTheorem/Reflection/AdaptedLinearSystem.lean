import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.Reflection.PrescribedZeros

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm dv RiemannRochSubspace₄)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k} {A B : Type} [Fintype A] [Fintype B]

def linearSystemEvalAtPlaces (H : Dv k X.F) (Z : A → Place k X.F) (hZ : ∀ i : A, H (Z i) = 0) : RiemannRochSubspace₄ H →ₗ[k] (A → k) where
  toFun f := fun i => vl (Z i) f.1
  map_add' f g := funext fun i => vl_eq_of_val (place_val_add₂ (val_vl_of_mem (mem_place_of_mem_linearSystem f.2 (hZ i))) (val_vl_of_mem (mem_place_of_mem_linearSystem g.2 (hZ i))))
  map_smul' c f := funext fun i => vl_eq_of_val (place_val_smul c (val_vl_of_mem (mem_place_of_mem_linearSystem f.2 (hZ i))))

theorem exists_smul_eq_of_vanishing_at_places {Z : A ⊕ B → Place k X.F} (hZ : Function.Injective Z) (h1 : dm k (LL (placeSumDivisor fun j : B => Z (.inr j))) = 1)
    {ψ : X.F} {H : Dv k X.F} (h0 : ψ ≠ 0) (hd : dv k ψ = placeSumDivisor Z - H) (hH : ∀ i : A ⊕ B, H (Z i) = 0)
    {f : X.F} (hf : f ∈ RiemannRochSubspace₄ H) (hv : ∀ i : A, Val (Z (.inl i)) f 0) : ∃ c : k, c • ψ = f := by
  by_cases hf0 : f = 0
  · exact ⟨0, by rw [hf0, zero_smul]⟩
  have h2 := placeSumDivisor_sub_le_divisor (hZ.comp Sum.inl_injective) (fun i => hH (.inl i)) hf hf0 hv
  have h3 : f / ψ ∈ RiemannRochSubspace₄ (placeSumDivisor fun j : B => Z (.inr j)) := by
    refine mem_linearSystem_of_neg_le_divisor fun V => ?_
    have h4 := h2 V
    rw [dv_div_of_ne_zero hf0 h0, hd]
    simp only [placeSumDivisor, Fintype.sum_sum_type, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply,
      Function.comp] at h4 ⊢
    omega
  have h5 : (1 : X.F) ∈ RiemannRochSubspace₄ (placeSumDivisor fun j : B => Z (.inr j)) := (FunctionFieldAdelesRiemannRoch.mem_riemannRochSpace_iff₆ _ _).2 (Or.inr fun V => by
    rw [FunctionFieldAdelesRiemannRoch.ord_one]; exact neg_nonpos.2 (placeSumDivisor_nonneg _ V))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨1, h5⟩ : RiemannRochSubspace₄ (placeSumDivisor fun j : B => Z (.inr j)))
    (fun h => one_ne_zero (congrArg Subtype.val h))).1 h1 ⟨_, h3⟩
  have h6 : c • (1 : X.F) = f / ψ := congrArg Subtype.val hc
  exact ⟨c, by rw [← mul_one ψ, ← mul_smul_comm, h6, mul_div_cancel₀ _ h0]⟩

theorem exists_adapted_basis_linearSystem [DecidableEq A] {g : ℕ} (hg : IsRiemannGenus k X.F g) (hB : Fintype.card B = g) {Z : A ⊕ B → Place k X.F}
    (hZ : Function.Injective Z) (h1 : dm k (LL (placeSumDivisor fun j : B => Z (.inr j))) = 1) :
    ∃ (ψ : X.F) (H : Dv k X.F) (e : A → X.F), ψ ≠ 0 ∧ dv k ψ = placeSumDivisor Z - H ∧ (∀ i : A ⊕ B, H (Z i) = 0) ∧
      (∀ i : A ⊕ B, ord (Z i) ψ = 1) ∧ (∀ m : A, e m ∈ RiemannRochSubspace₄ H) ∧
      (∀ i m : A, vl (Z (.inl i)) (e m) = if m = i then 1 else 0) ∧
      ∀ f ∈ RiemannRochSubspace₄ H, ∃ (c : k) (ν : A → k), f = c • ψ + ∑ m : A, ν m • e m := by
  classical
  obtain ⟨P⟩ := FunctionFieldAdelesRiemannRoch.exists_place (k := k) (F := X.F)
  obtain ⟨ψ, hψ⟩ := FunctionFieldAdelesRiemannRoch.approx (insert P (Finset.univ.image Z)) (fun _ => (0 : X.F)) (fun _ => 1)
  simp only [sub_zero] at hψ
  have h0 : ψ ≠ 0 := (hψ P (by simp)).1
  have ho : ∀ i : A ⊕ B, ord (Z i) ψ = 1 := fun i => (hψ (Z i) (by simp)).2
  obtain ⟨H, hd⟩ : ∃ H : Dv k X.F, dv k ψ = placeSumDivisor Z - H := ⟨placeSumDivisor Z - dv k ψ, by abel⟩
  have hH : ∀ i : A ⊕ B, H (Z i) = 0 := fun i => by
    have := congrArg (fun D : Dv k X.F => D (Z i)) hd
    simp only [Finsupp.sub_apply, placeSumDivisor_apply_of_injective hZ, FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord, ho] at this
    omega
  have hm : ψ ∈ RiemannRochSubspace₄ H := mem_linearSystem_of_neg_le_divisor fun V => by
    rw [hd, Finsupp.sub_apply, Finsupp.neg_apply]; have := placeSumDivisor_nonneg Z V; omega
  have hk : ∀ f : RiemannRochSubspace₄ H, linearSystemEvalAtPlaces H _ (fun i => hH (.inl i)) f = 0 → ∃ c : k, c • ψ = f := fun f hf =>
    exists_smul_eq_of_vanishing_at_places hZ h1 h0 hd hH f.2 fun i => by
      have h2 : vl (Z (.inl i)) f.1 = 0 := congrFun hf i
      exact h2 ▸ val_vl_of_mem (mem_place_of_mem_linearSystem f.2 (hH (.inl i)))
  have hs : Function.Surjective (linearSystemEvalAtPlaces H _ (fun i => hH (.inl i))) := by
    haveI := FunctionFieldAdelesRiemannRoch.riemannRochSpace_finiteDimensional H
    have h2 := (linearSystemEvalAtPlaces H _ (fun i => hH (.inl i))).finrank_range_add_finrank_ker
    have h3 : Module.finrank k (LinearMap.ker (linearSystemEvalAtPlaces H _ (fun i => hH (.inl i)))) ≤ 1 :=
      finrank_le_one ⟨⟨ψ, hm⟩, funext fun i => vl_eq_of_val (place_val_zero_iff.2 (Or.inr (ho _).ge))⟩ fun w => by
        obtain ⟨c, hc⟩ := hk w.1 w.2
        exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
    have h4 := hg.1 H
    have h5 := congrArg deg hd
    rw [FunctionFieldAdelesRiemannRoch.deg_principal_divisor_eq_zero₂, FunctionFieldAdelesRiemannRoch.deg_sub, deg_placeSumDivisor, Fintype.card_sum, hB] at h5
    rw [FunctionFieldAdelesRiemannRoch.dim_eq_finrank_riemannRochSpace] at h4
    have h6 := (LinearMap.range (linearSystemEvalAtPlaces H _ (fun i => hH (.inl i)))).finrank_le
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at h6 ⊢
    push_cast at h5
    omega
  choose e he using fun m : A => hs (Pi.single m 1)
  refine ⟨ψ, H, fun m => (e m).1, h0, hd, hH, ho, fun m => (e m).2, fun i m => ?_, fun f hf => ?_⟩
  · have h2 : vl (Z (.inl i)) (e m).1 = _ := congrFun (he m) i
    rw [h2, Pi.single_apply]; simp only [eq_comm]
  · obtain ⟨c, hc⟩ := hk (⟨f, hf⟩ - ∑ m : A, linearSystemEvalAtPlaces H _ (fun i => hH (.inl i)) ⟨f, hf⟩ m • e m) (by
      rw [map_sub, map_sum]; simp only [map_smul, he]
      funext i; simp [Finset.sum_apply, Pi.single_apply])
    refine ⟨c, linearSystemEvalAtPlaces H _ (fun i => hH (.inl i)) ⟨f, hf⟩, ?_⟩
    rw [hc]; simp

end
end AbsoluteGrothendieck.CurvePlaceCharts
