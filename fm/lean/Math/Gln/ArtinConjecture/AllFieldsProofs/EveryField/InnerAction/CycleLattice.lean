import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open TensorProduct

theorem lattice_of_rank {K0 D : Type} [Field K0] [CommRing D] [IsDomain D] [IsNoetherianRing D] [Algebra D K0]
    (inj : Function.Injective (algebraMap D K0))
    (frac : ∀ z : K0, ∃ a b : D, b ≠ 0 ∧ z * algebraMap D K0 b = algebraMap D K0 a)
    {U M W : Type} [AddCommGroup U] [Module D U] [AddCommGroup M] [Module D M] [AddCommGroup W] [Module D W]
    (d0 : U →ₗ[D] M) (d1 : M →ₗ[D] W) {r : ℕ} (a : M →ₗ[D] U) (b : W →ₗ[D] M) (s : M →ₗ[D] (Fin r → D))
    (t : (Fin r → D) →ₗ[D] M) (h : D) (h0 : h ≠ 0)
    (hid : h • (LinearMap.id : M →ₗ[D] M) = d0 ∘ₗ a + b ∘ₗ d1 + t ∘ₗ s) :
    (∀ v : TensorProduct D K0 M, ∃ c : D, c ≠ 0 ∧ c • v ∈ LinearMap.range (TensorProduct.mk D K0 M 1)) ∧
    ∃ (q : ℕ) (ζ : Fin q → TensorProduct D K0 M), (∀ j, d1.baseChange K0 (ζ j) = 0) ∧
      ∀ y ∈ LinearMap.range (TensorProduct.mk D K0 M 1), d1.baseChange K0 y = 0 →
        ∃ e : Fin q → D, h • y - ∑ j, e j • ζ j ∈ LinearMap.range (d0.baseChange K0) := by
  classical
  have hw : ∀ w : M, h • w = d0 (a w) + b (d1 w) + t (s w) := fun w => by
    simpa using LinearMap.congr_fun hid w
  constructor
  · intro v
    induction v using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact Submodule.zero_mem _⟩
    | tmul k m =>
      obtain ⟨x, y, hy, hxy⟩ := frac k
      refine ⟨y, hy, x • m, ?_⟩
      rw [TensorProduct.mk_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def,
        Algebra.smul_def, mul_one, mul_comm, hxy]
    | add v1 v2 h1 h2 =>
      obtain ⟨c1, hc1, w1, hw1⟩ := h1
      obtain ⟨c2, hc2, w2, hw2⟩ := h2
      refine ⟨c1 * c2, mul_ne_zero hc1 hc2, c2 • w1 + c1 • w2, ?_⟩
      rw [map_add, map_smul, map_smul, hw1, hw2, smul_add, smul_smul, smul_smul, mul_comm c2 c1]
  · let F : (Fin r → D) × U →ₗ[D] TensorProduct D K0 W := ((d1.baseChange K0).restrictScalars D) ∘ₗ
      (TensorProduct.mk D K0 M 1) ∘ₗ (t ∘ₗ LinearMap.fst D _ _ + d0 ∘ₗ LinearMap.snd D _ _)
    have hF : ∀ p u, F (p, u) = d1.baseChange K0 (1 ⊗ₜ (t p + d0 u)) := fun p u => rfl
    let Pp : Submodule D (Fin r → D) := (LinearMap.ker F).map (LinearMap.fst D _ _)
    obtain ⟨n, p, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian Pp)
    have hpP : ∀ j, ∃ u, F (p j, u) = 0 := fun j => by
      have hj : p j ∈ Pp := hp ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨⟨p', u⟩, hpu, hfst⟩ := hj
      refine ⟨u, ?_⟩
      have e1 : p' = p j := hfst
      rw [← e1]; exact hpu
    choose u hu using hpP
    refine ⟨n, fun j => 1 ⊗ₜ (t (p j) + d0 (u j)), fun j => by rw [← hF]; exact hu j, ?_⟩
    rintro y ⟨w, rfl⟩ hy
    rw [TensorProduct.mk_apply] at hy ⊢
    have hb : (1 : K0) ⊗ₜ[D] b (d1 w) = 0 := by
      have : (1 : K0) ⊗ₜ[D] b (d1 w) = b.baseChange K0 (d1.baseChange K0 (1 ⊗ₜ w)) := by simp
      rw [this, hy, map_zero]
    have hFsw : F (s w, a w) = 0 := by
      rw [hF]
      have e1 : t (s w) + d0 (a w) = h • w - b (d1 w) := by rw [hw]; abel
      rw [e1, TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, LinearMap.map_smul_of_tower, hy, smul_zero, hb, map_zero, sub_zero]
    have hsw : s w ∈ Pp := ⟨(s w, a w), hFsw, rfl⟩
    rw [← hp] at hsw
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 hsw
    refine ⟨e, 1 ⊗ₜ (a w - ∑ j, e j • u j), ?_⟩
    have e2 : h • ((1 : K0) ⊗ₜ[D] w) - ∑ j, e j • ((1 : K0) ⊗ₜ[D] (t (p j) + d0 (u j))) =
        (1 : K0) ⊗ₜ[D] (d0 (a w - ∑ j, e j • u j)) + (1 : K0) ⊗ₜ[D] b (d1 w) := by
      rw [← TensorProduct.tmul_add]
      simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_sub]
      congr 1
      rw [hw, map_sub, map_sum, ← he, map_sum]
      simp only [map_smul, smul_add, Finset.sum_add_distrib]
      abel
    rw [LinearMap.baseChange_tmul]
    show (1 : K0) ⊗ₜ[D] d0 (a w - ∑ j, e j • u j) = h • ((1 : K0) ⊗ₜ[D] w) - ∑ j, e j • ((1 : K0) ⊗ₜ[D] (t (p j) + d0 (u j)))
    rw [e2, hb, add_zero]

end ArtinAllFieldsProofs.ComplexesToMatrices
