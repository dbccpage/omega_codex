import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open Finsupp

variable {R κ : Type} [CommRing R] [Fintype κ] {X : κ → Type}

def productTensorOperator (f : ∀ j, Module.End R (X j →₀ R)) : Module.End R ((∀ j, X j) →₀ R) :=
  linearCombination R fun x => ∑ z ∈ Fintype.piFinset (fun j => (f j (single (x j) 1)).support),
    single z (∏ j, f j (single (x j) 1) (z j))

theorem productTensorOperator_single_apply (f : ∀ j, Module.End R (X j →₀ R)) (x z : ∀ j, X j) :
    productTensorOperator f (single x 1) z = ∏ j, f j (single (x j) 1) (z j) := by
  rw [productTensorOperator, linearCombination_single, one_smul, finset_sum_apply]
  simp only [single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    exact (Finset.prod_eq_zero (Finset.mem_univ h.choose) h.choose_spec).symm

theorem productTensorOperator_one : productTensorOperator (fun _ => 1 : ∀ j, Module.End R (X j →₀ R)) = 1 := by
  ext x z
  simp only [LinearMap.comp_apply, lsingle_apply, productTensorOperator_single_apply, Module.End.one_apply, single_apply, funext_iff]
  split_ifs with h
  · exact Finset.prod_eq_one fun j _ => by rw [if_pos (h j)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem productTensorOperator_mul (f f' : ∀ j, Module.End R (X j →₀ R)) : productTensorOperator f * productTensorOperator f' = productTensorOperator fun j => f j * f' j := by
  ext x z
  simp only [LinearMap.comp_apply, lsingle_apply, Module.End.mul_apply]
  rw [productTensorOperator_single_apply]
  set S := fun j => (f' j (single (x j) 1)).support
  have e : productTensorOperator f' (single x 1) = ∑ y ∈ Fintype.piFinset S, single y (∏ j, f' j (single (x j) 1) (y j)) := by
    rw [productTensorOperator, linearCombination_single, one_smul]
  rw [e, map_sum, finset_sum_apply]
  have e1 : ∀ y : ∀ j, X j, ∀ a : R, productTensorOperator f (single y a) z = a * ∏ j, f j (single (y j) 1) (z j) := fun y a => by
    rw [← smul_single_one y a, map_smul, Finsupp.smul_apply, productTensorOperator_single_apply, smul_eq_mul]
  simp only [e1, ← Finset.prod_mul_distrib]
  refine (Finset.prod_univ_sum S fun j a => f' j (single (x j) 1) a * f j (single a 1) (z j)).symm.trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [Module.End.mul_apply, ← (f' j (single (x j) 1)).sum_single, Finsupp.sum, map_sum, finset_sum_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [← smul_single_one a (f' j (single (x j) 1) a), map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem tensorOperator_update_single (i : κ) (P : Module.End R (X i →₀ R)) (x : ∀ j, X j) :
    productTensorOperator (Function.update (fun _ => 1) i P) (single x 1) = (P (single (x i) 1)).mapDomain (Function.update x i) := by
  ext z
  rw [productTensorOperator_single_apply]
  by_cases h : ∀ j, j ≠ i → z j = x j
  · have e : z = Function.update x i (z i) := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj, h j hj]
    rw [Finset.prod_eq_single i]
    · conv_rhs => rw [e]
      rw [mapDomain_apply_of_injective (Function.update_injective x i), Function.update_self]
    · intro j _ hj
      simp [Function.update_of_ne hj, h j hj]
    · simp
  · push Not at h
    obtain ⟨j, hj, hz⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Function.update_of_ne hj, hz.symm]), mapDomain_notin_range]
    rintro ⟨a, rfl⟩
    exact hz (Function.update_of_ne hj _ _)

variable {Y : κ → Type}

theorem mem_of_kernel (Φ : ∀ j, X j → Y j → R) (P : ∀ j, Module.End R (X j →₀ R)) (Nk : ∀ j, Submodule R (X j →₀ R))
    (hP : ∀ j c, P j c - c ∈ Nk j) (hP0 : ∀ j c, (∀ y, linearCombination R (fun x => Φ j x y) c = 0) → P j c = 0)
    (c : (∀ j, X j) →₀ R) (hc : ∀ y : ∀ j, Y j, linearCombination R (fun x => ∏ j, Φ j (x j) (y j)) c = 0)
    (M : Submodule R ((∀ j, X j) →₀ R)) (hM : ∀ j x, ∀ a ∈ Nk j, a.mapDomain (Function.update x j) ∈ M) : c ∈ M := by
  have key : ∀ s : Finset κ, ∀ φ : ∀ j, X j → R, (∀ j ∈ s, ∃ z, φ j = fun x => P j (single x 1) z) →
      (∀ j, j ∉ s → ∃ y, φ j = fun x => Φ j x y) → linearCombination R (fun x => ∏ j, φ j (x j)) c = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro φ _ h
      choose y hy using fun j => h j (Finset.notMem_empty j)
      simp only [hy]
      exact hc y
    | insert i s hi ih =>
      intro φ hs hn
      obtain ⟨z, hz⟩ := hs i (Finset.mem_insert_self _ _)
      set a := linearCombination R (fun x : ∀ j, X j => single (x i) (∏ j ∈ Finset.univ.erase i, φ j (x j))) c with ha
      have ev : ∀ ψ : X i → R, linearCombination R ψ a =
          linearCombination R (fun x => ∏ j, (Function.update φ i ψ) j (x j)) c := fun ψ => by
        rw [ha, ← LinearMap.comp_apply]
        refine LinearMap.congr_fun ?_ c
        ext x
        simp only [LinearMap.comp_apply, lsingle_apply, linearCombination_single, one_smul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, smul_eq_mul, mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have a0 : P i a = 0 := hP0 i a fun y => by
        rw [ev]
        refine ih _ (fun j hj => ?_) fun j hj => ?_
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact hs j (Finset.mem_insert_of_mem hj)
        · rcases eq_or_ne j i with rfl | ne
          · exact ⟨y, Function.update_self ..⟩
          · rw [Function.update_of_ne ne]; exact hn j (by simp [ne, hj])
      rw [← Function.update_eq_self i φ, ← ev, hz]
      have : ∀ b, linearCombination R (fun x => P i (single x 1) z) b = P i b z := fun b => by
        induction b using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp [hf, hg]
        | single x r => rw [linearCombination_single, ← smul_single_one x r, map_smul, Finsupp.smul_apply]
      rw [this, a0]; rfl
  have z0 : productTensorOperator P c = 0 := by
    ext z
    have : ∀ b, productTensorOperator P b z = linearCombination R (fun x => ∏ j, P j (single (x j) 1) (z j)) b := fun b => by
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp [hf, hg]
      | single x r => rw [linearCombination_single, ← smul_single_one x r, map_smul, Finsupp.smul_apply, productTensorOperator_single_apply]
    rw [this]
    exact key Finset.univ (fun j x => P j (single x 1) (z j)) (fun j _ => ⟨z j, rfl⟩) fun j hj => absurd (Finset.mem_univ j) hj
  have one : ∀ i d, productTensorOperator (Function.update (fun _ => 1) i (P i)) d - d ∈ M := fun i d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, add_sub_add_comm]; exact M.add_mem hf hg
    | single x r =>
      rw [← smul_single_one x r, map_smul, ← smul_sub, tensorOperator_update_single]
      refine M.smul_mem _ ?_
      have := hM i x _ (hP i (single (x i) 1))
      rwa [mapDomain_sub, mapDomain_single, Function.update_eq_self] at this
  have step : ∀ s : Finset κ, productTensorOperator (fun j => if j ∈ s then P j else 1) c - c ∈ M := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [productTensorOperator_one]
    | insert i s hi ih =>
      have e : (fun j => if j ∈ insert i s then P j else 1) =
          fun j => Function.update (fun k => (1 : Module.End R (X k →₀ R))) i (P i) j * (if j ∈ s then P j else 1) := funext fun j => by
        rcases eq_or_ne j i with rfl | ne
        · simp [hi]
        · simp [ne, Function.update_of_ne ne]
      rw [e, ← productTensorOperator_mul, Module.End.mul_apply]
      simpa using M.add_mem (one i (productTensorOperator (fun j => if j ∈ s then P j else 1) c)) ih
  have := step Finset.univ
  simp only [Finset.mem_univ, if_true, z0, zero_sub] at this
  exact M.neg_mem_iff.1 this

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
