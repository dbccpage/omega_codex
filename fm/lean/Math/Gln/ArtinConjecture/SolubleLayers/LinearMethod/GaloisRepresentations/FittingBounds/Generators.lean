import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.IdealsAndMinors
namespace ArtinSoluble.L.Rep.Rows
open Matrix ArtinSoluble.R.Divides
variable {C ι κ ν α : Type} [CommRing C] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν] {I : Ideal C}

theorem det_mem (S : ι → Set (ι → C)) (h : ∀ M : Matrix ι ι C, (∀ i, M i ∈ S i) → M.det ∈ I) (M : Matrix ι ι C)
    (hM : ∀ i, M i ∈ Submodule.span C (S i)) : M.det ∈ I := by
  suffices ∀ s : Finset ι, (∀ i ∉ s, M i ∈ S i) → M.det ∈ I from this .univ (by simp)
  intro s
  induction s using Finset.induction generalizing M with
  | empty => exact fun k => h M (by simpa using k)
  | insert a s _ ih =>
    intro k
    suffices ∀ v ∈ Submodule.span C (S a), (M.updateRow a v).det ∈ I by simpa using this _ (hM a)
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      refine ih _ (fun i => ?_) fun i hi => ?_ <;> obtain rfl | e := eq_or_ne i a
      · rw [updateRow_self]; exact Submodule.subset_span hv
      · rw [updateRow_ne e]; exact hM i
      · rwa [updateRow_self]
      · rw [updateRow_ne e]; exact k i (by simp [e, hi])
    | zero => rw [det_eq_zero_of_row_eq_zero a (by simp)]; exact zero_mem _
    | add _ _ _ _ x y => rw [det_updateRow_add]; exact add_mem x y
    | smul _ _ _ x => rw [det_updateRow_smul]; exact I.mul_mem_left _ x

theorem det_mem_of_injective {M : Matrix ι ι C} (h : Function.Injective M → M.det ∈ I) : M.det ∈ I := by
  by_contra n
  exact n (h fun i j e => not_not.1 fun k => n (det_zero_of_row_eq k e ▸ zero_mem _))

theorem det_eq_zero (v : κ → ι → C) (h : Fintype.card κ < Fintype.card ι) (M : Matrix ι ι C)
    (hM : ∀ i, M i ∈ Submodule.span C (.range v)) : M.det = 0 := by
  refine det_mem (I := ⊥) _ (fun M k => det_mem_of_injective fun j => ?_) M hM
  choose a ha using k
  exact absurd (Fintype.card_le_of_injective a fun x y e => j (by rw [← ha, e, ha])) h.not_ge

theorem fittLe_zero {N : Submodule C (ι → C)} {g : α → ι → C} {A : Set α} (hN : N ≤ .span C (g '' A))
    (h : ∀ a : ι → α, (∀ i, a i ∈ A) → (of fun i => g (a i)).det ∈ I) : FittLe N 0 I := fun t M hM => by
  refine det_mem (fun _ => g '' A) (fun M k => ?_) M fun i => hN (by simpa using hM i)
  choose a ha e using k
  simpa only [e] using! h a ha

theorem fittLe_of {g : α → ι → C} {A : Set α} {k : ℕ} (n : ℕ) (hn : Fintype.card ι = n + k)
    (h : ∀ (e : ι ≃ Fin n ⊕ Fin k) (a : Fin n → α) (t : Fin k → ι), (∀ i, a i ∈ A) →
      (of fun q => (e q).elim (fun i => g (a i)) fun i => Pi.single (t i) 1).det ∈ I) :
    FittLe (.span C (g '' A)) k I := fun t => by
  classical
  rw [← Submodule.span_union]
  refine det_mem _ fun M hM => det_mem_of_injective fun j => ?_
  have c : (Finset.univ.filter fun i => M i ∉ g '' A).card ≤ k := by
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.image t) M (fun i hi => ?_) j.injOn).trans
      (Finset.card_image_le.trans (by simp))
    simpa using (hM i).resolve_left (Finset.mem_filter.1 hi).2
  obtain ⟨s, hs, cs⟩ := Finset.exists_superset_card_eq c (by omega)
  obtain ⟨e, he⟩ : ∃ e : Fin n ⊕ Fin k ≃ ι, ∀ i, M (e (.inl i)) ∈ g '' A := by
    have a : Fin n ≃ {i // i ∉ s} := Fintype.equivOfCardEq (by simp [cs, hn])
    have b : Fin k ≃ {i // i ∈ s} := Fintype.equivOfCardEq (by simp [cs])
    exact ⟨((a.sumCongr b).trans (.sumComm _ _)).trans (.sumCompl _), fun i =>
      not_not.1 fun x => (a i).2 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, x⟩))⟩
  refine det_mem (fun q => (e.symm q).elim (fun _ => g '' A) fun _ => .range (Pi.basisFun C ι)) (fun M k => ?_) M ?_
  · rw [e.surjective.forall] at k
    simp only [Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr] at k
    choose a ha ea using k.1
    choose t et using k.2
    convert h e.symm a t ha using 2
    ext q r
    obtain ⟨i | i, rfl⟩ := e.surjective q <;> simp [ea, ← et]
  · rw [e.surjective.forall]
    simp only [Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => Submodule.subset_span (he i), fun _ => Module.Basis.mem_span _ _⟩

theorem complementaryMinor_mul (E : Matrix ι ι C) (X : Matrix ι (ι ⊕ ι) C) (a) : complementaryMinor (E * X) a = E.det * complementaryMinor X a := by
  have := det_mul (fromBlocks 1 0 0 E) (fromRows ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) C).submatrix a id) X)
  simpa [fromBlocks_mul_fromRows, complementaryMinor] using this

theorem exists_factor (e : ι ≃ κ ⊕ ν) {z x : κ → ι ⊕ ι → C} (h : ∀ i, z i ∈ Submodule.span C (.range x)) :
    ∃ c, ∀ l a, complementaryMinor (of fun q => (e q).elim z l) a = c * complementaryMinor (of fun q => (e q).elim x l) a := by
  classical
  choose E hE using fun i => (Submodule.mem_span_range_iff_exists_fun C).1 (h i)
  refine ⟨((fromBlocks (of E) 0 0 1).submatrix e e).det, fun l a => ?_⟩
  rw [← complementaryMinor_mul]
  congr 1
  ext q r
  rw [mul_apply, ← e.symm.sum_comp]
  obtain ⟨i | i, rfl⟩ := e.symm.surjective q <;> simp [← hE, Matrix.one_apply]

end ArtinSoluble.L.Rep.Rows
