import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.OrderedChains

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.AlternatingFaceSumSqZero

open ArtinAllFieldsProofs.Dim

theorem succAbove_swap {n : ℕ} (j : Fin (n + 1)) (k : Fin n.succ) (h : j.val ≤ k.val) :
    (Fin.succAbove j.castSucc ∘ Fin.succAbove k : Fin n → Fin (n + 2)) =
      Fin.succAbove k.succ ∘ Fin.succAbove j := by
  funext a
  ext
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp [Fin.val_succ] at * <;> omega

theorem face_face {V : Type} [PartialOrder V] (A : Adm V) {i : ℕ} (c : OrderedSimplex A (i + 2))
    (j k : Fin (i + 2)) (h : j.val ≤ k.val) :
    face A k (face A j.castSucc c) = face A j (face A k.succ c) := by
  apply Subtype.ext
  show (c.1 ∘ j.castSucc.succAbove) ∘ k.succAbove = (c.1 ∘ k.succ.succAbove) ∘ j.succAbove
  rw [Function.comp_assoc, Function.comp_assoc, succAbove_swap j k h]

theorem alt_sum {M : Type} [AddCommGroup M] (n : ℕ) (f : Fin (n + 2) → Fin (n + 1) → M)
    (hf : ∀ j k : Fin (n + 1), j.val ≤ k.val → f j.castSucc k = f k.succ j) :
    ∑ j : Fin (n + 2), ∑ k : Fin (n + 1),
      ((-1 : ℤ) ^ (j : ℕ)) • ((-1 : ℤ) ^ (k : ℕ)) • f j k = 0 := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (n + 2) × Fin (n + 1) => p.1.val ≤ p.2.val)]
  rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp => (p.2.succ, (⟨p.1.val, ?_⟩ : Fin (n + 1)))) ?_ ?_ ?_ ?_
  · have := (Finset.mem_filter.1 hp).2
    omega
  · intro p hp
    have := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    omega
  · intro p _ q _ h
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_succ] at h ⊢
    omega
  · intro q hq
    have := (Finset.mem_filter.1 hq).2
    refine ⟨(q.2.castSucc, ⟨q.1.val - 1, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show q.1.val - 1 + 1 = q.1.val
        omega
      · rfl
  · rintro ⟨j, k⟩ hp
    have h : j.val ≤ k.val := (Finset.mem_filter.1 hp).2
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 1), j'.castSucc = j :=
      ⟨⟨j.val, by omega⟩, rfl⟩
    simp only [Fin.val_castSucc] at h ⊢
    rw [hf j k h]
    simp only [smul_smul, Fin.val_succ, pow_succ]
    rw [← neg_smul]
    congr 1
    ring

end ArtinAllFieldsLemmas.AlternatingFaceSumSqZero

theorem ArtinAllFieldsProofs.Dim.chainFacesCompZero_holds : ArtinAllFieldsProofs.Dim.ChainFacesCompZero := by
  unfold ArtinAllFieldsProofs.Dim.ChainFacesCompZero
  intro V _ A
  constructor
  · intro i
    apply Finsupp.lhom_ext'
    intro c
    ext1
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
      ArtinAllFieldsProofs.Dim.bd, Finsupp.linearCombination_single, one_smul, map_sum, map_smul, Finset.smul_sum]
    exact ArtinAllFieldsLemmas.AlternatingFaceSumSqZero.alt_sum (i + 1)
      (fun j k => Finsupp.single (ArtinAllFieldsProofs.Dim.face A k (ArtinAllFieldsProofs.Dim.face A j c)) (1 : ℤ))
      (fun j k h => by rw [ArtinAllFieldsLemmas.AlternatingFaceSumSqZero.face_face A c j k h])
  · apply Finsupp.lhom_ext'
    intro c
    ext1
    simp [ArtinAllFieldsProofs.Dim.bd, ArtinAllFieldsProofs.Dim.aug, Fin.sum_univ_two]
