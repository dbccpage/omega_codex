import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WedgeContractionStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantWedgeContractionRelations
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

theorem sgn_sq (j : Fin d) (S : Finset (Fin d)) : sgn j S * sgn j S = 1 := by
  simp [sgn, ← mul_pow]

theorem sgn_insert (j k : Fin d) (S : Finset (Fin d)) (h : k ∉ S) :
    sgn j (insert k S) = if k < j then -sgn j S else sgn j S := by
  unfold sgn
  rw [Finset.filter_insert]
  split_ifs with hk
  · rw [Finset.card_insert_of_notMem (by simp [h]), pow_succ]
    ring
  · rfl

theorem sgn_erase (j k : Fin d) (S : Finset (Fin d)) (h : k ∈ S) :
    sgn j (S.erase k) = if k < j then -sgn j S else sgn j S := by
  have h1 := sgn_insert j k (S.erase k) (Finset.notMem_erase k S)
  rw [Finset.insert_erase h] at h1
  split_ifs with hk <;> simp_all

theorem eps_eps (j j' : Fin d) (φ : Finset (Fin d) → V) :
    eps j (eps j' φ) = -eps j' (eps j φ) := by
  funext S
  simp only [eps, Pi.neg_apply]
  by_cases hjj : j = j'
  · subst hjj
    simp
  by_cases h : j ∈ S <;> by_cases h' : j' ∈ S <;>
    simp [h, h', hjj, Ne.symm hjj, Finset.mem_erase]
  rw [Finset.erase_right_comm, sgn_erase j' j S h, sgn_erase j j' S h', smul_smul, smul_smul, ← neg_smul]
  congr 1
  rcases lt_or_gt_of_ne hjj with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

theorem iota_iota (j j' : Fin d) (φ : Finset (Fin d) → V) :
    iota j (iota j' φ) = -iota j' (iota j φ) := by
  funext S
  simp only [iota, Pi.neg_apply]
  by_cases hjj : j = j'
  · subst hjj
    simp
  by_cases h : j ∈ S <;> by_cases h' : j' ∈ S <;>
    simp [h, h', hjj, Ne.symm hjj, Finset.mem_insert]
  have e : sgn j (insert j' (insert j S)) = if j' < j then -sgn j (insert j S) else sgn j (insert j S) :=
    sgn_insert _ _ _ (by simp [h', Ne.symm hjj])
  have e' : sgn j' (insert j' (insert j S)) =
      if j < j' then -sgn j' (insert j' S) else sgn j' (insert j' S) := by
    rw [Finset.insert_comm]
    exact sgn_insert _ _ _ (by simp [h, hjj])
  rw [Finset.insert_comm j j' S, e', smul_smul, smul_smul, ← neg_smul, e]
  congr 1
  rcases lt_or_gt_of_ne hjj with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

theorem eps_iota_self (j : Fin d) (φ : Finset (Fin d) → V) (S : Finset (Fin d)) :
    eps j (iota j φ) S = if j ∈ S then φ S else 0 := by
  simp only [eps, iota]
  split_ifs with h h'
  · simp at h'
  · rw [Finset.insert_erase h, smul_smul, sgn_sq, one_smul]
  · rfl

theorem eps_iota (j j' : Fin d) (φ : Finset (Fin d) → V) :
    eps j (iota j' φ) + iota j' (eps j φ) = if j = j' then φ else 0 := by
  funext S
  by_cases hjj : j = j'
  · subst hjj
    rw [Pi.add_apply, eps_iota_self, if_pos rfl]
    by_cases h : j ∈ S <;> simp [iota, eps, h, smul_smul, sgn_sq]
  simp only [eps, iota, Pi.add_apply, if_neg hjj, Pi.zero_apply]
  by_cases h : j ∈ S <;> by_cases h' : j' ∈ S <;>
    simp [h, h', hjj, Ne.symm hjj, Finset.mem_erase, Finset.mem_insert]
  rw [Finset.erase_insert_of_ne (Ne.symm hjj), smul_smul, smul_smul, ← add_smul]
  have e : sgn j' (insert j' (S.erase j)) =
      if j < j' then -sgn j' (insert j' S) else sgn j' (insert j' S) := by
    rw [← Finset.erase_insert_of_ne (Ne.symm hjj)]
    exact sgn_erase _ _ _ (by simp [h])
  rw [e, sgn_insert j j' S h']
  refine smul_eq_zero_of_left ?_ _
  rcases lt_or_gt_of_ne hjj with hl | hl <;> simp [hl, not_lt.2 hl.le] <;> ring

theorem eps_pointwise (j : Fin d) (φ : Finset (Fin d) → V) (A : Module.End ℂ V) :
    eps j (pw A φ) = pw A (eps j φ) := by
  funext S
  by_cases h : j ∈ S <;> simp [eps, pw, h, map_zsmul]

theorem iota_pointwise (j : Fin d) (φ : Finset (Fin d) → V) (A : Module.End ℂ V) :
    iota j (pw A φ) = pw A (iota j φ) := by
  funext S
  by_cases h : j ∈ S <;> simp [iota, pw, h, map_zsmul]

theorem koszulDifferential_eq_sum (a b : ℕ) (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V)
    (φ : Finset (Fin (a * b)) → V) :
    dK E φ = ∑ x : Fin a, ∑ y : Fin b, eps (ix x y) (pw (E (Fin.castAdd b x) (Fin.natAdd a y)) φ) := by
  funext S
  simp only [Finset.sum_apply]
  rw [← Fintype.sum_prod_type' (fun x y =>
    eps (ix x y) (pw (E (Fin.castAdd b x) (Fin.natAdd a y)) φ) S),
    ← Equiv.sum_comp finProdFinEquiv.symm]
  have e : ∀ j : Fin (a * b), eps (ix (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
      (pw (E (Fin.castAdd b (finProdFinEquiv.symm j).1) (Fin.natAdd a (finProdFinEquiv.symm j).2)) φ) S =
      if j ∈ S then sgn j S • E (Fin.castAdd b (finProdFinEquiv.symm j).1)
        (Fin.natAdd a (finProdFinEquiv.symm j).2) (φ (S.erase j)) else 0 := by
    intro j
    have hj : ix (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 = j :=
      finProdFinEquiv.apply_symm_apply j
    rw [hj]
    rfl
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_ite_mem, Finset.univ_inter]
  simp [dK, LinearMap.pi_apply]

end ArtinAllFieldsLemmas.KostantWedgeContractionRelations

theorem ArtinAllFieldsProofs.P3_11.canonicalAnticommutationRelations_holds : ArtinAllFieldsProofs.P3_11.CanonicalAnticommutationRelations := by
  unfold ArtinAllFieldsProofs.P3_11.CanonicalAnticommutationRelations
  refine ⟨?_, ?_⟩
  · intro V _ _ d j j' φ A
    exact ⟨ArtinAllFieldsLemmas.KostantWedgeContractionRelations.eps_eps j j' φ, ArtinAllFieldsLemmas.KostantWedgeContractionRelations.iota_iota j j' φ,
      ArtinAllFieldsLemmas.KostantWedgeContractionRelations.eps_iota j j' φ, ArtinAllFieldsLemmas.KostantWedgeContractionRelations.eps_pointwise j φ A,
      ArtinAllFieldsLemmas.KostantWedgeContractionRelations.iota_pointwise j φ A, ArtinAllFieldsLemmas.KostantWedgeContractionRelations.eps_iota_self j φ⟩
  · intro V _ _ a b E φ
    exact ArtinAllFieldsLemmas.KostantWedgeContractionRelations.koszulDifferential_eq_sum a b E φ

end
