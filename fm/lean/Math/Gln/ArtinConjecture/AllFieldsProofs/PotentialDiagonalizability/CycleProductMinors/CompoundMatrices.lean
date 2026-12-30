import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CycleProductMinors
open Matrix
open scoped Classical
variable {n i : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Idx (n i : ℕ) : Type := {s : Finset (Fin n) // s.card = i}

def mi (i : ℕ) (A : Matrix (Fin n) (Fin n) R) : Matrix (Idx n i) (Idx n i) R :=
  fun s t => (A.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

theorem det_rect (A : Matrix (Fin i) (Fin n) R) (B : Matrix (Fin n) (Fin i) R) :
    (A * B).det = ∑ J : Fin i → Fin n, (∏ r, A r (J r)) * (B.submatrix J id).det := by
  have h : A * B = Matrix.of fun r => ∑ j, A r j • B j := by
    ext r k; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h, Matrix.det]
  have := (detRowAlternating (R := R) (n := Fin i)).toMultilinearMap.map_sum (fun r j => A r j • B j)
  simp only [AlternatingMap.coe_multilinearMap] at this
  erw [this]
  refine Finset.sum_congr rfl fun J _ => ?_
  erw [(detRowAlternating (R := R) (n := Fin i)).toMultilinearMap.map_smul_univ]
  rfl

theorem cauchyBinet (A : Matrix (Fin i) (Fin n) R) (B : Matrix (Fin n) (Fin i) R) :
    (A * B).det = ∑ s : Idx n i, (A.submatrix id (s.1.orderEmbOfFin s.2)).det *
      (B.submatrix (s.1.orderEmbOfFin s.2) id).det := by
  rw [det_rect, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun J : Fin i → Fin n => J.Injective))]
  · have e : ∀ s : Idx n i, (A.submatrix id (s.1.orderEmbOfFin s.2)).det *
        (B.submatrix (s.1.orderEmbOfFin s.2) id).det = ∑ σ : Equiv.Perm (Fin i),
          (∏ r, A r (s.1.orderEmbOfFin s.2 (σ r))) *
            (B.submatrix (fun r => s.1.orderEmbOfFin s.2 (σ r)) id).det := by
      intro s
      rw [← Matrix.det_transpose (A.submatrix id _), Matrix.det_apply', Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have : (B.submatrix (fun r => s.1.orderEmbOfFin s.2 (σ r)) id).det =
          (Equiv.Perm.sign σ : ℤ) * (B.submatrix (s.1.orderEmbOfFin s.2) id).det :=
        Matrix.det_permute σ (B.submatrix (s.1.orderEmbOfFin s.2) id)
      rw [this]; simp only [transpose_apply, submatrix_apply, id]; ring
    simp only [e]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => fun r => x.1.1.orderEmbOfFin x.1.2 (x.2 r)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (x.1.1.orderEmbOfFin x.1.2).injective.comp x.2.injective⟩
    · rintro ⟨s, σ⟩ _ ⟨t, τ⟩ _ h
      have hs : ∀ (s : Idx n i) (σ : Equiv.Perm (Fin i)), s.1 = Finset.univ.image fun r => s.1.orderEmbOfFin s.2 (σ r) := by
        intro s σ
        conv_lhs => rw [← Finset.image_orderEmbOfFin_univ s.1 s.2, ← Finset.image_univ_equiv σ, Finset.image_image]
        rfl
      obtain rfl : s = t := Subtype.ext (by rw [hs s σ, hs t τ]; exact congrArg (fun f => Finset.univ.image f) h)
      exact Prod.ext rfl (Equiv.ext fun r => (s.1.orderEmbOfFin s.2).injective (congrFun h r))
    · intro J hJ
      have hJ' : J.Injective := (Finset.mem_filter.1 hJ).2
      let s : Idx n i := ⟨Finset.univ.image J, by rw [Finset.card_image_of_injective _ hJ']; simp⟩
      let g : Fin i → Fin i := fun r => (s.1.orderIsoOfFin s.2).symm ⟨J r, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hg : g.Injective := fun a b h => hJ' (by simpa [g] using h)
      refine ⟨(s, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg)), Finset.mem_univ _, ?_⟩
      funext r
      simp [g, ← Finset.coe_orderIsoOfFin_apply]
  · intro J _ hJ
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, J a = J b ∧ a ≠ b :=
      Function.not_injective_iff.1 fun h => hJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Matrix.det_zero_of_row_eq hne (by funext c; simp [hab]), mul_zero]

theorem compoundMatrix_mul (A B : Matrix (Fin n) (Fin n) R) : mi i (A * B) = mi i A * mi i B := by
  ext s t
  rw [mi, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, cauchyBinet, Matrix.mul_apply]
  rfl

theorem compound_map₂ (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) : mi i (A.map f) = (mi i A).map f := by
  ext s t
  simp only [mi, Matrix.map_apply, Matrix.submatrix_map, RingHom.map_det, RingHom.mapMatrix_apply]

theorem compound_diagonal (d : Fin n → R) : mi i (diagonal d) = diagonal fun s : Idx n i => ∏ l ∈ s.1, d l := by
  ext s t
  by_cases h : s = t
  · subst h
    rw [mi, submatrix_diagonal _ _ (s.1.orderEmbOfFin s.2).injective, det_diagonal, diagonal_apply_eq]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s.1 s.2,
      Finset.prod_image fun a _ b _ h => (s.1.orderEmbOfFin s.2).injective h]
    rfl
  · rw [diagonal_apply_ne _ h, mi]
    obtain ⟨a, ha, hat⟩ : ∃ a ∈ s.1, a ∉ t.1 := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [s.2, t.2])))
    obtain ⟨r, hr⟩ : ∃ r, s.1.orderEmbOfFin s.2 r = a := by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact ha
    refine det_eq_zero_of_row_eq_zero r fun c => ?_
    rw [submatrix_apply, diagonal_apply_ne]
    intro e
    exact hat (hr ▸ e ▸ Finset.orderEmbOfFin_mem t.1 t.2 c)

theorem compound_one₂ : mi i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← diagonal_one, compound_diagonal]
  simp

def ml (n i a : ℕ) : ℕ := (Finset.univ.filter fun l : Fin n => l.val < a ∧ n - i ≤ l.val).card

theorem minCount_le_card_filter (a : ℕ) (s : Idx n i) : ml n i a ≤ (s.1.filter fun l => l.val < a).card := by
  have hi : i ≤ n := s.2 ▸ (card_finset_fin_le s.1)
  rcases le_or_gt a (n - i) with h | h
  · have : ml n i a = 0 := by
      rw [ml, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _; omega
    omega
  · have h1 : (Finset.univ.filter fun l : Fin n => ¬ l.val < a).card + ml n i a = i := by
      rw [ml, ← Finset.card_union_of_disjoint (by rw [Finset.disjoint_filter]; intro l _ h; tauto)]
      trans (Finset.univ.filter fun l : Fin n => n - i ≤ l.val).card
      · congr 1; ext l; simp; omega
      · have := Fin.card_filter_val_lt (n := n) (m := n - i)
        have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun l : Fin n => l.val < n - i)
        simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hc
        omega
    have h2 := Finset.card_filter_add_card_filter_not (s := s.1) (fun l : Fin n => l.val < a)
    have h3 : (s.1.filter fun l => ¬ l.val < a).card ≤ (Finset.univ.filter fun l : Fin n => ¬ l.val < a).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have := s.2
    omega

theorem exists_compound_step_diagonal_eq_pow_smul (d : R) (a : ℕ) : ∃ f : Idx n i → R,
    mi i (diagonal fun l : Fin n => if l.val < a then d else 1) = d ^ ml n i a • diagonal f := by
  refine ⟨fun s => d ^ ((s.1.filter fun l => l.val < a).card - ml n i a), ?_⟩
  rw [compound_diagonal, ← diagonal_smul]
  congr 1
  funext s
  rw [Pi.smul_apply, smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (minCount_le_card_filter a s), Finset.prod_ite]
  simp

theorem exists_compound_list_prod_eq_smul {N : ℕ} (d : Fin N → R) (a : Fin N → ℕ) (g : Fin N → Matrix (Fin n) (Fin n) R) :
    ∃ Q, mi i (List.ofFn fun j => (diagonal fun l : Fin n => if l.val < a j then d j else 1) * g j).prod =
      (∏ j, d j ^ ml n i (a j)) • Q := by
  induction N with
  | zero => exact ⟨1, by simp [compound_one₂]⟩
  | succ N ih =>
    obtain ⟨Q, hQ⟩ := ih (fun j => d j.succ) (fun j => a j.succ) (fun j => g j.succ)
    obtain ⟨f, hf⟩ := exists_compound_step_diagonal_eq_pow_smul (i := i) (d 0) (a 0) (n := n)
    refine ⟨diagonal f * mi i (g 0) * Q, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, compoundMatrix_mul, compoundMatrix_mul, hQ, hf, Fin.prod_univ_succ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm]

end ArtinAllFieldsProofs.CycleProductMinors
