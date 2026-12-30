import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.BinetCauchy
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NilpotencyTransferInFamily
open Matrix ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Matrix Classical

variable {R : Type} [CommRing R]

abbrev SubsetOfCard (n i : ℕ) : Type := {s : Finset (Fin n) // s.card = i}

theorem cb {i n : ℕ} (A : Matrix (Fin i) (Fin n) R) (B : Matrix (Fin n) (Fin i) R) :
    (A * B).det = ∑ U : SubsetOfCard n i,
      (A.submatrix id (U.1.orderEmbOfFin U.2)).det * (B.submatrix (U.1.orderEmbOfFin U.2) id).det := by
  rw [PolarisedDeformation.kf.det_mul_rect]
  set F : (Fin i → Fin n) → R := fun J => (∏ a, A a (J a)) * (B.submatrix J id).det with hF
  have rhs : ∀ U : SubsetOfCard n i,
      (A.submatrix id (U.1.orderEmbOfFin U.2)).det * (B.submatrix (U.1.orderEmbOfFin U.2) id).det =
      ∑ π : Equiv.Perm (Fin i), F ((U.1.orderEmbOfFin U.2) ∘ π) := by
    intro U
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    have e : (B.submatrix ((U.1.orderEmbOfFin U.2) ∘ π) id) =
        (B.submatrix (U.1.orderEmbOfFin U.2) id).submatrix π id := by
      ext; simp
    simp only [hF, e, Matrix.det_permute, Matrix.transpose_apply, Matrix.submatrix_apply, id,
      Function.comp_apply, Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [rhs]
  rw [← Fintype.sum_prod_type']
  set Φ : SubsetOfCard n i × Equiv.Perm (Fin i) → (Fin i → Fin n) := fun x => (x.1.1.orderEmbOfFin x.1.2) ∘ x.2 with hΦ
  have Φinj : Function.Injective Φ := by
    rintro ⟨⟨s, hs⟩, π⟩ ⟨⟨s', hs'⟩, π'⟩ h
    have r : Set.range (Φ ⟨⟨s, hs⟩, π⟩) = Set.range (Φ ⟨⟨s', hs'⟩, π'⟩) := by rw [h]
    simp only [hΦ, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin,
      Finset.coe_inj] at r
    subst r
    have : π = π' := by
      ext a
      have := congrFun h a
      simp only [hΦ, Function.comp_apply] at this
      exact congrArg Fin.val ((s.orderEmbOfFin hs).injective this)
    subst this; rfl
  have zero : ∀ J, J ∉ Finset.univ.image Φ → F J = 0 := by
    intro J hJ
    have ni : ¬ Function.Injective J := by
      intro inj
      apply hJ
      have hc : (Finset.univ.map ⟨J, inj⟩).card = i := by simp
      have mem : ∀ a, J a ∈ Finset.univ.map ⟨J, inj⟩ := fun a => by simp
      have ex : ∀ a, ∃ k, (Finset.univ.map ⟨J, inj⟩).orderEmbOfFin hc k = J a := fun a => by
        have := mem a
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ hc] at this
        exact this
      choose πf hπf using ex
      have πinj : Function.Injective πf := fun a b h => inj (by rw [← hπf a, ← hπf b, h])
      let π : Equiv.Perm (Fin i) := Equiv.ofBijective πf (Finite.injective_iff_bijective.1 πinj)
      refine Finset.mem_image.2 ⟨⟨⟨_, hc⟩, π⟩, Finset.mem_univ _, ?_⟩
      funext a
      simp only [hΦ, Function.comp_apply, π, Equiv.ofBijective_apply]
      exact hπf a
    obtain ⟨a, b, hab, hne⟩ : ∃ a b, J a = J b ∧ a ≠ b := by
      by_contra! hc
      exact ni fun a b h => hc a b h
    simp only [hF]
    rw [Matrix.det_zero_of_row_eq hne (by ext; simp [hab]), mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Φ)) (fun J _ h => zero J h),
    Finset.sum_image (fun x _ y _ h => Φinj h)]

variable {n : ℕ}

theorem minorsM_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    minorsM i (A * B) = minorsM i A * minorsM i B := by
  ext s t
  simp only [minorsM, Matrix.mul_apply]
  have : (A * B).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) =
      A.submatrix (s.1.orderEmbOfFin s.2) id * B.submatrix id (t.1.orderEmbOfFin t.2) := by
    ext a b; simp [Matrix.mul_apply]
  rw [this, cb]
  rfl

theorem minorsM_map {R' : Type} [CommRing R'] (f : R →+* R') (i : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    minorsM i (A.map f) = (minorsM i A).map f := by
  ext s t
  simp only [minorsM, Matrix.map_apply, RingHom.map_det]
  rfl

theorem minorsM_diag (i : ℕ) (v : Fin n → R) :
    minorsM i (Matrix.diagonal v) = Matrix.diagonal fun s : SubsetOfCard n i => ∏ a, v (s.1.orderEmbOfFin s.2 a) := by
  ext s t
  by_cases h : s = t
  · subst h
    simp only [minorsM, Matrix.diagonal_apply_eq]
    rw [show (s.1.orderEmbOfFin s.2 : Fin i → Fin n) = ((s.1.orderEmbOfFin s.2).toEmbedding : Fin i → Fin n) from rfl,
      Matrix.submatrix_diagonal_embedding, Matrix.det_diagonal]
    rfl
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨x, hxs, hxt⟩ : ∃ x ∈ s.1, x ∉ t.1 := by
      by_contra! hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [s.2, t.2])))
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ s.2] at hxs
    obtain ⟨a, ha⟩ := hxs
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply]
    refine Matrix.diagonal_apply_ne _ fun e => hxt ?_
    rw [← ha, e]
    exact Finset.orderEmbOfFin_mem _ _ _

theorem minorsM_one (i : ℕ) : minorsM i (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Matrix.diagonal_one, minorsM_diag]
  simp

theorem minorsM_prod (i : ℕ) (L : List (Matrix (Fin n) (Fin n) R)) :
    minorsM i L.prod = (L.map (minorsM i)).prod := by
  induction L with
  | nil => simp [minorsM_one]
  | cons A L ih => simp [minorsM_mul, ih]

theorem ofFn_smul_prod {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (c : Fin N → R)
    (M : Fin N → Matrix ι ι R) :
    (List.ofFn fun k => c k • M k).prod = (∏ k, c k) • (List.ofFn M).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ih (fun k => c k.succ) (fun k => M k.succ), smul_mul_smul_comm]

def mm (n i a : ℕ) : ℕ := min a n + i - n

theorem exists_minors_diagonal_eq_pow_smul (i : ℕ) (d : R) (a : ℕ) :
    ∃ M, minorsM i (PadicHodge.Dm n d a) = d ^ mm n i a • M := by
  rw [PadicHodge.Dm, minorsM_diag]
  let cnt : SubsetOfCard n i → ℕ := fun s => (Finset.univ.filter fun b : Fin i => (s.1.orderEmbOfFin s.2 b).val < a).card
  have hc : ∀ s, mm n i a ≤ cnt s := by
    intro s
    have h1 : (Finset.univ.filter fun b : Fin i => ¬ (s.1.orderEmbOfFin s.2 b).val < a).card ≤
        (Finset.univ.filter fun l : Fin n => ¬ l.val < a).card :=
      Finset.card_le_card_of_injOn (fun b => s.1.orderEmbOfFin s.2 b)
        (fun b hb => by simpa using hb) (fun b _ b' _ h => (s.1.orderEmbOfFin s.2).injective h)
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun l : Fin n => l.val < a)
    have h4 : (Finset.univ.filter fun l : Fin n => l.val < a).card = min n a := by
      simp [Fin.card_filter_val_lt]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin i)))
      (fun b : Fin i => (s.1.orderEmbOfFin s.2 b).val < a)
    simp only [Finset.card_univ, Fintype.card_fin] at h2 h3
    simp only [mm, cnt]
    have : min a n = min n a := min_comm _ _
    omega
  refine ⟨Matrix.diagonal fun s => d ^ (cnt s - mm n i a), ?_⟩
  rw [← Matrix.diagonal_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply]
  rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (hc s), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one]

theorem exists_minorsM_tupleMatrix_eq_smul (i : ℕ) {N : ℕ} (h : Fin (N + 1) → Matrix (Fin n) (Fin n) R) (d : Fin N → R) (a : Fin N → ℕ) :
    ∃ B, minorsM i (PadicHodge.tup h fun k => PadicHodge.Dm n (d k) (a k)) = (∏ k, d k ^ mm n i (a k)) • B := by
  choose M hM using fun k => exists_minors_diagonal_eq_pow_smul (n := n) i (d k) (a k)
  refine ⟨minorsM i (h 0) * (List.ofFn fun k => M k * minorsM i (h k.succ)).prod, ?_⟩
  rw [PadicHodge.tup, minorsM_mul, minorsM_prod, List.map_ofFn]
  have : (minorsM i ∘ fun k => PadicHodge.Dm n (d k) (a k) * h k.succ) =
      fun k => d k ^ mm n i (a k) • (M k * minorsM i (h k.succ)) := by
    funext k; simp [Function.comp, minorsM_mul, hM k]
  rw [this, ofFn_smul_prod, Matrix.mul_smul]

theorem ofFn_reverse {α : Type} {k : ℕ} (f : Fin k → α) : (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
  congr 1
  ext; simp [Fin.rev]; omega

theorem sLeast_eq {N : ℕ} (w : Fin N → Prop) [DecidablePred w] (a : Fin N → ℕ) (i : ℕ) (hi : i ≤ n) :
    sLeast i (fun l : Fin n => (Finset.univ.filter fun k => w k ∧ l.val < a k).card) =
      ∑ k ∈ Finset.univ.filter w, mm n i (a k) := by
  set v : Fin n → ℕ := fun l => (Finset.univ.filter fun k => w k ∧ l.val < a k).card with hv
  have anti : Antitone v := fun l l' hl => Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, lt_of_le_of_lt (Fin.le_def.1 hl) hk.2⟩
  have sorted : (List.ofFn v).mergeSort (fun a b => decide (a ≤ b)) = List.ofFn (v ∘ Fin.rev) := by
    apply List.Perm.eq_of_sortedLE
    · rw [List.sortedLE_iff_pairwise]
      have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.ofFn v)
      simpa using this
    · rw [List.sortedLE_iff_pairwise, List.pairwise_ofFn]
      intro x y hxy
      exact anti (Fin.rev_le_rev.2 hxy.le)
    · rw [← ofFn_reverse]
      exact (List.mergeSort_perm _ _).trans (List.reverse_perm _).symm
  rw [sLeast, sorted, List.sum_take_ofFn]
  have e1 : ∑ j : Fin n with j.val < i, (v ∘ Fin.rev) j = ∑ l : Fin n with n - i ≤ l.val, v l := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    simp only [Function.comp_apply, Fin.revPerm_apply]
    congr 1
    simp only [Fin.val_rev, eq_iff_iff]
    have := j.2
    omega
  rw [e1]
  have hvl : ∀ l, v l = ∑ k ∈ Finset.univ.filter w, if l.val < a k then 1 else 0 := fun l => by
    rw [hv]; simp only; rw [← Finset.filter_filter, Finset.card_filter]
  rw [Finset.sum_congr rfl fun l _ => hvl l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_boole, Nat.cast_id]
  have : (((Finset.univ.filter fun l : Fin n => n - i ≤ l.val).filter fun l => l.val < a k).map Fin.valEmbedding) =
      Finset.Ico (n - i) (min (a k) n) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, lt_min h2 l.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, (lt_min_iff.1 h2).2⟩, ⟨h1, (lt_min_iff.1 h2).1⟩, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico, mm]
  omega
end ArtinAllFieldsProofs.NilpotencyTransferInFamily
