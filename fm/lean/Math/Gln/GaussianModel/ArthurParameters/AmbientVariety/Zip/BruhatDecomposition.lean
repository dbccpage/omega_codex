import Mathlib

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset

set_option linter.unusedSectionVars false

variable {I R S : Type} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S] {A A' B B' C : Finset I} {M X Y : Matrix I I R} {v : I → R}
  {g : GL I R}

def Within (A : Finset I) (v : I → R) : Prop := ∀ i ∉ A, v i = 0

def Sends (M : Matrix I I R) (A B : Finset I) : Prop := ∀ i ∉ B, ∀ j ∈ A, M i j = 0

theorem within_single {j : I} (h : j ∈ A) : Within A (Pi.single j 1 : I → R) := fun _ n => Pi.single_eq_of_ne (ne_of_mem_of_not_mem h n).symm _

theorem Sends.mulVec (h : Sends M A B) (w : Within A v) : Within B (M *ᵥ v) := fun i n =>
  sum_eq_zero fun j _ => by by_cases m : j ∈ A; exacts [by simp [h i n j m], by simp [w j m]]

theorem sends_iff : Sends M A B ↔ ∀ v, Within A v → Within B (M *ᵥ v) :=
  ⟨fun h _ => h.mulVec, fun h i n j m => by simpa using h _ (within_single m) i n⟩

theorem Sends.mul (h : Sends X B C) (h' : Sends Y A B) : Sends (X * Y) A C := fun i n j m => h.mulVec (v := (Y · j)) (h' · · j m) i n

theorem Sends.mono (h : Sends M A B) (a : A' ⊆ A) (b : B ⊆ B') : Sends M A' B' := fun i n j m => h i (n <| b ·) j (a m)

theorem sends_one (h : A ⊆ B) : Sends (1 : Matrix I I R) A B := fun _ n _ m => one_apply_ne (ne_of_mem_of_not_mem (h m) n).symm

theorem sends_empty : Sends M ∅ B := by simp [Sends]

theorem Sends.map (h : Sends M A B) (f : R →+* S) : Sends (M.map f) A B := fun i n j m => by simp [h i n j m]

theorem Sends.of_map {f : R →+* S} (h : Sends (M.map f) A B) (inj : Function.Injective f) : Sends M A B := fun i n j m =>
  inj (by simpa using h i n j m)

def block (M : Matrix I I R) (B A : Finset I) : Matrix B A R := M.submatrix (↑) (↑)

@[simp] theorem block_apply (i : B) (j : A) : block M B A i j = M i j := rfl

@[simp] theorem block_one : block (1 : Matrix I I R) A A = 1 := submatrix_one _ Subtype.val_injective

theorem Within.sum (w : Within A v) (u : I → R) : ∑ j, u j * v j = ∑ j : A, u j * v j := by
  rw [sum_coe_sort A fun j => u j * v j]; exact (sum_subset (subset_univ _) fun j _ n => by simp [w j n]).symm

theorem Sends.block_mul (h : Sends Y A B) : block (X * Y) C A = block X C B * block Y B A :=
  Matrix.ext fun i j => Within.sum (v := (Y · j)) (h · · j j.2) (X i)

theorem Sends.block_inv (h : Sends g.1 A B) : block g⁻¹.1 A B * block g.1 B A = 1 := by rw [← h.block_mul, g.inv_mul, block_one]

theorem Sends.card_le [Nontrivial R] (h : Sends g.1 A B) : #A ≤ #B := by
  have := (rank_mul_le_left (block g⁻¹.1 A B) (block g.1 B A)).trans (rank_le_card_width _)
  rw [h.block_inv] at this; simpa using this

theorem Sends.inv (h : Sends g.1 A B) (e : #A = #B := by rfl) : Sends g⁻¹.1 B A := fun i n j m => by
  have z : block g⁻¹.1 Aᶜ B * block g.1 B A = 0 := by
    rw [← h.block_mul, g.inv_mul]; exact Matrix.ext fun i j => sends_one subset_rfl i.1 (mem_compl.1 i.2) j.1 j.2
  have := congr($z * block g⁻¹.1 A B)
  rw [Matrix.mul_assoc, (mul_eq_one_comm_of_equiv (equivOfCardEq e)).1 h.block_inv, Matrix.mul_one, Matrix.zero_mul] at this
  exact congr($this ⟨i, mem_compl.2 n⟩ ⟨j, m⟩)

def principalMinor (M : Matrix I I R) (A : Finset I) : R := (block M A A).det

def signedMinor (M : Matrix I I R) (B A : Finset I) : R := if h : #B = #A then ((block M B A).submatrix id (equivOfCardEq h)).det else 0

theorem principalMinor_map (f : R →+* S) : principalMinor (M.map f) A = f (principalMinor M A) := (f.map_det (block M A A)).symm

theorem minor_map₂ (f : R →+* S) : signedMinor (M.map f) B A = f (signedMinor M B A) := by
  unfold signedMinor; split_ifs; exacts [by rw [f.map_det]; rfl, by simp]

@[simp] theorem principalMinor_empty : principalMinor M ∅ = 1 := det_isEmpty

@[simp] theorem principalMinor_one : principalMinor (1 : Matrix I I R) A = 1 := by simp [principalMinor]

theorem principalMinor_transpose₂ : principalMinor Mᵀ A = principalMinor M A := det_transpose (block M A A)

theorem Sends.transpose (h : Sends M A B) : Sends Mᵀ Bᶜ Aᶜ := fun i n j m => h j (mem_compl.1 m) i (by simpa using n)

theorem Sends.principalMinor_mul_of_sends (h : Sends Y A A) : principalMinor (X * Y) A = principalMinor X A * principalMinor Y A := by simp [principalMinor, h.block_mul]

theorem Sends.isUnit (h : Sends g.1 A A) : IsUnit (principalMinor g.1 A) := isUnit_det_of_left_inverse h.block_inv

theorem Sends.minor_mul_eq_minor_mul_principalMinor (h : Sends Y A A) : signedMinor (X * Y) B A = signedMinor X B A * principalMinor Y A := by
  unfold signedMinor; split_ifs with e
  · rw [h.block_mul, ← submatrix_mul_equiv _ _ _ (equivOfCardEq e), det_mul, det_submatrix_equiv_self, principalMinor]
  · simp

theorem Sends.minor_mul_eq_principalMinor_mul_minor (h : Sends Y A B) : signedMinor (X * Y) B A = principalMinor X B * signedMinor Y B A := by
  unfold signedMinor; split_ifs with e
  · rw [h.block_mul, principalMinor, ← det_mul]; rfl
  · simp

theorem Sends.principalMinor_eq_mul_inter_compl (h : Sends M C C) (A : Finset I) : principalMinor M A = principalMinor M (A ∩ C) * principalMinor M (A ∩ Cᶜ) := by
  have : principalMinor M A = principalMinor M (A ∩ C ∪ A ∩ Cᶜ) := by rw [← inter_union_distrib_left]; simp
  rw [this, principalMinor, ← det_submatrix_equiv_self (Equiv.Finset.union (A ∩ C) (A ∩ Cᶜ) (by simp +contextual [Finset.disjoint_left])), principalMinor, principalMinor,
    ← det_fromBlocks_zero₂₁ _ (block M (A ∩ C) (A ∩ Cᶜ))]
  congr 1; ext (i | i) (j | j)
  exacts [rfl, rfl, h i (mem_compl.1 (mem_inter.1 i.2).2) j (mem_inter.1 j.2).2, rfl]

theorem exists_within (e : #B = #A) (u : B → R) : ∃ v, Within A v ∧ (fun j => v (equivOfCardEq e j)) = u :=
  ⟨fun j => if h : j ∈ A then u ((equivOfCardEq e).symm ⟨j, h⟩) else 0, fun _ n => dite_eq_right n, by simp⟩

theorem Within.block (w : Within A v) (e : #B = #A) :
    (block M B A).submatrix id (equivOfCardEq e) *ᵥ (fun j => v (equivOfCardEq e j)) = fun i : B => (M *ᵥ v) i :=
  funext fun i => ((equivOfCardEq e).sum_comp fun j => M i j * v j).trans (w.sum (M i)).symm

theorem exists_solution (M : Matrix I I R) (e : #B = #A) (w : I → R) : ∃ v, Within A v ∧ ∀ i ∈ B, (M *ᵥ v) i = signedMinor M B A * w i := by
  obtain ⟨v, h, k⟩ := exists_within e (((block M B A).submatrix id (equivOfCardEq e)).cramer (w ·))
  have := h.block (M := M) e
  rw [k, mulVec_cramer] at this
  exact ⟨v, h, fun i m => by rw [signedMinor, dite_eq_left e]; exact congr($this ⟨i, m⟩).symm⟩

theorem minor_ne_zero_iff [IsDomain R] (e : #B = #A) : signedMinor M B A ≠ 0 ↔ ∀ v, Within A v → (∀ i ∈ B, (M *ᵥ v) i = 0) → v = 0 := by
  rw [signedMinor, dite_eq_left e, Ne, ← exists_mulVec_eq_zero_iff]
  constructor
  · refine fun h v w z => funext fun j => by_contra fun n => h ⟨_, fun k => n ?_, (w.block e).trans (funext fun i => z i i.2)⟩
    simpa using congr($k ((equivOfCardEq e).symm ⟨j, by_contra (n <| w j ·)⟩))
  · rintro h ⟨u, n, z⟩
    obtain ⟨v, w, rfl⟩ := exists_within e u
    rw [w.block] at z
    exact n (h v w (fun i m => congr($z ⟨i, m⟩)) ▸ rfl)

theorem exists_triangular {K Q : Type} [Field K] {ρ : I → ℕ} (inj : Function.Injective ρ) (U : GL I K) {A : Q → Finset I}
    (chain : ∀ s t, A s ⊆ A t ∨ A t ⊆ A s) : ∃ (g : GL I K) (B : Q → Finset I), (∀ i j, ρ j < ρ i → g i j = 0) ∧
      (∀ s t, A s ⊆ A t → B s ⊆ B t) ∧ ∀ s, Sends (g⁻¹ * U).1 (A s) (B s) ∧ #(B s) = #(A s) := by
  classical
  let L (j : I) (v : I → K) := v j ≠ 0 ∧ ∀ i, ρ j < ρ i → v i = 0
  have ex (j) : ∃ v, L j v ∧ ∀ s w, L j w → Within (A s) (U⁻¹.1 *ᵥ w) → Within (A s) (U⁻¹.1 *ᵥ v) := by
    by_cases h : ∃ s, ∃ w, L j w ∧ Within (A s) (U⁻¹.1 *ᵥ w)
    · obtain ⟨s, ⟨v, l, w⟩, min⟩ := exists_minimalFor_of_wellFoundedLT _ A h
      exact ⟨v, l, fun t u l k i n => w i (n <| (chain s t).elim id (min ⟨u, l, k⟩) ·)⟩
    · exact ⟨Pi.single j 1, ⟨by simp, fun i l => Pi.single_eq_of_ne (by grind) _⟩, fun s w l k => (h ⟨s, w, l, k⟩).elim⟩
  choose v l min using ex
  let G : Matrix I I K := .of fun i j => v j i
  have lead (c : I → K) (n : c ≠ 0) : ∃ j, c j ≠ 0 ∧ L j (G *ᵥ c) := by
    obtain ⟨j, m, max⟩ := exists_max_image {j | c j ≠ 0} ρ (by simpa [Finset.Nonempty, funext_iff] using n)
    simp only [mem_filter, mem_univ, true_and] at m max
    have z (i a) (h : ρ a ≤ ρ j → ρ a < ρ i) : v a i * c a = 0 := by
      by_cases k : c a = 0; exacts [by simp [k], by simp [(l a).2 i (h (max a k))]]
    refine ⟨j, m, ?_, fun i h => sum_eq_zero fun a _ => z i a (·.trans_lt h)⟩
    change ∑ a, v a j * c a ≠ 0
    rw [Fintype.sum_eq_single j fun a n => z j a (·.lt_of_ne (inj.ne n))]; exact mul_ne_zero (l j).1 m
  let g : GL I K := .mkOfDetNeZero G fun z => by
    obtain ⟨c, n, e⟩ := exists_mulVec_eq_zero_iff.2 z
    obtain ⟨j, -, h, -⟩ := lead c n
    exact h congr($e j)
  let B (s : Q) : Finset I := {j | Within (A s) (U⁻¹.1 *ᵥ v j)}
  have mem (s j) : j ∈ B s ↔ Within (A s) (U⁻¹.1 *ᵥ v j) := by simp only [B, mem_filter, mem_univ, true_and]
  refine ⟨g, B, fun i j => (l j).2 i, fun s t h j m => (mem ..).2 fun i n => (mem ..).1 m i (n <| h ·), fun s => ?_⟩
  have back : Sends (U⁻¹ * g).1 (B s) (A s) := fun i n j m => (mem ..).1 m i n
  suffices h : Sends (g⁻¹ * U).1 (A s) (B s) from ⟨h, back.card_le.antisymm h.card_le⟩
  refine sends_iff.2 fun u w i n => by_contra fun ne => ?_
  obtain ⟨j, a, b⟩ := lead ((g⁻¹ * U).1 *ᵥ u - fun j => if j ∈ B s then ((g⁻¹ * U).1 *ᵥ u) j else 0) fun z => ne <| by
    simpa only [Pi.sub_apply, ite_eq_right n, sub_zero, Pi.zero_apply] using congr($z i)
  suffices j ∈ B s from a (by simp only [Pi.sub_apply, ite_eq_left this, sub_self])
  refine (mem ..).2 (min j s _ b fun i n => ?_)
  rw [mulVec_mulVec, show U⁻¹.1 * G = (U⁻¹ * g).1 from rfl, mulVec_sub, Pi.sub_apply, mulVec_mulVec, ← Units.val_mul,
    back.mulVec (fun _ n => ite_eq_right n) i n]
  simpa [mul_assoc] using w i n

end ArthurParameters.Ambient.Zip
