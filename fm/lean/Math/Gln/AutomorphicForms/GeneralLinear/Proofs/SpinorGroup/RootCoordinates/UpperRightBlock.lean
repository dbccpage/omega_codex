import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.RootCoordinates.ActionLaws

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorRootCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

abbrev IndicesFrom (n i : ℕ) : Finset (Fin n) := Finset.univ.filter fun b : Fin n => i ≤ b.val

theorem mem_indicesFrom {i : ℕ} (j : Fin n) : j ∈ IndicesFrom n i ↔ i ≤ j.val := by simp [IndicesFrom]

theorem vs {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (k : Fin m) : Pi.single k 1 ᵥ* M = M k := by
  rw [single_one_vecMul]; rfl

theorem vec_prod {m : ℕ} (v : Fin m → R) (l : List (Matrix (Fin m) (Fin m) R)) (h : ∀ M ∈ l, v ᵥ* M = v) :
    v ᵥ* l.prod = v := by
  induction l with
  | nil => simp
  | cons M l ih =>
    rw [List.prod_cons, ← vecMul_vecMul, h M (by simp), ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM')]

theorem lc_single (γ : Fin n → SpinorMatrix R n) (k : Fin n) : lc γ (Pi.single k 1) = γ k := by
  simp [lc, Pi.single_apply]

theorem lc_zero (γ : Fin n → SpinorMatrix R n) : lc γ 0 = 0 := by simp [lc]

theorem lc_neg (γ : Fin n → SpinorMatrix R n) (v : Fin n → R) : lc γ (-v) = -lc γ v := by
  simp [lc, Finset.sum_neg_distrib, neg_smul]

theorem blockCoordinates_apply {i : ℕ} (x : Blk n i → R) (a b : Fin n) (hab : a < b ∨ (a = b ∧ d = true)) :
    bx (d := d) x ⟨(a, b), hab⟩ = if h : a.val < i ∧ i ≤ b.val then -x ⟨(a, b), h⟩ else 0 := rfl

theorem shortPart_blockCoordinates {i : ℕ} (x : Blk n i → R) : sh (bx (d := d) x) = 0 := by
  funext j
  unfold sh
  split_ifs with h1
  · rw [blockCoordinates_apply, dif_neg (fun h => absurd h.2 (by omega))]; rfl
  · rfl

theorem uni_apply {i : ℕ} (x : Blk n i → R) (k j : Fin n) : (uni x).val k j =
    (if k = j then 1 else 0) + (if h : k.val < i ∧ i ≤ j.val then x ⟨(k, j), h⟩ else 0) := by
  show (1 + blk x) k j = _
  rw [Matrix.add_apply, Matrix.one_apply]; rfl

theorem skewPart_blockCoordinates {i : ℕ} (x : Blk n i → R) (k j : Fin n) (hk : k.val < i) :
    sk (bx (d := d) x) k j = if h : i ≤ j.val then -x ⟨(k, j), ⟨hk, h⟩⟩ else 0 := by
  by_cases hj : i ≤ j.val
  · have hkj : k < j := Fin.lt_def.2 (by omega)
    rw [dif_pos hj]; simp only [sk, of_apply, dif_pos hkj, blockCoordinates_apply, dif_pos (And.intro hk hj)]
  · rw [dif_neg hj]
    simp only [sk, of_apply]
    split_ifs with h1 h2
    · rw [blockCoordinates_apply, dif_neg (fun h => hj h.2)]
    · rw [blockCoordinates_apply, dif_neg (fun h => absurd h.2 (by omega)), neg_zero]
    · rfl

theorem rowN {i : ℕ} (x : Blk n i → R) :
    nM (bx (d := d) x) (ix n (IndicesFrom n i)) = Pi.single (ix n (IndicesFrom n i)) 1 := by
  have e0 : ∀ a : Fin n, ¬ i ≤ a.val → Pi.single (ix n (IndicesFrom n i)) (1 : R) ᵥ* eM R a = 0 := by
    intro a ha
    rw [vs]; funext B
    show eM R a (ix n (IndicesFrom n i)) B = 0
    simp only [eM, transpose_apply, fM, of_apply, Equiv.symm_apply_apply]
    rw [if_neg]
    rintro ⟨-, h⟩
    have : a ∈ IndicesFrom n i := by rw [h]; exact Finset.mem_insert_self _ _
    exact ha ((mem_indicesFrom a).1 this)
  have hN : nM (bx (d := d) x) =
      (Finset.univ.toList.map fun α => 1 + bx (d := d) x α • (eM R α.1.1 * eM R α.1.2)).prod := by
    simp only [nM, shortPart_blockCoordinates, lc_zero, zero_mul, add_zero, one_mul]
  rw [← vs (nM (bx (d := d) x)) (ix n (IndicesFrom n i)), hN]
  apply vec_prod
  intro M hM
  obtain ⟨α, -, rfl⟩ := List.mem_map.1 hM
  rw [vecMul_add, vecMul_one, vecMul_smul, ← vecMul_vecMul]
  by_cases hα : α.1.1.val < i ∧ i ≤ α.1.2.val
  · rw [e0 _ (Nat.not_le.2 hα.1), zero_vecMul, smul_zero, add_zero]
  · rw [show bx (d := d) x α = 0 from dif_neg hα, zero_smul, add_zero]

end GeneralLinearForms.Proofs₂.SpinorRootCoordinates
