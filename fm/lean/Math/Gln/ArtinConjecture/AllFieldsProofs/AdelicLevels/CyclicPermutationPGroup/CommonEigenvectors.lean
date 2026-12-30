import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicPermutationEigenvector
open scoped Classical Matrix
open Matrix
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section base
variable {k : Type} [Field k] {p m : ℕ} [Fact p.Prime]

abbrev CyclicBlockIndex (p m : ℕ) : Type := Option (Fin m × {i : ZMod p // i ≠ 0})

theorem card_cyclicBlockIndex : Fintype.card (CyclicBlockIndex p m) = m * (p - 1) + 1 := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]

def fv (b : k) (j : ℕ) : CyclicBlockIndex p m → k
  | none => b ^ j
  | some (l, _) => if l.val < j then b ^ (j - l.val) else 0

def CyclicBlockBasisMatrix (b : k) (j : Fin m) : Matrix (CyclicBlockIndex p m) (ZMod p) k :=
  Matrix.of fun r i => if h : i = 0 then fv b j r else if r = some (j, ⟨i, h⟩) then 1 else 0

def CyclicShiftMatrix₅ (R : Type) [CommRing R] (t : ZMod p) : Matrix (ZMod p) (ZMod p) R :=
  Matrix.of fun a c => if a = c + t then 1 else 0

theorem Vm_apply_zero (b : k) (j : Fin m) (r : CyclicBlockIndex p m) : CyclicBlockBasisMatrix (p := p) b j r 0 = fv b j r := by simp [CyclicBlockBasisMatrix]

theorem Vm_apply_of_ne_zero (b : k) (j : Fin m) (r : CyclicBlockIndex p m) {i : ZMod p} (h : i ≠ 0) :
    CyclicBlockBasisMatrix (p := p) b j r i = if r = some (j, ⟨i, h⟩) then 1 else 0 := by simp [CyclicBlockBasisMatrix, h]

theorem eq_mul_sum_cyclicBlockBasisMatrix (b : k) (j : Fin m) (r : CyclicBlockIndex p m) : fv b (j.val + 1) r = b * ∑ i, CyclicBlockBasisMatrix (p := p) b j r i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), Vm_apply_zero]
  rcases r with _ | ⟨l, i₀⟩
  · rw [Finset.sum_eq_zero]
    · simp [fv, pow_succ, mul_comm]
    · intro i hi
      rw [Vm_apply_of_ne_zero _ _ _ (Finset.ne_of_mem_erase hi)]; simp
  · by_cases hl : l = j
    · subst hl
      rw [Finset.sum_eq_single i₀.1]
      · rw [Vm_apply_of_ne_zero _ _ _ i₀.2]; simp [fv]
      · intro i hi hne
        rw [Vm_apply_of_ne_zero _ _ _ (Finset.ne_of_mem_erase hi), if_neg]
        intro h; simp at h; exact hne (by rw [h])
      · intro h; exact absurd (Finset.mem_erase.2 ⟨i₀.2, Finset.mem_univ _⟩) h
    · rw [Finset.sum_eq_zero]
      · simp only [fv, add_zero]
        rcases lt_or_ge l.val j.val with h | h
        · rw [if_pos h, if_pos (by omega), show j.val + 1 - l.val = (j.val - l.val) + 1 by omega, pow_succ, mul_comm]
        · have : l.val ≠ j.val := fun e => hl (Fin.ext e)
          rw [if_neg (by omega), if_neg (by omega), mul_zero]
      · intro i hi
        rw [Vm_apply_of_ne_zero _ _ _ (Finset.ne_of_mem_erase hi), if_neg]
        intro h; simp at h; exact hl h.1

variable (R : Type) [CommRing R]

theorem cyclicShiftMatrix_zero : CyclicShiftMatrix₅ (p := p) R 0 = 1 := by
  ext a c; simp [CyclicShiftMatrix₅, Matrix.one_apply]

theorem cyclicShiftMatrix_mul (s t : ZMod p) : CyclicShiftMatrix₅ R s * CyclicShiftMatrix₅ R t = CyclicShiftMatrix₅ R (s + t) := by
  ext a c
  simp only [Matrix.mul_apply, CyclicShiftMatrix₅, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  exact propext ⟨fun h => h.trans (by ring), fun h => h.trans (by ring)⟩

theorem cyclicShiftMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (t : ZMod p) : (CyclicShiftMatrix₅ R t).map φ = CyclicShiftMatrix₅ S t := by
  ext a c; simp only [CyclicShiftMatrix₅, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

theorem cyclicShiftMatrix_mulVec (t : ZMod p) (x : ZMod p → R) (a : ZMod p) : (CyclicShiftMatrix₅ R t *ᵥ x) a = x (a - t) := by
  simp only [Matrix.mulVec, dotProduct, CyclicShiftMatrix₅, Matrix.of_apply]
  rw [Finset.sum_eq_single (a - t)]
  · simp
  · intro c _ hc
    rw [if_neg, zero_mul]
    intro h; exact hc (by rw [h]; ring)
  · simp

theorem sum_col_Q (t d : ZMod p) : ∑ c, (CyclicShiftMatrix₅ R t - 1 : Matrix (ZMod p) (ZMod p) R) c d = 0 := by
  simp [CyclicShiftMatrix₅, Matrix.one_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem Q_const (t : ZMod p) (c : R) : (CyclicShiftMatrix₅ R t - 1) *ᵥ (fun _ => c) = 0 := by
  ext a; simp [Matrix.sub_mulVec, cyclicShiftMatrix_mulVec]

end base

section star
variable {k : Type} [Field k] [StarRing k] {p m : ℕ} [Fact p.Prime] (b : k)

abbrev CyclicBlockGramMatrix (l j : Fin m) : Matrix (ZMod p) (ZMod p) k := (CyclicBlockBasisMatrix (p := p) b l).conjTranspose * CyclicBlockBasisMatrix (p := p) b j

theorem Am_ne_row (l j : Fin m) {i' : ZMod p} (h : i' ≠ 0) (i : ZMod p) :
    CyclicBlockGramMatrix b l j i' i = CyclicBlockBasisMatrix (p := p) b j (some (l, ⟨i', h⟩)) i := by
  simp only [CyclicBlockGramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Vm_apply_of_ne_zero b l _ h]
  rw [Finset.sum_eq_single (some (l, ⟨i', h⟩))]
  · simp
  · intro r _ hr; simp [hr]
  · simp

theorem Am_zero_row (l j : Fin m) (i : ZMod p) :
    CyclicBlockGramMatrix b l j 0 i = ∑ r, star (fv b l.val r) * CyclicBlockBasisMatrix (p := p) b j r i := by
  simp [CyclicBlockGramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Vm_apply_zero]

theorem cyclicBlockGramMatrix_conjTranspose (l j : Fin m) : (CyclicBlockGramMatrix (p := p) b l j).conjTranspose = CyclicBlockGramMatrix b j l := by
  simp [CyclicBlockGramMatrix, Matrix.conjTranspose_mul]

theorem sum_star_fv_succ_mul (l : Fin m) (x : CyclicBlockIndex p m → k) :
    ∑ r, star (fv b (l.val + 1) r) * x r = star b * ∑ i, ∑ r, star (CyclicBlockBasisMatrix (p := p) b l r i) * x r := by
  simp only [eq_mul_sum_cyclicBlockBasisMatrix, star_mul', star_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

variable (hb : star b * b * (p : k) = 1)
include hb

theorem sum_star_fv_mul_fv : ∀ j : ℕ, j ≤ m → ∑ r, star (fv (p := p) (m := m) b j r) * fv b j r = 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Fintype.sum_option]
    simp [fv]
  | succ j ih =>
    intro hj
    let l : Fin m := ⟨j, hj⟩
    have hA : ∀ i i', ∑ r, star (CyclicBlockBasisMatrix (p := p) b l r i) * CyclicBlockBasisMatrix (p := p) b l r i' = (1 : Matrix (ZMod p) (ZMod p) k) i i' := by
      intro i i'
      have h0 : ∀ (i : ZMod p) (i' : ZMod p), i ≠ 0 → CyclicBlockGramMatrix b l l i i' = (1 : Matrix (ZMod p) (ZMod p) k) i i' := by
        intro i i' h
        rw [Am_ne_row b l l h]
        by_cases h' : i' = 0
        · subst h'; simp [Vm_apply_zero, fv, h, Matrix.one_apply]
        · rw [Vm_apply_of_ne_zero b l _ h']; simp [Matrix.one_apply]
      have hgoal : CyclicBlockGramMatrix b l l i i' = (1 : Matrix (ZMod p) (ZMod p) k) i i' := by
        by_cases h : i = 0
        · subst h
          by_cases h' : i' = 0
          · subst h'; rw [Am_zero_row]; simp only [Vm_apply_zero, Matrix.one_apply_eq]; exact ih (by omega)
          · have := congrArg star (h0 i' 0 h')
            rw [← Matrix.conjTranspose_apply, cyclicBlockGramMatrix_conjTranspose] at this
            rw [this]; simp [Matrix.one_apply, Ne.symm h', h']
        · exact h0 i i' h
      simpa [CyclicBlockGramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply] using hgoal
    have e1 : ∀ r, fv (p := p) (m := m) b (j + 1) r = b * ∑ i, CyclicBlockBasisMatrix (p := p) b l r i := fun r => eq_mul_sum_cyclicBlockBasisMatrix b l r
    rw [show ∑ r, star (fv (p := p) (m := m) b (j + 1) r) * fv b (j + 1) r
      = star b * ∑ i, ∑ r, star (CyclicBlockBasisMatrix (p := p) b l r i) * fv b (j + 1) r from sum_star_fv_succ_mul b l _]
    have e2 : ∀ i, ∑ r, star (CyclicBlockBasisMatrix (p := p) b l r i) * fv b (j + 1) r = b := by
      intro i
      simp only [e1, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm _ b, ← Finset.mul_sum, hA]
      simp [Matrix.one_apply]
    simp only [e2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    linear_combination hb

theorem Am_self (j : Fin m) : CyclicBlockGramMatrix (p := p) b j j = 1 := by
  have h0 : ∀ (i : ZMod p) (i' : ZMod p), i ≠ 0 → CyclicBlockGramMatrix b j j i i' = (1 : Matrix (ZMod p) (ZMod p) k) i i' := by
    intro i i' h
    rw [Am_ne_row b j j h]
    by_cases h' : i' = 0
    · subst h'; simp [Vm_apply_zero, fv, h, Matrix.one_apply]
    · rw [Vm_apply_of_ne_zero b j _ h']; simp [Matrix.one_apply]
  ext i i'
  by_cases h : i = 0
  · subst h
    by_cases h' : i' = 0
    · subst h'; rw [Am_zero_row]; simp only [Vm_apply_zero, Matrix.one_apply_eq]; exact sum_star_fv_mul_fv b hb _ j.2.le
    · have := congrArg star (h0 i' 0 h')
      rw [← Matrix.conjTranspose_apply, cyclicBlockGramMatrix_conjTranspose] at this
      rw [this]; simp [Matrix.one_apply, Ne.symm h', h']
  · exact h0 i i' h

theorem sum_star_fv_mul_Vm (j : Fin m) : ∀ l : ℕ, j.val < l → l ≤ m → ∀ i : ZMod p,
    ∑ r, star (fv b l r) * CyclicBlockBasisMatrix (p := p) b j r i = star b ^ (l - j.val) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ l ih =>
    intro hjl hl i
    let l' : Fin m := ⟨l, hl⟩
    rw [show ∑ r, star (fv b (l + 1) r) * CyclicBlockBasisMatrix (p := p) b j r i
      = star b * ∑ i', ∑ r, star (CyclicBlockBasisMatrix (p := p) b l' r i') * CyclicBlockBasisMatrix (p := p) b j r i from sum_star_fv_succ_mul b l' _]
    have hA : ∀ i', ∑ r, star (CyclicBlockBasisMatrix (p := p) b l' r i') * CyclicBlockBasisMatrix (p := p) b j r i = CyclicBlockGramMatrix b l' j i' i := by
      intro i'; simp [CyclicBlockGramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [hA]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hjl) with h | h
    · have hl' : l' = j := Fin.ext h.symm
      subst hl'
      simp [Am_self b hb, Matrix.one_apply, l']
    · rw [Finset.sum_eq_single (0 : ZMod p)]
      · rw [Am_zero_row, ih h (by omega), show l + 1 - j.val = (l - j.val) + 1 by omega, pow_succ]; ring
      · intro i' _ h'
        rw [Am_ne_row b l' j h']
        by_cases hi : i = 0
        · subst hi; simp [Vm_apply_zero, fv, l']; omega
        · rw [Vm_apply_of_ne_zero b j _ hi, if_neg]
          intro e; simp at e; exact absurd (congrArg Fin.val e.1) (by simp [l']; omega)
      · simp

theorem Am_const (l j : Fin m) (h : j < l) (i' i : ZMod p) : CyclicBlockGramMatrix b l j i' i = CyclicBlockGramMatrix b l j i' 0 := by
  by_cases h' : i' = 0
  · subst h'; rw [Am_zero_row, Am_zero_row, sum_star_fv_mul_Vm b hb j l h l.2.le, sum_star_fv_mul_Vm b hb j l h l.2.le]
  · have hz : ∀ i, CyclicBlockGramMatrix b l j i' i = 0 := by
      intro i
      rw [Am_ne_row b l j h']
      by_cases hi : i = 0
      · subst hi; simp [Vm_apply_zero, fv]; intro e; exact absurd e (by omega)
      · rw [Vm_apply_of_ne_zero b j _ hi, if_neg]
        intro e; simp at e; exact absurd e.1 (ne_of_gt h)
    rw [hz, hz]

omit hb in
theorem Pm_conjTranspose₂ (t : ZMod p) : (CyclicShiftMatrix₅ k t).conjTranspose = CyclicShiftMatrix₅ k (-t) := by
  ext a c
  simp only [Matrix.conjTranspose_apply, CyclicShiftMatrix₅, Matrix.of_apply]
  by_cases h : c = a + t
  · rw [if_pos h, if_pos (by rw [h]; ring), star_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e]; ring)), star_zero]

theorem Am_Q (l j : Fin m) (h : j < l) (t : ZMod p) : CyclicBlockGramMatrix b l j * (CyclicShiftMatrix₅ k t - 1) = 0 := by
  ext a d
  rw [Matrix.mul_apply]
  simp only [Am_const b hb l j h a, ← Finset.mul_sum, sum_col_Q, mul_zero, Matrix.zero_apply]

theorem Q_Am (l j : Fin m) (h : l < j) (t : ZMod p) : (CyclicShiftMatrix₅ k t - 1) * CyclicBlockGramMatrix b l j = 0 := by
  apply Matrix.conjTranspose_injective
  rw [Matrix.conjTranspose_mul, cyclicBlockGramMatrix_conjTranspose, Matrix.conjTranspose_sub, Pm_conjTranspose₂, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  exact Am_Q b hb j l h (-t)

omit hb in
def CyclicShiftBlockMatrix (b : k) (t : Fin m → ZMod p) : Matrix (CyclicBlockIndex p m) (CyclicBlockIndex p m) k :=
  1 + ∑ j, CyclicBlockBasisMatrix (p := p) b j * (CyclicShiftMatrix₅ k (t j) - 1) * (CyclicBlockBasisMatrix (p := p) b j).conjTranspose

theorem translationMatrix_mul₂ (s t : Fin m → ZMod p) : CyclicShiftBlockMatrix b s * CyclicShiftBlockMatrix b t = CyclicShiftBlockMatrix b (s + t) := by
  have key : ∀ j l, CyclicBlockBasisMatrix (p := p) b j * (CyclicShiftMatrix₅ k (s j) - 1) * (CyclicBlockBasisMatrix (p := p) b j).conjTranspose * (CyclicBlockBasisMatrix (p := p) b l * (CyclicShiftMatrix₅ k (t l) - 1) * (CyclicBlockBasisMatrix (p := p) b l).conjTranspose)
      = if j = l then CyclicBlockBasisMatrix (p := p) b j * ((CyclicShiftMatrix₅ k (s j) - 1) * (CyclicShiftMatrix₅ k (t j) - 1)) * (CyclicBlockBasisMatrix (p := p) b j).conjTranspose else 0 := by
    intro j l
    have e : CyclicBlockBasisMatrix (p := p) b j * (CyclicShiftMatrix₅ k (s j) - 1) * (CyclicBlockBasisMatrix (p := p) b j).conjTranspose * (CyclicBlockBasisMatrix (p := p) b l * (CyclicShiftMatrix₅ k (t l) - 1) * (CyclicBlockBasisMatrix (p := p) b l).conjTranspose)
      = CyclicBlockBasisMatrix (p := p) b j * ((CyclicShiftMatrix₅ k (s j) - 1) * CyclicBlockGramMatrix b j l * (CyclicShiftMatrix₅ k (t l) - 1)) * (CyclicBlockBasisMatrix (p := p) b l).conjTranspose := by
      simp only [CyclicBlockGramMatrix, Matrix.mul_assoc]
    rw [e]
    rcases lt_trichotomy j l with h | h | h
    · rw [if_neg h.ne, Q_Am b hb j l h]; simp
    · subst h; rw [if_pos rfl, Am_self b hb, Matrix.mul_one]
    · rw [if_neg h.ne', Matrix.mul_assoc (CyclicShiftMatrix₅ k (s j) - 1), Am_Q b hb j l h]; simp
  simp only [CyclicShiftBlockMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.sum_mul, Matrix.mul_sum, key]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add]
  congr 2
  rw [Pi.add_apply, ← cyclicShiftMatrix_mul]
  noncomm_ring

omit hb in
theorem translationMatrix_zero : CyclicShiftBlockMatrix (p := p) b (0 : Fin m → ZMod p) = 1 := by simp [CyclicShiftBlockMatrix, cyclicShiftMatrix_zero]

omit hb in
theorem Dm_conjTranspose (t : Fin m → ZMod p) : (CyclicShiftBlockMatrix b t).conjTranspose = CyclicShiftBlockMatrix b (-t) := by
  simp [CyclicShiftBlockMatrix, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Pm_conjTranspose₂, Matrix.mul_assoc]

variable {K : Type} [Field K] (φ : k →+* K) (ψ : AddChar (ZMod p) K) (hψ : Function.Injective ψ)

omit hb in
def chi (ψ : AddChar (ZMod p) K) : CyclicBlockIndex p m → (Fin m → ZMod p) → K
  | none, _ => 1
  | some (j, s), t => ψ (-(s.1 * t j))

omit hb in
def uv (b : k) (φ : k →+* K) (ψ : AddChar (ZMod p) K) : CyclicBlockIndex p m → CyclicBlockIndex p m → K
  | none => fun r => φ (fv b m r)
  | some (j, s) => (CyclicBlockBasisMatrix (p := p) b j).map φ *ᵥ fun c => ψ (s.1 * c)

omit hb in
theorem translation_map_mulVec_eq (t : Fin m → ZMod p) (u : CyclicBlockIndex p m → K) : (CyclicShiftBlockMatrix b t).map φ *ᵥ u
    = u + ∑ l, (CyclicBlockBasisMatrix (p := p) b l).map φ *ᵥ ((CyclicShiftMatrix₅ K (t l) - 1) *ᵥ ((CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ *ᵥ u)) := by
  have : (CyclicShiftBlockMatrix b t).map φ = 1 + ∑ l, (CyclicBlockBasisMatrix (p := p) b l).map φ * (CyclicShiftMatrix₅ K (t l) - 1) * (CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ := by
    rw [CyclicShiftBlockMatrix, ← RingHom.mapMatrix_apply, map_add, map_one, map_sum]
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_sub φ (map_sub φ), cyclicShiftMatrix_map,
      Matrix.map_one φ (map_zero φ) (map_one φ)]
  simp only [this, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

include hψ

omit hb in
theorem sum_psi (s : ZMod p) (hs : s ≠ 0) : ∑ c, ψ (s * c) = 0 := by
  have h : ψ.mulShift s ≠ 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp [AddChar.mulShift_apply] at this
    exact hs (hψ (by rw [this, AddChar.map_zero_eq_one]))
  simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one h

theorem Dm_mulVec_uv_eq_chi_smul (t : Fin m → ZMod p) (x : CyclicBlockIndex p m) :
    (CyclicShiftBlockMatrix b t).map φ *ᵥ uv b φ ψ x = chi ψ x t • uv b φ ψ x := by
  rw [translation_map_mulVec_eq]
  rcases x with _ | ⟨j, s⟩
  · rw [Finset.sum_eq_zero]
    · simp [chi]
    · intro l _
      have : (CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ *ᵥ uv b φ ψ (none : CyclicBlockIndex p m) = fun _ => φ (b ^ (m - l.val)) := by
        funext i
        have h2 := congrArg star (sum_star_fv_mul_Vm b hb l m l.2 le_rfl i)
        simp only [star_sum, star_mul', star_star, star_pow] at h2
        rw [← h2]
        simp [Matrix.mulVec, dotProduct, uv, mul_comm]
      rw [this, Q_const, Matrix.mulVec_zero]
  · rw [Finset.sum_eq_single j]
    · simp only [uv, Matrix.mulVec_mulVec (M := (CyclicBlockBasisMatrix (p := p) b j).conjTranspose.map φ), ← Matrix.map_mul, Am_self b hb,
        Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec]
      have : (CyclicShiftMatrix₅ K (t j) - 1) *ᵥ (fun c => ψ (s.1 * c)) = (chi ψ (some (j, s)) t - 1) • fun c => ψ (s.1 * c) := by
        funext c
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, cyclicShiftMatrix_mulVec, chi, Pi.smul_apply, smul_eq_mul]
        rw [mul_sub, show s.1 * c - s.1 * t j = -(s.1 * t j) + s.1 * c by ring, AddChar.map_add_eq_mul]; ring
      rw [this, Matrix.mulVec_smul, sub_smul, one_smul, add_sub_cancel]
    · intro l _ hl
      simp only [uv, Matrix.mulVec_mulVec (M := (CyclicBlockBasisMatrix (p := p) b l).conjTranspose.map φ), ← Matrix.map_mul]
      rcases lt_or_gt_of_ne hl with h | h
      · have hh : (CyclicShiftMatrix₅ K (t l) - 1) * (CyclicBlockGramMatrix (p := p) b l j).map φ = 0 := by
          rw [show CyclicShiftMatrix₅ K (t l) - 1 = (CyclicShiftMatrix₅ k (t l) - 1).map φ by
            rw [Matrix.map_sub φ (map_sub φ), cyclicShiftMatrix_map, Matrix.map_one φ (map_zero φ) (map_one φ)],
            ← Matrix.map_mul, Q_Am b hb l j h, Matrix.map_zero φ (map_zero φ)]
        rw [Matrix.mulVec_mulVec _ (CyclicShiftMatrix₅ K (t l) - 1), hh]
        simp
      · have : (CyclicBlockGramMatrix b l j).map φ *ᵥ (fun c => ψ (s.1 * c)) = 0 := by
          funext a
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Am_const b hb l j h a, ← Finset.mul_sum,
            sum_psi ψ hψ s.1 s.2, mul_zero, Pi.zero_apply]
        rw [this]; simp
    · simp

omit hb in
theorem chi_inj : Function.Injective (chi (m := m) ψ) := by
  have key : ∀ (j : Fin m) (s : {i : ZMod p // i ≠ 0}), chi ψ (some (j, s)) (Pi.single j 1) ≠ 1 := by
    intro j s h
    simp [chi] at h
    exact s.2 (neg_eq_zero.1 (hψ (h.trans ψ.map_zero_eq_one.symm)))
  rintro (_ | ⟨j, s⟩) (_ | ⟨j', s'⟩) h
  · rfl
  · exact absurd (congrFun h (Pi.single j' 1)).symm (key j' s')
  · exact absurd (congrFun h (Pi.single j 1)) (key j s)
  · have h' := congrFun h (Pi.single j 1)
    by_cases e : j' = j
    · subst e; simp [chi] at h'
      have := hψ h'
      rw [neg_inj] at this
      rw [Subtype.ext this]
    · exfalso; apply key j s; rw [h']; simp [chi, Pi.single_eq_of_ne e]

theorem commonEigenvector_ne_zero (x : CyclicBlockIndex p m) : uv b φ ψ x ≠ 0 := by
  rcases x with _ | ⟨j, s⟩
  · intro h
    have h0 : ∀ r, fv (p := p) (m := m) b m r = 0 := fun r => φ.injective (by simpa [uv] using congrFun h r)
    have := sum_star_fv_mul_fv (p := p) b hb m le_rfl
    simp [h0] at this
  · intro h
    have h2 := congrArg ((CyclicBlockBasisMatrix (p := p) b j).conjTranspose.map φ *ᵥ ·) h
    simp only [uv, Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.map_mul, Am_self b hb,
      Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec] at h2
    simpa using congrFun h2 0

theorem exists_diag : ∃ P : GL (CyclicBlockIndex p m) K,
    (∀ t, (CyclicShiftBlockMatrix b t).map φ * P.val = P.val * Matrix.diagonal fun x => chi ψ x t) := by
  let P : Matrix (CyclicBlockIndex p m) (CyclicBlockIndex p m) K := Matrix.of fun r x => uv b φ ψ x r
  have hP : ∀ t, (CyclicShiftBlockMatrix b t).map φ * P = P * Matrix.diagonal fun x => chi ψ x t := by
    intro t; ext r x
    have := congrFun (Dm_mulVec_uv_eq_chi_smul b hb φ ψ hψ t x) r
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mulVec, dotProduct] at this
    simpa [P, Matrix.mul_apply, mul_comm] using this
  have hinj : Function.Injective P.mulVec := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
    intro c hc
    rw [Matrix.mulVecLin_apply] at hc
    let χ : CyclicBlockIndex p m → (Multiplicative (Fin m → ZMod p) →* K) := fun x =>
      { toFun := fun t => chi ψ x t.toAdd
        map_one' := by rcases x with _ | ⟨j, s⟩ <;> simp [chi]
        map_mul' := by
          intro u v; rcases x with _ | ⟨j, s⟩
          · simp [chi]
          · simp [chi, mul_add, AddChar.map_add_eq_mul, mul_comm] }
    have hχ : Function.Injective χ := fun x y h => chi_inj ψ hψ (funext fun t => DFunLike.congr_fun h (Multiplicative.ofAdd t))
    have li := (linearIndependent_monoidHom (Multiplicative (Fin m → ZMod p)) K).comp χ hχ
    funext x
    by_contra hx
    apply commonEigenvector_ne_zero b hb φ ψ hψ x
    funext r
    have := Fintype.linearIndependent_iff.1 li (fun y => c y * uv b φ ψ y r) ?_ x
    · exact (mul_eq_zero.1 this).resolve_left hx
    · funext t
      have h2 := congrFun (congrArg ((CyclicShiftBlockMatrix b t.toAdd).map φ *ᵥ ·) hc) r
      simp only [Matrix.mulVec_mulVec, hP, Matrix.mulVec_zero] at h2
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, P, Matrix.of_apply, Pi.zero_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h2]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [χ]; ring
  exact ⟨(Matrix.mulVec_injective_iff_isUnit.1 hinj).unit, fun t => by simpa using hP t⟩

end star
end ArtinAllFieldsProofs.CyclicPermutationEigenvector
