import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalDatumLift
open PadicHodge
open scoped Matrix Classical
variable {T : Type} [CommRing T] {n : ℕ}

theorem tupleProd_succ {N : ℕ} (h : Fin (N + 2) → Matrix (Fin n) (Fin n) T) (D : Fin (N + 1) → Matrix (Fin n) (Fin n) T) :
    tup h D = h 0 * (D 0 * tup (fun i => h i.succ) fun i => D i.succ) := by
  simp [tup, List.ofFn_succ, mul_assoc]

theorem tuple_telescope : ∀ {N : ℕ} (A : Matrix (Fin n) (Fin n) T) (h : Fin (N + 1) → Matrix (Fin n) (Fin n) T)
    (Q L D D' : Fin N → Matrix (Fin n) (Fin n) T), (∀ j, Q j * D j * L j = D' j) →
    tup (fun i => (Fin.cons A L : Fin (N + 1) → _) i * h i * (Fin.snoc Q 1 : Fin (N + 1) → _) i) D = A * tup h D' := by
  intro N
  induction N with
  | zero => intro A h Q L D D' _; simp [tup, Fin.snoc]
  | succ N ih =>
    intro A h Q L D D' e
    rw [tupleProd_succ, tupleProd_succ]
    have := ih (L 0) (fun i => h i.succ) (fun i => Q i.succ) (fun i => L i.succ) (fun i => D i.succ)
      (fun i => D' i.succ) fun j => e j.succ
    have e1 : (fun i : Fin (N + 1) => (Fin.cons A L : Fin (N + 2) → _) i.succ * h i.succ *
        (Fin.snoc Q 1 : Fin (N + 2) → _) i.succ) = fun i =>
        (Fin.cons (L 0) (fun i => L i.succ) : Fin (N + 1) → _) i * h i.succ *
        (Fin.snoc (fun i => Q i.succ) 1 : Fin (N + 1) → _) i := by
      funext i
      rw [Fin.cons_succ]
      congr 1
      · congr 1; exact (congrFun (Fin.cons_self_tail L) i).symm
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.succ_last]
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have e0 : (Fin.snoc Q 1 : Fin (N + 2) → _) 0 = Q 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    rw [e1, this, Fin.cons_zero, e0, ← e 0]
    simp only [mul_assoc]

theorem diagonal_mul_pm_eq_pm_mul_diagonal (F : Fin n → T) (s : Equiv.Perm (Fin n)) :
    Matrix.diagonal F * pm T s = pm T s * Matrix.diagonal fun l => F (s l) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, pm]
  by_cases h : i = s j
  · subst h; simp [mul_comm]
  · simp [h, mul_comm]

theorem diagonalTuple_conj {N : ℕ} (w : Fin N → Equiv.Perm (Fin n)) (v : Fin n → T) (F : Fin (N + 1) → Fin n → Tˣ)
    (i : Fin (N + 1)) :
    Matrix.diagonal (fun l => (F i ((Fin.cons 1 w : Fin (N + 1) → _) i l) : T)) * dgT w v i *
      (if i = Fin.last N then 1 else
        Matrix.diagonal fun l => (((F i ((Fin.snoc w 1 : Fin (N + 1) → _) i l))⁻¹ : Tˣ) : T)) =
      dgT w (fun l => (F (Fin.last N) l : T) * v l) i := by
  simp only [dgT, ← mul_assoc]
  rw [diagonal_mul_pm_eq_pm_mul_diagonal, mul_assoc (pm T _) (Matrix.diagonal _) (pm T _), diagonal_mul_pm_eq_pm_mul_diagonal]
  simp only [mul_assoc]
  congr 2
  simp only [← mul_assoc, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  by_cases h : i = Fin.last N
  · subst h; simp [Fin.snoc_last, Matrix.diagonal_mul_diagonal]
  · simp [h, Matrix.diagonal_mul_diagonal]

theorem diagonalTuple_subdivide {N : ℕ} (m : ℕ) (w : Fin N → Equiv.Perm (Fin n)) (v : Fin n → T)
    (g : Fin (N + 1) → Matrix (Fin n) (Fin n) T) (hg : ∀ i, g i = dgT w v i) (K : Fin (N * (m + 1) + 1)) :
    (Fin.cons (g 0) (fun k : Fin (N * (m + 1)) => if k.modNat = Fin.last m then g k.divNat.succ else 1) :
      Fin (N * (m + 1) + 1) → _) K = dgT (fun k => w k.divNat) v K := by
  refine Fin.cases ?_ (fun k => ?_) K
  · rw [Fin.cons_zero, hg]
    simp only [dgT, Fin.cons_zero]
    rw [snoc_div m w 1 0 0 (by simp)]
    have : ((0 : Fin (N * (m + 1) + 1)) = Fin.last _) ↔ ((0 : Fin (N + 1)) = Fin.last N) := by
      simp [Fin.ext_iff, eq_comm]
    simp only [this]
  · rw [Fin.cons_succ]
    have hk := k.isLt
    have hd : ((k : ℕ) + 1) / (m + 1) = k / (m + 1) + if (k : ℕ) % (m + 1) = m then 1 else 0 := succ_div' _ _
    have hm := Nat.mod_add_div (k : ℕ) (m + 1)
    simp only [dgT, Fin.cons_succ]
    by_cases e : k.modNat = Fin.last m
    · have e' : (k : ℕ) % (m + 1) = m := by simpa [Fin.ext_iff, Fin.coe_modNat] using e
      rw [if_pos e, hg, snoc_div m w 1 k.succ k.divNat.succ (by simp [Fin.coe_divNat, hd, e'])]
      simp only [dgT, Fin.cons_succ]
      have : (k.succ = Fin.last _) ↔ (k.divNat.succ = Fin.last N) := by
        simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last, Fin.coe_divNat]
        rw [e'] at hm
        constructor <;> intro h
        · have : (m + 1) * ((k : ℕ) / (m + 1) + 1) = (m + 1) * N := by nlinarith
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        · have := congrArg (fun a => a * (m + 1)) h
          nlinarith
      simp only [this]
    · have e' : ¬ (k : ℕ) % (m + 1) = m := by simpa [Fin.ext_iff, Fin.coe_modNat] using e
      rw [if_neg e, snoc_div m w 1 k.succ k.divNat.castSucc (by simp [Fin.coe_divNat, hd, e']), Fin.snoc_castSucc,
        ← permMatrix_map_mul₂, inv_mul_cancel, pm_one, one_mul, if_neg]
      intro h
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last] at h
      have h0 : ((k : ℕ) + 1) % (m + 1) = 0 := by rw [h]; simp
      have := Nat.mod_lt (k : ℕ) (by omega : 0 < m + 1)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (a := (k : ℕ) % (m + 1) + 1 % (m + 1))] at h0
      · rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0; omega
        · rw [Nat.mod_eq_of_lt (a := 1) (by omega)] at h0; omega
      · rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0; omega
        · rw [Nat.mod_eq_of_lt (a := 1) (by omega)]; omega

section Cyc
variable {α β : Type} {ι : Type} [Fintype ι] [DecidableEq ι] (φ : T →+* T) (s : α → α)

def cyc (B : α → Matrix ι ι T) (a : α) (k : ℕ) : Matrix ι ι T :=
  ((List.range k).map fun j => (B (s^[j] a)).map (φ ^ j : T →+* T)).prod

theorem cyc_add (B : α → Matrix ι ι T) (a : α) (i j : ℕ) :
    cyc φ s B a (i + j) = cyc φ s B a i * (cyc φ s B (s^[i] a) j).map (φ ^ i : T →+* T) := by
  induction j with
  | zero => simp [cyc, Matrix.map_one]
  | succ j ih =>
    have h : ∀ a k, cyc φ s B a (k + 1) = cyc φ s B a k * (B (s^[k] a)).map (φ ^ k : T →+* T) := fun a k => by
      simp [cyc, List.range_succ]
    rw [← add_assoc, h, ih, h, Matrix.map_mul, ← mul_assoc, ← Function.iterate_add_apply, add_comm i j]
    congr 1
    ext x y
    simp [pow_add, add_comm]

theorem cyc_mul (B : α → Matrix ι ι T) (a : α) (f : ℕ) (hf : s^[f] a = a) {U : Type} [CommRing U]
    (q : T →+* U) (hq : (((cyc φ s B a f).map (φ ^ f : T →+* T))).map q = (cyc φ s B a f).map q)
    (hc : ∀ x y, q x = q y → q (φ x) = q (φ y)) (r : ℕ) :
    (cyc φ s B a (f * r)).map q = (cyc φ s B a f).map q ^ r := by
  induction r with
  | zero => simp [cyc, Matrix.map_one]
  | succ r ih =>
    have hcf : ∀ k x y, q x = q y → q ((φ ^ k : T →+* T) x) = q ((φ ^ k : T →+* T) y) := by
      intro k
      induction k with
      | zero => intro x y h; simpa using h
      | succ k ihk => intro x y h; simp only [pow_succ']; exact hc _ _ (ihk x y h)
    rw [mul_add, mul_one, add_comm, cyc_add, hf, Matrix.map_mul, pow_succ']
    congr 1
    have step : ∀ r : ℕ, ((cyc φ s B a f).map q ^ r) = ((cyc φ s B a f) ^ r).map q := fun r => by
      simpa using ((q.mapMatrix).map_pow (cyc φ s B a f) r).symm
    rw [step] at ih ⊢
    have k1 : ((cyc φ s B a (f * r)).map (φ ^ f : T →+* T)).map q = (((cyc φ s B a f) ^ r).map (φ ^ f : T →+* T)).map q := by
      ext x y; exact hcf f _ _ (congrFun (congrFun ih x) y)
    rw [k1, show ((cyc φ s B a f) ^ r).map (φ ^ f : T →+* T) = ((cyc φ s B a f).map (φ ^ f : T →+* T)) ^ r by
      simpa using map_pow (φ ^ f : T →+* T).mapMatrix (cyc φ s B a f) r, ← step r, ← hq]
    simpa using (map_pow q.mapMatrix ((cyc φ s B a f).map (φ ^ f : T →+* T)) r)

theorem cyc_smul (c : β → T) (g : β → α) (s' : β → β) (hg : ∀ b, g (s' b) = s (g b))
    (B : α → Matrix ι ι T) (b : β) (k : ℕ) :
    cyc φ s' (fun b => c b • B (g b)) b k =
      (∏ j ∈ Finset.range k, (φ ^ j : T →+* T) (c (s'^[j] b))) • cyc φ s B (g b) k := by
  induction k with
  | zero => simp [cyc]
  | succ k ih =>
    simp only [cyc] at ih ⊢
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_append, List.prod_append,
      Finset.prod_range_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show g (s'^[k] b) = s^[k] (g b) from Function.Semiconj.iterate_right hg k b]
    have hm : ∀ (a : T) (M : Matrix ι ι T), (a • M).map (φ ^ k : T →+* T) =
        (φ ^ k : T →+* T) a • M.map (φ ^ k : T →+* T) := fun a M => by
      ext x y; simp
    simp only [hm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

end Cyc
end ArtinAllFieldsProofs.DiagonalDatumLift
