import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.GlobalIntegrals
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerNonvanishing
open ArtinGalois.GlobalWhittakerIntegral

section alg
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

def cv (j : Fin n) (x : {i : Fin n // i < j} → A) : Fin n → A := fun a => if h : a < j then x ⟨a, h⟩ else 0

theorem columnMatrix_apply (j : Fin n) (x : {i : Fin n // i < j} → A) (a b : Fin n) :
    strictUpperColumn j x a b = if b = j then cv j x a else 0 := by
  unfold strictUpperColumn cv
  by_cases hb : b = j
  · subst hb; by_cases ha : a < b <;> simp [ha]
  · simp [hb]

theorem columnUnipotent_val₂ (j : Fin n) (x : {i : Fin n // i < j} → A) : (columnUnipotent j x).val = 1 + strictUpperColumn j x := rfl

theorem columnMatrix_add₂ (j : Fin n) (x y : {i : Fin n // i < j} → A) : strictUpperColumn j (x + y) = strictUpperColumn j x + strictUpperColumn j y := by
  ext a b; simp only [columnMatrix_apply, Matrix.add_apply, cv, Pi.add_apply]; split_ifs <;> simp

theorem columnUnipotent_add₂ (j : Fin n) (x y : {i : Fin n // i < j} → A) : columnUnipotent j (x + y) = columnUnipotent j x * columnUnipotent j y := by
  apply Units.ext
  show 1 + strictUpperColumn j (x + y) = (1 + strictUpperColumn j x) * (1 + strictUpperColumn j y)
  rw [columnMatrix_add₂, add_mul, mul_add, mul_add, strictUpperColumn_mul, one_mul, mul_one, one_mul, add_zero]; abel

theorem columnUnipotent_zero₄ (j : Fin n) : columnUnipotent j (0 : {i : Fin n // i < j} → A) = 1 := by
  apply Units.ext
  show 1 + strictUpperColumn j 0 = 1
  have : strictUpperColumn j (0 : {i : Fin n // i < j} → A) = 0 := by ext a b; simp [columnMatrix_apply, cv]
  rw [this, add_zero]

theorem generalLinearGroup_map_val_apply₂ (f : A →+* B) (g : GL (Fin n) A) (a b : Fin n) :
    (Matrix.GeneralLinearGroup.map f g).val a b = f (g.val a b) := rfl

theorem map_columnUnipotent (f : A →+* B) (j : Fin n) (q : {i : Fin n // i < j} → A) :
    Matrix.GeneralLinearGroup.map f (columnUnipotent j q) = columnUnipotent j (fun i => f (q i)) := by
  apply Units.ext; ext a b
  rw [generalLinearGroup_map_val_apply₂, columnUnipotent_val₂, columnUnipotent_val₂, Matrix.add_apply, Matrix.add_apply, columnMatrix_apply, columnMatrix_apply]
  simp only [cv, Matrix.one_apply]
  split_ifs <;> simp

def R (k : ℕ) (γ : GL (Fin n) A) : Prop := ∀ a b : Fin n, k ≤ a.val → γ.val a b = (1 : Matrix (Fin n) (Fin n) A) a b

theorem R_mono {k k' : ℕ} (h : k ≤ k') {γ : GL (Fin n) A} (hγ : R k γ) : R k' γ :=
  fun a b ha => hγ a b (le_trans h ha)

theorem colM_R (j : Fin n) (q : {i : Fin n // i < j} → A) : R j.val (columnUnipotent j q) := by
  intro a b ha
  rw [columnUnipotent_val₂, Matrix.add_apply, columnMatrix_apply]
  have : ¬ a < j := by rw [Fin.lt_def]; omega
  simp [cv, this]

theorem sum_mul_columnVector (j : Fin n) (F : Fin n → A) (x : {i : Fin n // i < j} → A) :
    ∑ c, F c * cv j x c = ∑ c : {i : Fin n // i < j}, F c * x c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => c < j)]
  have h2 : ∑ c : {c : Fin n // ¬ c < j}, F c * cv j x c = 0 :=
    Finset.sum_eq_zero fun c _ => by simp [cv, c.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [cv, c.2]

theorem key_comm (f : A →+* B) (j : Fin n) (γ : GL (Fin n) A) (hγ : R j.val γ) (x : {i : Fin n // i < j} → B) :
    columnUnipotent j (fun a => ∑ b : {i : Fin n // i < j}, f (γ.val a b) * x b) * Matrix.GeneralLinearGroup.map f γ =
      Matrix.GeneralLinearGroup.map f γ * columnUnipotent j x := by
  apply Units.ext; ext a b
  simp only [Units.val_mul, columnUnipotent_val₂, add_mul, mul_add, one_mul, mul_one, Matrix.add_apply]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [columnMatrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [generalLinearGroup_map_val_apply₂, hγ j b le_rfl]
  by_cases hb : b = j
  · subst hb
    simp only [Matrix.one_apply_eq, map_one, mul_one, if_true]
    simp only [generalLinearGroup_map_val_apply₂]
    rw [sum_mul_columnVector]
    by_cases ha : a < b
    · simp [cv, ha]
    · simp only [cv, ha, dif_neg, not_false_eq_true]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      have hac : a ≠ c.val := by
        intro h; apply ha; rw [h]; exact c.2
      rw [hγ a c (by have := c.2; rw [Fin.lt_def] at this; rw [Fin.lt_def] at ha; omega)]
      simp [hac]
  · have : (1 : Matrix (Fin n) (Fin n) A) j b = 0 := by
      rw [Matrix.one_apply_ne]; exact fun h => hb h.symm
    simp [this, hb]

end alg

section blk
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

abbrev E (n i k : ℕ) : Type := {p : Fin n × Fin n // p.1.val < i ∧ i ≤ p.2.val ∧ p.2.val ≤ k}

def bE {i k : ℕ} (x : E n i k → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b => if h : a.val < i ∧ i ≤ b.val ∧ b.val ≤ k then x ⟨(a, b), h⟩ else 0

theorem bE_mul_bE_eq_zero {i k : ℕ} (x y : E n i k → A) : bE x * bE y = 0 := by
  ext a b; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : c.val < i
  · simp [bE, h, not_le.2 h]
  · simp [bE, h]

def uE {i k : ℕ} (x : E n i k → A) : GL (Fin n) A :=
  ⟨1 + bE x, 1 - bE x, by simp [add_mul, mul_sub, bE_mul_bE_eq_zero], by simp [sub_mul, mul_add, bE_mul_bE_eq_zero]⟩

theorem val_uE_eq_one_add_bE {i k : ℕ} (x : E n i k → A) : (uE x).val = 1 + bE x := rfl

theorem blockMatrix_add₃ {i k : ℕ} (x y : E n i k → A) : bE (x + y) = bE x + bE y := by
  ext a b; simp only [bE, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem uE_add_eq_mul {i k : ℕ} (x y : E n i k → A) : uE (x + y) = uE x * uE y := by
  apply Units.ext
  show 1 + bE (x + y) = (1 + bE x) * (1 + bE y)
  rw [blockMatrix_add₃, add_mul, mul_add, mul_add, bE_mul_bE_eq_zero, one_mul, mul_one, one_mul, add_zero]; abel

theorem map_blockUnipotent₂ (f : A →+* B) {i k : ℕ} (q : E n i k → A) :
    Matrix.GeneralLinearGroup.map f (uE q) = uE (fun p => f (q p)) := by
  apply Units.ext; ext a b
  rw [generalLinearGroup_map_val_apply₂, val_uE_eq_one_add_bE, val_uE_eq_one_add_bE, Matrix.add_apply, Matrix.add_apply]
  simp only [bE, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem R_uE_of_le {i k k' : ℕ} (h : i ≤ k') (x : E n i k → A) : R k' (uE x) := by
  intro a b ha
  rw [val_uE_eq_one_add_bE, Matrix.add_apply]
  have : ¬ a.val < i := by omega
  simp [bE, this]

section step
variable {i : ℕ} (j : Fin n) (hij : i < j.val)

def xw (w : E n i j.val → B) : E n i (j.val - 1) → B :=
  fun p => w ⟨p.1, p.2.1, p.2.2.1, le_trans p.2.2.2 (Nat.sub_le _ _)⟩

def yw (w : E n i j.val → B) (y : {a : Fin n // i ≤ a.val ∧ a < j} → B) : {a : Fin n // a < j} → B :=
  fun a => if h : a.val.val < i then w ⟨(a.1, j), h, hij.le, le_rfl⟩ else y ⟨a.1, not_lt.1 h, a.2⟩

def ye (y : {a : Fin n // i ≤ a.val ∧ a < j} → B) : {a : Fin n // a < j} → B :=
  fun a => if h : a.val.val < i then 0 else y ⟨a.1, not_lt.1 h, a.2⟩

def sh (w : E n i j.val → B) (y : {a : Fin n // i ≤ a.val ∧ a < j} → B) : E n i j.val → B :=
  fun p => -(bE (xw j w) * strictUpperColumn j (ye j y)) p.1.1 p.1.2

variable (w : E n i j.val → B) (y : {a : Fin n // i ≤ a.val ∧ a < j} → B)

theorem e1 : strictUpperColumn j (yw j hij w y) * bE (xw j w) = 0 := by
  ext a b; rw [Matrix.mul_apply]
  simp only [columnMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have : ¬ j.val < i := by omega
  simp [bE, this]

theorem e2 : bE w * strictUpperColumn j (ye j y) = bE (xw j w) * strictUpperColumn j (ye j y) := by
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [columnMatrix_apply]
  split_ifs with hb
  · by_cases hc : c < j
    · congr 1
      have hc' : c.val < j.val := hc
      simp only [bE, Matrix.of_apply]
      by_cases h1 : a.val < i ∧ i ≤ c.val ∧ c.val ≤ j.val
      · rw [dif_pos h1, dif_pos ⟨h1.1, h1.2.1, by omega⟩]; rfl
      · rw [dif_neg h1, dif_neg (fun h => h1 ⟨h.1, h.2.1, by omega⟩)]
    · simp [cv, hc]
  · simp

theorem e3 : bE (xw j w) + strictUpperColumn j (yw j hij w y) = bE w + strictUpperColumn j (ye j y) := by
  ext a b
  simp only [Matrix.add_apply, columnMatrix_apply]
  by_cases hb : b = j
  · subst hb
    have h0 : bE (xw b w) a b = 0 := by
      simp only [bE, Matrix.of_apply]; rw [dif_neg (by omega)]
    rw [h0, if_pos rfl, if_pos rfl, zero_add]
    by_cases ha : a.val < i
    · have hab : a < b := by rw [Fin.lt_def]; omega
      simp only [cv, dif_pos hab, yw, ye, dif_pos ha, bE, Matrix.of_apply, add_zero]
      rw [dif_pos ⟨ha, hij.le, le_rfl⟩]
    · have hB : bE w a b = 0 := by
        simp only [bE, Matrix.of_apply]; rw [dif_neg (fun h => ha h.1)]
      rw [hB, zero_add]
      unfold cv
      split_ifs <;> simp [yw, ye, ha]
  · rw [if_neg hb, if_neg hb, add_zero, add_zero]
    have hb' : b.val ≠ j.val := fun h => hb (Fin.ext h)
    simp only [bE, Matrix.of_apply]
    by_cases h1 : a.val < i ∧ i ≤ b.val ∧ b.val ≤ j.val
    · rw [dif_pos h1, dif_pos ⟨h1.1, h1.2.1, by omega⟩]; rfl
    · rw [dif_neg h1, dif_neg (fun h => h1 ⟨h.1, h.2.1, by omega⟩)]

include hij in
theorem e4 : bE (sh j w y) = -(bE (xw j w) * strictUpperColumn j (ye j y)) := by
  ext a b
  rw [Matrix.neg_apply]
  simp only [bE, Matrix.of_apply]
  split_ifs with h
  · rfl
  · rw [Matrix.mul_apply, Finset.sum_eq_zero, neg_zero]
    intro c _
    rw [columnMatrix_apply]
    split_ifs with hb
    · subst hb
      have : ¬ a.val < i := fun ha => h ⟨ha, hij.le, le_rfl⟩
      simp [this]
    · simp

theorem step_id : columnUnipotent j (yw j hij w y) * uE (xw j w) = uE (w + sh j w y) * columnUnipotent j (ye j y) := by
  apply Units.ext
  show (1 + strictUpperColumn j (yw j hij w y)) * (1 + bE (xw j w)) = (1 + bE (w + sh j w y)) * (1 + strictUpperColumn j (ye j y))
  rw [blockMatrix_add₃, e4 j hij]
  have l1 : (1 + strictUpperColumn j (yw j hij w y)) * (1 + bE (xw j w)) =
      1 + (bE (xw j w) + strictUpperColumn j (yw j hij w y)) + strictUpperColumn j (yw j hij w y) * bE (xw j w) := by noncomm_ring
  have l2 : (1 + (bE w + -(bE (xw j w) * strictUpperColumn j (ye j y)))) * (1 + strictUpperColumn j (ye j y)) =
      1 + (bE w + strictUpperColumn j (ye j y)) + (bE w * strictUpperColumn j (ye j y) - bE (xw j w) * strictUpperColumn j (ye j y))
        - bE (xw j w) * (strictUpperColumn j (ye j y) * strictUpperColumn j (ye j y)) := by noncomm_ring
  rw [l1, l2, e1 j hij, e3 j hij, e2 j, strictUpperColumn_mul]
  simp

theorem columnCharacter_modified_eq {K : Type} [Field K] [NumberField K] (Ψ : AddChar (RamanujanSelberg.Ad K) Circle)
    (w : E n i j.val → RamanujanSelberg.Ad K) (y : {a : Fin n // i ≤ a.val ∧ a < j} → RamanujanSelberg.Ad K) :
    chC Ψ j (yw j hij w y) = chC Ψ j (ye j y) := by
  have h0 : 0 < j.val := by omega
  have : ¬ j.val - 1 < i := by omega
  simp only [chC, dif_pos h0, yw, ye]
  simp [this]

end step
end blk
end ArtinGaloisProofs.WhittakerNonvanishing
