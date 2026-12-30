import Mathlib
import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Finset
noncomputable section
namespace SchurFunctorLifts.AlternantBranchingRule
variable {K : Type*} [CommRing K]

def P (x : Kˣ) (k : ℤ) : K := ((x ^ k : Kˣ) : K)

theorem P_add (x : Kˣ) (a b : ℤ) : P x (a + b) = P x a * P x b := by
  simp [P, zpow_add]

theorem P_zero (x : Kˣ) : P x 0 = 1 := by simp [P]

theorem P_one (x : Kˣ) : P x 1 = x := by simp [P]

theorem prod_P {ι : Type*} (s : Finset ι) (x : Kˣ) (f : ι → ℤ) :
    ∏ j ∈ s, P x (f j) = P x (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, P_add, ih]

def AlternantMatrix {n : ℕ} (u : Fin n → Kˣ) (μ : Fin n → ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j i => P (u i) (μ j)

def A {n : ℕ} (u : Fin n → Kˣ) (μ : Fin n → ℤ) : K := (AlternantMatrix u μ).det

theorem det_rows {n : ℕ} (M B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : Fin n → K)
    (hl : ∀ i, M (Fin.last n) i = B (Fin.last n) i)
    (hs : ∀ (j : Fin n) i, M j.castSucc i = B j.castSucc i + c j * M j.succ i) : M.det = B.det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm M, ← Matrix.det_submatrix_equiv_self Fin.revPerm B]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun j => c (Fin.rev j))
  · intro i
    simp [Matrix.submatrix_apply, hl]
  · intro j i
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Fin.rev_succ, Fin.rev_castSucc]
    exact hs _ _

theorem A_last {n : ℕ} (u : Fin (n + 1) → Kˣ) (μ : Fin (n + 1) → ℤ) :
    A u μ = P (u (Fin.last n)) (μ (Fin.last n)) * (Matrix.of fun (j i : Fin n) =>
      P (u i.castSucc) (μ j.castSucc) -
        P (u (Fin.last n)) (μ j.castSucc - μ j.succ) * P (u i.castSucc) (μ j.succ)).det := by
  set y := u (Fin.last n) with hy
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun j i =>
    Fin.lastCases (motive := fun _ => K) (P (u i) (μ (Fin.last n)))
      (fun j : Fin n => P (u i) (μ j.castSucc) - P y (μ j.castSucc - μ j.succ) * P (u i) (μ j.succ)) j
  have hB : (AlternantMatrix u μ).det = B.det := by
    apply det_rows _ _ (fun j => P y (μ j.castSucc - μ j.succ))
    · intro i
      simp [AlternantMatrix, B]
    · intro j i
      simp [AlternantMatrix, B]
  rw [A, hB, Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
  have h0 : ∀ j : Fin n, B j.castSucc (Fin.last n) = 0 := by
    intro j
    simp only [B, Matrix.of_apply, Fin.lastCases_castSucc]
    rw [← hy, ← P_add]
    simp
  simp only [h0, mul_zero, zero_mul, sum_const_zero, zero_add]
  have hs : (-1 : K) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; simp
  rw [hs, one_mul]
  congr 1
  · simp [B, hy]
  · congr 1
    ext j i
    simp [B, Matrix.submatrix_apply, hy]

theorem geom (x y : Kˣ) (b d : ℤ) (a : ℤ) (h : b ≤ a) :
    P x (a + d + 1) - P y (a - b + 1) * P x (b + d) =
      ((x : K) - y) * ∑ m ∈ Icc b a, P x (m + d) * P y (a - m) := by
  induction a, h using Int.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, sub_self, P_zero, zero_add, mul_one, P_add, P_one]
    ring
  | succ a h ih =>
    have hI : Icc b (a + 1) = insert (a + 1) (Icc b a) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    have hn : a + 1 ∉ Icc b a := by simp
    rw [hI, sum_insert hn]
    have hr : ∑ m ∈ Icc b a, P x (m + d) * P y (a + 1 - m) =
        (y : K) * ∑ m ∈ Icc b a, P x (m + d) * P y (a - m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      have : a + 1 - m = (a - m) + 1 := by ring
      rw [this, P_add y, P_one]; ring
    rw [hr]
    have e1 : a + 1 + d + 1 = (a + d + 1) + 1 := by ring
    have e2 : a + 1 - b + 1 = (a - b + 1) + 1 := by ring
    have e3 : a + 1 + d = a + d + 1 := by ring
    rw [e1, e2, e3, P_add x (a + d + 1) 1, P_add y (a - b + 1) 1, P_one, P_one]
    simp only [sub_self, P_zero]
    linear_combination (y : K) * ih

theorem det_sum_rows {n : ℕ} {α : Type*} [DecidableEq α] (S : Fin n → Finset α) (g : Fin n → α → Fin n → K) :
    (Matrix.of fun j i => ∑ m ∈ S j, g j m i).det =
      ∑ r ∈ Fintype.piFinset S, (Matrix.of fun j i => g j (r j) i).det := by
  have := (Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum_finset g S
  have e : (Matrix.of fun j i => ∑ m ∈ S j, g j m i) = fun j => ∑ m ∈ S j, g j m := by
    ext j i; simp [Finset.sum_apply]
  rw [e]
  exact this

theorem branch {n : ℕ} (u : Fin (n + 1) → Kˣ) (l : Fin (n + 1) → ℤ) (hl : Antitone l) :
    A u (fun j => l j + ((n : ℤ) - (j : ℕ))) = (∏ i : Fin n, ((u i.castSucc : K) - u (Fin.last n))) *
      ∑ m ∈ Fintype.piFinset (fun i : Fin n => Icc (l i.succ) (l i.castSucc)),
        P (u (Fin.last n)) (∑ i, l i - ∑ i, m i) *
          A (fun i : Fin n => u i.castSucc) (fun j => m j + ((n : ℤ) - 1 - (j : ℕ))) := by
  rw [A_last]
  have hle : ∀ j : Fin n, l j.succ ≤ l j.castSucc := fun j => hl (Fin.castSucc_lt_succ).le
  have hM : (Matrix.of fun (j i : Fin n) =>
      P (u i.castSucc) (l j.castSucc + ((n : ℤ) - (j.castSucc : ℕ))) -
        P (u (Fin.last n)) (l j.castSucc + ((n : ℤ) - (j.castSucc : ℕ)) - (l j.succ + ((n : ℤ) - (j.succ : ℕ)))) *
          P (u i.castSucc) (l j.succ + ((n : ℤ) - (j.succ : ℕ)))) =
      Matrix.of fun (j i : Fin n) => ((u i.castSucc : K) - u (Fin.last n)) *
        ∑ m ∈ Icc (l j.succ) (l j.castSucc),
          P (u i.castSucc) (m + ((n : ℤ) - 1 - (j : ℕ))) * P (u (Fin.last n)) (l j.castSucc - m) := by
    ext j i
    simp only [Matrix.of_apply]
    rw [← geom _ _ _ _ _ (hle j)]
    have e1 : l j.castSucc + ((n : ℤ) - ((j.castSucc : Fin (n + 1)) : ℕ)) =
        l j.castSucc + ((n : ℤ) - 1 - (j : ℕ)) + 1 := by simp only [Fin.val_castSucc]; ring
    have e2 : l j.castSucc + ((n : ℤ) - ((j.castSucc : Fin (n + 1)) : ℕ)) -
        (l j.succ + ((n : ℤ) - ((j.succ : Fin (n + 1)) : ℕ))) = l j.castSucc - l j.succ + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring
    have e3 : l j.succ + ((n : ℤ) - ((j.succ : Fin (n + 1)) : ℕ)) = l j.succ + ((n : ℤ) - 1 - (j : ℕ)) := by
      simp only [Fin.val_succ]; push_cast; ring
    rw [e2, e1, e3]
  have hdet := Matrix.det_mul_row (fun i : Fin n => ((u i.castSucc : K) - u (Fin.last n)))
    (Matrix.of fun (j i : Fin n) => ∑ m ∈ Icc (l j.succ) (l j.castSucc),
          P (u i.castSucc) (m + ((n : ℤ) - 1 - (j : ℕ))) * P (u (Fin.last n)) (l j.castSucc - m))
  simp only [Matrix.of_apply] at hdet
  rw [hM, hdet, det_sum_rows, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have h1 : (Matrix.of fun (j i : Fin n) => P (u i.castSucc) (r j + ((n : ℤ) - 1 - (j : ℕ))) *
      P (u (Fin.last n)) (l j.castSucc - r j)).det =
      (∏ j, P (u (Fin.last n)) (l j.castSucc - r j)) *
        A (fun i : Fin n => u i.castSucc) (fun j => r j + ((n : ℤ) - 1 - (j : ℕ))) := by
    rw [A, ← Matrix.det_mul_column]
    congr 1
    ext j i
    simp [AlternantMatrix, mul_comm]
  rw [h1, prod_P, ← mul_assoc, ← P_add]
  congr 2
  rw [Fin.sum_univ_castSucc l, sum_sub_distrib]
  simp only [Fin.val_last]
  ring

end SchurFunctorLifts.AlternantBranchingRule
end
end
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.AlternantBranchingRule
open SchurFunctorLifts

def U {n : ℕ} (w : W n) : (IntLaurentPolynomialRing n)ˣ := ⟨laurentMonomial₃ w, laurentMonomial₃ (-w), laurentMonomial_mul_neg w, laurentMonomial_neg_mul w⟩

theorem U_add {n : ℕ} (a b : W n) : U (a + b) = U a * U b := by
  ext; simp [U, laurentMonomial_add]

theorem U_zero {n : ℕ} : U (0 : W n) = 1 := by
  ext; simp [U, laurentMonomial₃, AddMonoidAlgebra.one_def]

def MonomialUnitHom₂ (n : ℕ) : Multiplicative (W n) →* (IntLaurentPolynomialRing n)ˣ where
  toFun w := U (Multiplicative.toAdd w)
  map_one' := U_zero
  map_mul' a b := U_add _ _

theorem U_zpow {n : ℕ} (w : W n) (k : ℤ) : U w ^ k = U (k • w) := by
  have h := map_zpow (MonomialUnitHom₂ n) (Multiplicative.ofAdd w) k
  rw [← ofAdd_zsmul] at h
  exact h.symm

theorem U_prod {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → W n) : ∏ i ∈ s, U (f i) = U (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [U_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, U_add]

theorem P_U {n : ℕ} (w : W n) (k : ℤ) : P (U w) k = laurentMonomial₃ (k • w) := by
  unfold P; rw [U_zpow]; rfl

theorem map_alt {n : ℕ} {K : Type*} [CommRing K] (φ : IntLaurentPolynomialRing n →+* K) (u : Fin n → Kˣ)
    (h : ∀ w, φ (laurentMonomial₃ w) = ((∏ i, u i ^ w i : Kˣ) : K)) (μ : W n) : φ (alt (fun _ => 0) μ) = A u μ := by
  unfold alt A AlternantMatrix
  rw [Finset.filter_true_of_mem (fun s _ i => rfl), Matrix.det_apply]
  simp only [map_sum, map_zsmul, h]
  refine Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ fun s => ?_
  simp only [Equiv.inv_apply, Perm.sign_inv, Units.smul_def, Matrix.of_apply, P, Units.coe_prod]
  congr 1

theorem monomial_eq_prod_zpow {n : ℕ} (w : W n) : laurentMonomial₃ w = ((∏ i, U (er i) ^ w i : (IntLaurentPolynomialRing n)ˣ) : IntLaurentPolynomialRing n) := by
  simp only [U_zpow, U_prod]
  simp only [U]
  congr 1
  ext j
  simp [er, Pi.single_apply, Finset.sum_apply]

theorem alt_eq {n : ℕ} (μ : W n) : alt (fun _ => 0) μ = A (fun i => U (er i)) μ :=
  map_alt (RingHom.id _) _ monomial_eq_prod_zpow μ

def sn (n : ℕ) : W n →+ W (n + 1) where
  toFun w := Fin.snoc w 0
  map_zero' := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_add' a b := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def ι (n : ℕ) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing (n + 1) := AddMonoidAlgebra.mapDomainRingHom ℤ (sn n)

theorem embedding_monomial {n : ℕ} (w : W n) : ι n (laurentMonomial₃ w) = laurentMonomial₃ (sn n w) := by
  simp [ι, laurentMonomial₃, AddMonoidAlgebra.mapDomainRingHom_apply, Finsupp.mapDomain_single]

theorem ι_eq {n : ℕ} (w : W n) : ι n (laurentMonomial₃ w) = ((∏ i, U (er i.castSucc) ^ w i : (IntLaurentPolynomialRing (n + 1))ˣ) : IntLaurentPolynomialRing (n + 1)) := by
  rw [embedding_monomial]
  simp only [U_zpow, U_prod]
  simp only [U]
  congr 1
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [sn, er, Pi.single_apply, Finset.sum_apply]
  · simp [sn, er, Pi.single_apply, Finset.sum_apply]

theorem alt_ι {n : ℕ} (μ : W n) : ι n (alt (fun _ => 0) μ) = A (fun i => U (er i.castSucc)) μ :=
  map_alt (ι n) _ ι_eq μ

theorem laurentMonomial_snoc {n : ℕ} (w : W n) (c : ℤ) :
    laurentMonomial₃ (Fin.snoc w c : W (n + 1)) = ι n (laurentMonomial₃ w) * P (U (er (Fin.last n))) c := by
  rw [embedding_monomial, P_U, ← laurentMonomial_add]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [sn, er]
  · simp [sn, er, Pi.single_apply]

theorem character_succ_branching {n : ℕ} (l : W (n + 1)) : ch l = ∑ m ∈ Fintype.piFinset (fun i : Fin n => Icc (l i.succ) (l i.castSucc)),
    ι n (ch m) * P (U (er (Fin.last n))) (∑ i, l i - ∑ i, m i) := by
  unfold ch
  simp only [gelfandTsetlinWeights]
  rw [Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun m _ => ?_
  rw [Multiset.map_map, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp [laurentMonomial_snoc]

def dl (n : ℕ) : W n := fun j => (n : ℤ) - 1 - (j : ℕ)

theorem del_eq {n : ℕ} : (del (fun _ : Fin n => (0 : ℕ)) : W n) = dl n := by
  funext i
  simp only [del, dl]
  rw [show (univ.filter fun j : Fin n => i < j ∧ True) = Ioi i by ext; simp, Fin.card_Ioi]
  have := i.isLt
  omega

theorem anti_of_mem {n : ℕ} {l : W (n + 1)} (hl : Antitone l) {m : W n}
    (hm : m ∈ Fintype.piFinset (fun i : Fin n => Icc (l i.succ) (l i.castSucc))) : Antitone m := by
  rw [Fintype.mem_piFinset] at hm
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · rw [h]
  · have a1 := (mem_Icc.1 (hm i)).1
    have a2 := (mem_Icc.1 (hm j)).2
    have a3 : l j.castSucc ≤ l i.succ := hl (Fin.succ_le_castSucc_iff.2 h)
    omega

theorem gtAux : ∀ (n : ℕ) (l : W n), Antitone l → ch l * alt (fun _ => 0) (dl n) = alt (fun _ => 0) (l + dl n)
  | 0, l, _ => by
    rw [show l + dl 0 = dl 0 from Subsingleton.elim _ _]
    have : ch l = 1 := by simp [ch, gelfandTsetlinWeights, laurentMonomial₃, AddMonoidAlgebra.one_def]
    rw [this, one_mul]
  | n + 1, l, hl => by
    have hd : ∀ l' : W (n + 1), l' + dl (n + 1) = fun j => l' j + ((n : ℤ) - (j : ℕ)) := by
      intro l'; funext j; simp only [Pi.add_apply, dl]; push_cast; ring
    have h0 := branch (K := IntLaurentPolynomialRing (n + 1)) (n := n) (fun i => U (er i)) (0 : W (n + 1)) (fun _ _ _ => le_rfl)
    simp only [Pi.zero_apply, Icc_self, Fintype.piFinset_singleton] at h0
    have hd0 : dl (n + 1) = fun j : Fin (n + 1) => (0 : ℤ) + ((n : ℤ) - (j : ℕ)) := by
      funext j; simp only [dl]; push_cast; ring
    have h0' : alt (fun _ => 0) (dl (n + 1)) = (∏ i : Fin n, ((U (er i.castSucc) : IntLaurentPolynomialRing (n + 1)) -
        U (er (Fin.last n)))) * ι n (alt (fun _ => 0) (dl n)) := by
      rw [alt_eq (dl (n + 1)), hd0, h0, alt_ι]
      simp only [sum_singleton, sum_const_zero, sub_self, P_zero, one_mul, zero_add]
      rfl
    have hm : ∀ m : W n, Antitone m → A (fun i => U (er i.castSucc)) (fun j => m j + ((n : ℤ) - 1 - (j : ℕ))) =
        ι n (ch m) * ι n (alt (fun _ => 0) (dl n)) := fun m hm => by
      rw [← map_mul, gtAux n m hm, alt_ι]; rfl
    rw [h0', hd, alt_eq (fun j => l j + ((n : ℤ) - (j : ℕ))), branch _ _ hl, character_succ_branching, sum_mul, mul_sum]
    refine sum_congr rfl fun m hm' => ?_
    rw [hm m (anti_of_mem hl hm')]
    ring

theorem gt_main (n : ℕ) (l : Dominant n) :
    ch l.1 * alt (fun _ => 0) (del fun _ => 0) = alt (fun _ => 0) (l.1 + del fun _ => 0) := by
  rw [del_eq]; exact gtAux n l.1 l.2

end SchurFunctorLifts.AlternantBranchingRule
end
end
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.AlternantBranchingRule
open SchurFunctorLifts

theorem perm_eq {n : ℕ} {μ ν : W n} (hμ : StrictAnti μ) (hν : StrictAnti ν) (t : Perm (Fin n))
    (h : ∀ i, μ (t i) = ν i) : t = 1 := by
  have mono : ∀ (a b : W n) (t : Perm (Fin n)), StrictAnti a → StrictAnti b → (∀ i, a (t i) = b i) →
      StrictMono t := by
    intro a b t ha hb h i j hij
    have := hb hij
    rw [← h i, ← h j] at this
    by_contra hc
    push_neg at hc
    rcases hc.eq_or_lt with he | hlt
    · rw [he] at this; exact lt_irrefl _ this
    · exact lt_asymm this (ha hlt)
  have h' : ∀ i, ν (t⁻¹ i) = μ i := by
    intro i; rw [← h]; simp
  have m1 := mono μ ν t hμ hν h
  have m2 := mono ν μ t⁻¹ hν hμ h'
  ext i
  have a1 : i ≤ t i := m1.le_apply
  have a2 : i ≤ t⁻¹ i := m2.le_apply
  have a3 : t i ≤ t (t⁻¹ i) := m1.monotone a2
  rw [show t (t⁻¹ i) = i from t.apply_symm_apply i] at a3
  simp only [Perm.coe_one, id_eq]
  exact congrArg Fin.val (le_antisymm a3 a1)

theorem strictAnti_staircase (n : ℕ) : StrictAnti (dl n) := by
  intro i j h
  simp only [dl]
  have : (i : ℕ) < j := h
  omega

theorem strictAnti_add_staircase {n : ℕ} {l : W n} (hl : Antitone l) : StrictAnti (l + dl n) := by
  intro i j h
  have h1 := hl h.le
  have h2 := strictAnti_staircase n h
  simp only [Pi.add_apply]
  omega

theorem coeff_alt {n : ℕ} {μ ν : W n} (hμ : StrictAnti μ) (hν : StrictAnti ν) :
    (alt (fun _ => 0) μ).coeff ν = if μ = ν then 1 else 0 := by
  unfold alt
  rw [Finset.filter_true_of_mem (fun s _ i => rfl), AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  rw [Finset.sum_eq_single (1 : Perm (Fin n))]
  · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial]
    have : pw 1 μ = μ := rfl
    simp [this]
  · intro s _ hs
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial]
    rw [if_neg, smul_zero]
    intro he
    apply hs
    have h1 : s.symm = 1 := perm_eq hμ hν s.symm fun i => congrFun he i
    rw [← Perm.inv_def] at h1
    exact inv_eq_one.1 h1
  · intro h; exact absurd (mem_univ _) h

theorem alt_staircase_ne_zero (n : ℕ) : alt (fun _ => 0) (dl n) ≠ 0 := by
  intro h
  have := coeff_alt (strictAnti_staircase n) (strictAnti_staircase n)
  rw [h] at this
  simp at this

theorem coeff_sum_alt_eq_count {n : ℕ} (N : Multiset (Dominant n)) (m0 : Dominant n) :
    ((N.map fun m => alt (fun _ => 0) (m.1 + dl n)).sum).coeff (m0.1 + dl n) = N.count m0 := by
  induction N using Multiset.induction_on with
  | empty => simp
  | cons a N ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      coeff_alt (strictAnti_add_staircase a.2) (strictAnti_add_staircase m0.2), Multiset.count_cons]
    have e : (a.1 + dl n = m0.1 + dl n) ↔ m0 = a :=
      ⟨fun h => (Subtype.ext (add_right_cancel h)).symm, fun h => h ▸ rfl⟩
    simp only [e]
    split_ifs <;> push_cast <;> ring

theorem eq_of_sum_character_eq {n : ℕ} {N N' : Multiset (Dominant n)}
    (h : (N.map fun m => ch m.1).sum = (N'.map fun m => ch m.1).sum) : N = N' := by
  have key : ∀ N : Multiset (Dominant n), (N.map fun m => ch m.1).sum * alt (fun _ => 0) (dl n) =
      (N.map fun m => alt (fun _ => 0) (m.1 + dl n)).sum := by
    intro N
    rw [← Multiset.sum_map_mul_right]
    congr 1
    exact Multiset.map_congr rfl fun m _ => gtAux n m.1 m.2
  refine Multiset.ext.2 fun m0 => ?_
  have := congrArg (fun f => (f * alt (fun _ => 0) (dl n)).coeff (m0.1 + dl n)) h
  simp only [key, coeff_sum_alt_eq_count] at this
  exact_mod_cast this

theorem monomialSum_bind {n : ℕ} {α : Type*} (N : Multiset α) (f : α → Multiset (W n)) :
    ms (N.bind f) = (N.map fun a => ms (f a)).sum := by
  unfold ms
  rw [Multiset.map_bind, Multiset.sum_bind]

theorem littlewood_richardson_unique : LittlewoodRichardsonUnique := by
  intro n l k N N' h h'
  unfold LR at h h'
  apply eq_of_sum_character_eq
  have := congrArg ms (h.symm.trans h')
  rw [monomialSum_bind, monomialSum_bind] at this
  exact this

theorem complexEval_character {n : ℕ} (x : Fin n → ℂˣ) (l : W n) :
    evC x (ch l) = ((gelfandTsetlinWeights n l).map (mon fun i => (x i : ℂ))).sum := by
  unfold ch
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp [evalUnits_monomial, mon, Units.coe_prod]

theorem sanChar : WeylCharacterFormula := by
  intro n l x hx
  let u : Fin n → ℂˣ := fun i => Units.mk0 (x i) (hx i)
  have hG := congrArg (evC u) (gtAux n l.1 l.2)
  rw [map_mul, map_alt (evC u) u (evalUnits_monomial u), map_alt (evC u) u (evalUnits_monomial u), complexEval_character] at hG
  have hu : (fun i => (u i : ℂ)) = x := rfl
  rw [hu] at hG
  unfold eig
  convert hG using 2
  · rw [A, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, AlternantMatrix, Matrix.of_apply, P, dl]
    have : ((n : ℤ) - 1 - (i : ℕ)) = ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by have := i.isLt; omega
    rw [this, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · rw [A, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, AlternantMatrix, Matrix.of_apply, P, dl, Pi.add_apply]
    have : ((n : ℤ) - 1 - (i : ℕ)) = ((n - 1 - (i : ℕ) : ℕ) : ℤ) := by have := i.isLt; omega
    rw [this, Units.val_zpow_eq_zpow_val]
    rfl

end SchurFunctorLifts.AlternantBranchingRule
end
end
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.AlternantBranchingRule
open SchurFunctorLifts

theorem gt_sum : ∀ (n : ℕ) (l : W n), ∀ w ∈ gelfandTsetlinWeights n l, ∑ i, w i = ∑ i, l i
  | 0, l, w, _ => by simp
  | n + 1, l, w, hw => by
    simp only [gelfandTsetlinWeights, Multiset.mem_bind, Multiset.mem_map] at hw
    obtain ⟨m, _, w', hw', rfl⟩ := hw
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [gt_sum n m w' hw']
    ring

theorem mem_gt : ∀ (n : ℕ) (l : W n), Antitone l → l ∈ gelfandTsetlinWeights n l
  | 0, l, _ => by
    simp only [gelfandTsetlinWeights, Multiset.mem_singleton]
    exact Subsingleton.elim _ _
  | n + 1, l, hl => by
    simp only [gelfandTsetlinWeights, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Fintype.mem_piFinset]
    refine ⟨fun i => l i.castSucc, fun i => mem_Icc.2 ⟨hl Fin.castSucc_lt_succ.le, le_rfl⟩,
      fun i => l i.castSucc, mem_gt n _ fun i j h => hl (Fin.castSucc_le_castSucc_iff.2 h), ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      rw [Fin.sum_univ_castSucc l]
      ring
    · simp only [Fin.snoc_castSucc]

theorem card_gt_pos {n : ℕ} {l : W n} (hl : Antitone l) : 0 < Multiset.card (gelfandTsetlinWeights n l) :=
  Multiset.card_pos_iff_exists_mem.2 ⟨l, mem_gt n l hl⟩

theorem card_gt_succ {n : ℕ} (l : W (n + 1)) (hl : Antitone l) :
    #(Fintype.piFinset fun i : Fin n => Icc (l i.succ) (l i.castSucc)) ≤ Multiset.card (gelfandTsetlinWeights (n + 1) l) := by
  simp only [gelfandTsetlinWeights, Multiset.card_bind, Multiset.map_map, Function.comp_def, Multiset.card_map]
  rw [← Finset.sum_eq_multiset_sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => card_gt_pos (anti_of_mem hl hm)

theorem two_le {n : ℕ} (l : Dominant n) (hs : ∑ i, l.1 i = 0) (h0 : l.1 ≠ 0) : 2 ≤ Multiset.card (gelfandTsetlinWeights n l.1) := by
  cases n with
  | zero => exact absurd (Subsingleton.elim _ _) h0
  | succ n =>
    refine le_trans ?_ (card_gt_succ l.1 l.2)
    by_cases hc : ∀ i : Fin n, l.1 i.succ = l.1 i.castSucc
    · exfalso
      have hk : ∀ j : Fin (n + 1), l.1 j = l.1 0 := by
        intro j
        induction j using Fin.induction with
        | zero => rfl
        | succ i ih => rw [hc i, ih]
      have : ∑ i, l.1 i = (n + 1 : ℕ) * l.1 0 := by
        rw [Finset.sum_congr rfl fun j _ => hk j]; simp
      rw [this] at hs
      have h00 : l.1 0 = 0 := by
        rcases mul_eq_zero.1 hs with h | h
        · norm_cast at h
        · exact h
      exact h0 (funext fun j => by rw [hk j, h00]; rfl)
    · push_neg at hc
      obtain ⟨i, hi⟩ := hc
      have hlt : l.1 i.succ < l.1 i.castSucc := lt_of_le_of_ne (l.2 Fin.castSucc_lt_succ.le) hi
      rw [Fintype.card_piFinset]
      have h1 : ∀ j ∈ (univ : Finset (Fin n)), 1 ≤ #(Icc (l.1 j.succ) (l.1 j.castSucc)) := by
        intro j _
        rw [Int.card_Icc]
        have := l.2 (Fin.castSucc_lt_succ (i := j)).le
        omega
      have h2 : 2 ≤ #(Icc (l.1 i.succ) (l.1 i.castSucc)) := by
        rw [Int.card_Icc]; omega
      exact le_trans h2 (Finset.single_le_prod' h1 (mem_univ i))

theorem character_zero₃ : ∀ n : ℕ, ch (0 : W n) = 1
  | 0 => by simp [ch, gelfandTsetlinWeights, laurentMonomial₃, AddMonoidAlgebra.one_def]
  | n + 1 => by
    rw [character_succ_branching]
    simp only [Pi.zero_apply, Icc_self, Fintype.piFinset_singleton, sum_singleton, sum_const_zero, sub_self,
      P_zero, mul_one]
    have : (fun _ : Fin n => (0 : ℤ)) = 0 := rfl
    rw [this, character_zero₃ n, map_one]

def E0 (n : ℕ) : W n := fun i => if (i : ℕ) = 0 then 1 else 0

theorem S_e0 (k : ℕ) : Fintype.piFinset (fun i : Fin (k + 1) => Icc (E0 (k + 2) i.succ) (E0 (k + 2) i.castSucc)) =
    {E0 (k + 1), 0} := by
  ext m
  simp only [Fintype.mem_piFinset, mem_Icc, mem_insert, mem_singleton, E0, Fin.val_succ, Fin.val_castSucc,
    funext_iff, Pi.zero_apply]
  constructor
  · intro h
    have h0 := h 0
    simp only [Fin.val_zero] at h0
    by_cases hm : m 0 = 0
    · right; intro i
      have := h i
      by_cases hi : (i : ℕ) = 0
      · rw [show i = 0 from Fin.ext hi]; exact hm
      · simp only [hi, if_false] at this; omega
    · left; intro i
      have := h i
      by_cases hi : (i : ℕ) = 0
      · rw [show i = 0 from Fin.ext hi]; simp; omega
      · simp only [hi, if_false] at this; omega
  · rintro (h | h) i <;> rw [h i] <;> split_ifs <;> simp_all

theorem embedding_monomial_unitVector {n : ℕ} (r : Fin n) : ι n (laurentMonomial₃ (er r)) = laurentMonomial₃ (er r.castSucc) := by
  rw [embedding_monomial]
  congr 1
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [sn, er]
  · simp [sn, er, Pi.single_apply]

theorem ch_E0_eq_e1 : ∀ n : ℕ, 0 < n → ch (E0 n) = e1 n
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by
    rw [character_succ_branching]
    have : ∀ m : W 0, m = 0 := fun m => Subsingleton.elim _ _
    rw [Finset.sum_eq_single (0 : W 0) (fun b _ hb => absurd (this b) hb)
      (fun h => absurd (Fintype.mem_piFinset.2 fun i => i.elim0) h)]
    rw [character_zero₃, map_one, one_mul, P_U]
    simp [e1, E0]
  | k + 2, _ => by
    rw [character_succ_branching, S_e0, sum_insert]
    · rw [sum_singleton, ch_E0_eq_e1 (k + 1) (Nat.succ_pos k), character_zero₃, map_one, one_mul, P_U, P_U]
      have s1 : ∑ i, E0 (k + 2) i - ∑ i, E0 (k + 1) i = 0 := by simp [E0]
      have s2 : ∑ i, E0 (k + 2) i - ∑ i, (0 : W (k + 1)) i = 1 := by simp [E0]
      rw [s1, s2, zero_smul, one_smul]
      have hz : laurentMonomial₃ (0 : W (k + 2)) = 1 := by simp [laurentMonomial₃, AddMonoidAlgebra.one_def]
      rw [hz, mul_one]
      unfold e1
      rw [map_sum, Fin.sum_univ_castSucc (f := fun r : Fin (k + 2) => laurentMonomial₃ (er r))]
      simp only [embedding_monomial_unitVector]
    · simp only [mem_singleton]
      intro h
      have := congrFun h 0
      simp [E0] at this

end SchurFunctorLifts.AlternantBranchingRule
end
end
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open AlternantBranchingRule

namespace AlternantBranchingRule

theorem monomialSum_injective {n : ℕ} {S S' : Multiset (W n)} (h : ms S = ms S') : S = S' := by
  have := congrArg weightMultiset₂ h
  rwa [weights_monomialSum, weights_monomialSum] at this

theorem exists_basis_character_littlewoodRichardson : ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B) (k : R →+* IntLaurentPolynomialRing n) lam,
    IsSch D k (fun _ => 0) lam → ∃ e : Dominant n ≃ B, (∀ l, k (D.b (e l)) = ch l.1) ∧ ∀ l m, LR l m
      ((D.b.repr (D.b (e l) * D.b (e m))).sum fun c j => j.toNat • ({e.symm c} : Multiset (Dominant n))) := by
  intro n R B _ D k lam hS
  obtain ⟨_, _, _, hk⟩ := hS
  let dE : Dominant n ≃ {l : W n // Dom (fun _ => 0) l} :=
    Equiv.subtypeEquivRight fun l => ⟨fun h i j hij _ => h hij, fun h i j hij => h i j hij rfl⟩
  let e : Dominant n ≃ B := dE.trans lam.symm
  have he : ∀ l, k (D.b (e l)) = ch l.1 := by
    intro l
    have h1 := hk (e l)
    have h2 : (lam (e l)).1 = l.1 := by simp [e, dE]
    rw [h2, ← gt_main n l, del_eq] at h1
    exact mul_right_cancel₀ (alt_staircase_ne_zero n) h1
  refine ⟨e, he, fun l m => ?_⟩
  unfold LR
  apply monomialSum_injective
  rw [monomialSum_bind_add, monomialSum_bind]
  change ch l.1 * ch m.1 = _
  rw [← he l, ← he m, ← map_mul]
  let Φ : Multiset (Dominant n) →+ IntLaurentPolynomialRing n :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun a : Dominant n => ms (gelfandTsetlinWeights n a.1))
  change _ = Φ _
  conv_lhs => rw [← D.b.linearCombination_repr (D.b (e l) * D.b (e m)), Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp : 0 ≤ D.b.repr (D.b (e l) * D.b (e m)) c := D.pos (e l) (e m) c
  rw [map_zsmul, map_nsmul, ← Int.toNat_of_nonneg hp, natCast_zsmul, Int.toNat_natCast]
  congr 1
  rw [← e.apply_symm_apply c, he, e.apply_symm_apply]
  simp [Φ]
  rfl

end AlternantBranchingRule

theorem gT : GelfandTsetlinWeylFormula := fun n l => gt_main n l

theorem gT2 : GT2 := fun _ => ⟨sanChar, littlewood_richardson_unique, fun n l => ⟨weights_monomialSum _, gt_sum n l.1, mem_gt n l.1 l.2,
    two_le l, fun h hn => by rw [h]; exact ch_E0_eq_e1 n hn,
    fun x => ⟨by rw [complexEval_character]; rfl, fun w => by simp [evalUnits_monomial, mon, Units.coe_prod]⟩⟩, exists_basis_character_littlewoodRichardson⟩

end SchurFunctorLifts

end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace SatoTateDichotomy

theorem ex_circ {n : ℕ} (z : Fin n → ℂ) (h : ∀ i, ‖z i‖ = 1) : ∃ c : Fin n → Circle, ∀ i, (c i : ℂ) = z i := by
  refine ⟨fun i => Circle.exp (Complex.arg (z i)), fun i => ?_⟩
  have := Complex.norm_mul_exp_arg_mul_I (z i)
  rw [h i] at this
  simpa [Circle.coe_exp] using this

theorem glue {ι : Type} {n : ℕ} (S : Finset ι) (z : {v // v ∉ S} → Fin n → ℂ) (h : ∀ v i, ‖z v i‖ = 1) :
    ∃ c : ι → Fin n → Circle, ∀ (v : {v // v ∉ S}) i, (c v.1 i : ℂ) = z v i := by
  choose c hc using fun v => ex_circ (z v) (h v)
  refine ⟨fun v => if h : v ∉ S then c ⟨v, h⟩ else 1, fun v i => ?_⟩
  simp only [v.2, not_false_eq_true, dite_true]
  exact hc v i

theorem nsmul_bind {α β : Type} (m : ℕ) (s : Multiset α) (g : α → Multiset β) :
    (m • s).bind g = m • s.bind g := by
  induction m with
  | zero => simp
  | succ m ih => simp [succ_nsmul, Multiset.add_bind, ih]

theorem bind_fs {B E : Type} (e : E ≃ B) (f : B →₀ ℤ) (ψ : B → Multiset ℂ) :
    (f.sum fun c j => j.toNat • ({e.symm c} : Multiset E)).bind (fun m => ψ (e m)) =
      f.sum fun c j => j.toNat • ψ c := by
  simp only [Finsupp.sum]
  induction f.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih, nsmul_bind]
    simp

theorem fin_ord {a b : ℂˣ} (h : IsOfFinOrder (a / b)) : IsOfFinOrder ((a : ℂ) / b) := by
  have := (Units.coeHom ℂ).isOfFinOrder h
  simpa [Units.val_div_eq_div_val] using this

section loc
variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (k : R →+* IntLaurentPolynomialRing n)

theorem loc9 (h9 : N9) (hU : UltralimitsAreSheets) (h2 : 2 ≤ n) (lam) (hS : IsSch D k (fun _ => 0) lam) (hH : L.Hom k) (p : ι) :
    ∃ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧ (∀ ρ, (L.ψ p ρ).sum = evC z (k (D.b ρ))) ∧
    ((∃ s : Perm (Fin n), z = L.α p ∘ s) ∨ ∃ i j, i ≠ j ∧ (z i / z j) ^ M0 n = 1) ∧
    ((∀ ρ, L.ψ p ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC (L.α p) (laurentMonomial₃ w)) ∨
      ((∃ i j, i ≠ j ∧ (L.α p i / L.α p j) ^ MM n = 1) ∧
        ∃ i j, L.α p i ≠ L.α p j ∧ IsOfFinOrder (L.α p i / L.α p j))) := by
  have hU' := (hU n R B D ι L).1
  refine h9 n R B D h2 k lam L.π hS L.hπ (L.α p) (L.ψ p) (L.unit p) (hU' p) ?_ (L.one p) ?_ (L.ψπ p)
  · intro ρ; rw [L.card, (hH ρ).1]
  · intro a c; exact L.mul p a c

theorem std (hS : ∀ x y, k x = k y → x = y) (hk : k D.π = e1 n) {E : Type} (e : E ≃ B) (l : E)
    (h : k (D.b (e l)) = e1 n) : e l = L.π := by
  have h1 : D.b (e l) = D.b L.π := hS _ _ (by rw [h, ← L.hπ, hk])
  exact D.b.injective h1

end loc
end SatoTateDichotomy
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
namespace MonomialEvaluationIndependence

theorem ev_mon {n : ℕ} (t : Fin n → ℂ) (h : ∀ i, t i ≠ 0) (β : W n) :
    evC (fun i => Units.mk0 (t i) (h i)) (laurentMonomial₃ β) = mon t β := by
  rw [evalUnits_monomial]
  simp [mon]

theorem indep {F : Type} [Field F] [NumberField F] {n : ℕ} (S : Finset (Pl F)) (t : Pl F → Fin n → ℂ)
    (hg : SatakeRelationsDensityZero S t) (𝓕 : Filter (Out F S)) (h𝓕 : ∀ A, A ∈ 𝓕 ↔ DirichletDensityZero (qo S) Aᶜ)
    (hd : ∀ A : Set (Pl F), upperDens A = 0 ↔ DirichletDensityZero (qo S) {v | v.1 ∈ A})
    (α : Out F S → Fin n → ℂˣ) (hα : ∀ v i, (α v i : ℂ) = t v.1 i) : Indep α 𝓕 := by
  intro β h0 hs
  have hn : DirichletDensityZero (qo S) {v : Out F S | v.1 ∈ Rel S t β} := (hd _).1 (hg β h0 hs)
  have hm : {v : Out F S | v.1 ∈ Rel S t β}ᶜ ∈ 𝓕 := (h𝓕 _).2 (by simpa using hn)
  refine mem_of_superset hm ?_
  intro v hv he
  apply hv
  refine ⟨v.2, 1, ?_⟩
  have hne : ∀ i, t v.1 i ≠ 0 := fun i => by rw [← hα]; exact (α v i).ne_zero
  have : α v = fun i => Units.mk0 (t v.1 i) (hne i) := by
    funext i; ext; simp [hα]
  rw [this, ev_mon] at he
  simpa using he

end MonomialEvaluationIndependence

theorem end2 : UltralimitSheetImplication := by
  intro hC hFI hB hX hUD hRing hUlt hA3 hMu hGA hME hUC hCL F _ _ _ f S t hn hsat hg hu
  have hFIF := hFI F
  have hC2 : C2 F := (hC F).1
  obtain ⟨hPlc, hM1, -⟩ := hFIF.2.2.2 S
  obtain ⟨X, hXf, hXa⟩ := hX.1 F hFIF hC2 S
  have hne : ∀ (v : Out F S) i, t v.1 i ≠ 0 := fun v i h => by
    have := hu v.1 v.2 i
    rw [h] at this
    simp at this
  obtain ⟨π, hπ⟩ := hXa f (fun v => Finset.univ.val.map (t v.1)) (fun v => hsat v.1 v.2) (by
    intro v z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hu v.1 v.2 i)
  let α : Out F S → Fin f.n → ℂˣ := fun v i => Units.mk0 (t v.1 i) (hne v i)
  obtain ⟨R, B, _, D, L, cl, hLα, hψ, hrk, hmean⟩ := hRing hB _ _ X f.n α π hPlc hM1 (by
    intro p
    rw [hπ]
    simp [α])
  obtain ⟨𝓕, hbot, h𝓕, hmu⟩ := hMu hB _ _ hPlc hM1
  have hI : Indep L.α 𝓕 := MonomialEvaluationIndependence.indep S t hg 𝓕 h𝓕 (hUD F hB S hPlc hM1).1 L.α (by
    intro v i
    rw [hLα]
    simp [α])
  obtain ⟨⟨φ, hφ⟩, hall⟩ := hA3 hUlt f.n R B D _ L 𝓕 hbot hI
  obtain ⟨g⟩ := hGA f.n R B D hn φ hφ
  obtain ⟨hHom, hA⟩ := hall g
  have hE := hME f.n R B D hn g (hmu f.n R B D L g hHom hA hmean)
  have hU := hUC f.n R B D hn g hE
  obtain ⟨blk, lam, hS, hb⟩ := hCL f.n R B D hn g hE hU
  obtain rfl := hb ⟨L.π, L.hπ⟩
  refine ⟨R, B, _, D, L, g.k, lam, hS, hHom, ?_, ?_⟩
  · intro v i
    rw [hLα]
    simp [α]
  · intro ρ
    obtain ⟨h, hh, hF⟩ := hXf (cl ρ)
    refine ⟨h, by rw [hh, hrk], ?_, ?_⟩
    · intro v
      show Sat v.1 h.φ (L.ψ v ρ)
      rw [hψ]
      exact hF v
    · intro v z hz
      have hz' : z ∈ L.ψ v ρ := hz
      rw [hψ] at hz'
      exact (X.card _ v).2 z hz'

end SchurFunctorLifts
end
end
