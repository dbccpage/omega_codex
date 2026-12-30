import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open Finset Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

variable {N : ℕ}

def id1 (I : Finset (Fin N)) : Fin N → ℕ := fun j => if j ∈ I then 1 else 0
theorem sum_id1 (I : Finset (Fin N)) : ∑ j, id1 I j = I.card := by simp [id1]
theorem id1_le (I : Finset (Fin N)) (j) : id1 I j ≤ 1 := by unfold id1; split_ifs <;> simp
def gp {R : Type} [CommRing R] (f : Finset (Fin N) → R) : R[X] := ∑ I, monomial I.card (f I)
theorem coeff_generatingPoly {R : Type} [CommRing R] (f : Finset (Fin N) → R) (i) : (gp f).coeff i = ∑ I ∈ powersetCard i univ, f I := by
  rw [gp, finset_sum_coeff, ← powerset_univ, powersetCard_eq_filter, sum_filter]
  exact sum_congr rfl fun I _ => coeff_monomial
theorem eval_generatingPoly {R : Type} [CommRing R] (f : Finset (Fin N) → R) (y) : (gp f).eval y = ∑ I, y ^ I.card * f I := by
  simp [gp, eval_finset_sum, mul_comm]
structure Gen (E : ℂ[X]) (s : (Fin N → ℕ) → ℂ) : Prop where
  zero : ∀ l, ¬ Antitone l → s l = 0
  rule : ∀ l, Antitone l → gp (fun I => s (l + id1 I)) = C (s l) * E

theorem Gen.uq0 {E} {s : (Fin N → ℕ) → ℂ} (h : Gen E s) (h0 : s 0 = 0) (l) : s l = 0 := by
  induction hd : ∑ j, l j using Nat.strong_induction_on generalizing l with | _ d ih =>
  induction hc : (univ.filter fun j => l j = 0).card using Nat.strong_induction_on generalizing l with | _ c ih2 =>
  by_cases an : Antitone l
  swap; · exact h.zero l an
  by_cases l0 : l = 0
  · rw [l0, h0]
  let J := univ.filter fun j => l j ≠ 0
  have e : (fun j => l j - 1) + id1 J = l := funext fun j => by
    simp only [Pi.add_apply, id1, J, mem_filter, mem_univ, true_and]; split_ifs <;> omega
  have sm : ∀ I : Finset (Fin N), ∑ j, ((fun j => l j - 1) + id1 I) j = ∑ j, (l j - 1) + I.card := fun I => by
    simp only [Pi.add_apply, sum_add_distrib, sum_id1]
  have s1 := sm J
  rw [e, hd] at s1
  have J0 : 0 < J.card := card_pos.2 ((Function.ne_iff.1 l0).imp fun j hj => by simpa [J] using hj)
  have r := congrArg (coeff · J.card) (h.rule (fun j => l j - 1) fun a b hab => Nat.sub_le_sub_right (an hab) 1)
  simp only [coeff_generatingPoly, ih _ (by omega : ∑ j, (l j - 1) < d) _ rfl, map_zero, zero_mul, coeff_zero] at r
  rwa [sum_eq_single_of_mem J (by simp) fun I hI n => ?_, e] at r
  have cI : I.card = J.card := (mem_powersetCard.1 hI).2
  by_contra ne
  have a2 : Antitone ((fun j => l j - 1) + id1 I) := by_contra fun x => ne (h.zero _ x)
  obtain ⟨j, j1, j2⟩ := not_subset.1 fun x => n (eq_of_subset_of_card_le x cI.ge)
  have j3 : l j = 0 := by simpa [J] using j2
  refine ne (ih2 _ (hc ▸ card_lt_card ⟨fun x hx => ?_, fun x => by simpa [j3, id1, j1] using @x j⟩) _ (by rw [sm, cI, s1]) rfl)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  rcases le_total x j with b | b
  · have := a2 b
    rw [hx] at this
    simp [id1, j1] at this
  · have := an b
    omega
theorem Gen.smul {E} {s : (Fin N → ℕ) → ℂ} (h : Gen E s) (c : ℂ) : Gen E fun l => c * s l :=
  ⟨fun l a => by rw [h.zero l a, mul_zero], fun l a => by
    rw [map_mul, mul_assoc, ← h.rule l a]; ext i; simp [coeff_generatingPoly, mul_sum]⟩
theorem Gen.uq {E} {s t : (Fin N → ℕ) → ℂ} (h : Gen E s) (h' : Gen E t) (h0 : s 0 = t 0) : s = t := funext fun l =>
  sub_eq_zero.1 (Gen.uq0 (E := E) (s := fun l => s l - t l) ⟨fun l a => by rw [h.zero l a, h'.zero l a, sub_self], fun l a => by
    rw [map_sub, sub_mul, ← h.rule l a, ← h'.rule l a]; ext i; simp [coeff_generatingPoly]⟩ (sub_eq_zero.2 h0) l)

def CoefficientDeterminant (r : ℕ → PowerSeries ℂ) (l : Fin N → ℕ) : ℂ := Matrix.det (.of fun j i : Fin N => (r i).coeff (l j + j.rev))
theorem wall (r) {l : Fin N → ℕ} (h : ∀ j j', j ≤ j' → l j' ≤ l j + 1) (n : ¬ Antitone l) : CoefficientDeterminant r l = 0 := by
  cases N with
  | zero => exact (n fun a => a.elim0).elim
  | succ N =>
    obtain ⟨j, hj⟩ := not_forall.1 (mt Fin.antitone_iff_succ_le.2 n)
    have := h _ _ (Fin.castSucc_le_succ j)
    refine Matrix.det_zero_of_row_eq (Fin.castSucc_lt_succ (i := j)).ne (funext fun i => ?_)
    simp only [Matrix.of_apply, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    congr 2
    omega
theorem ml (u u' : Fin N → Fin N → ℂ) (y : ℂ) : Matrix.det (.of fun j i => y * u' j i + u j i) =
    ∑ I : Finset (Fin N), y ^ I.card * Matrix.det (.of fun j => if j ∈ I then u' j else u j) := by
  refine ((Matrix.detRowAlternating (R := ℂ)).toMultilinearMap.map_add_univ (fun j => y • u' j) u).trans (sum_congr rfl fun I _ => ?_)
  have := Matrix.det_mul_column (fun j => if j ∈ I then y else 1) (.of fun j => if j ∈ I then u' j else u j)
  rw [prod_ite_mem, univ_inter, prod_const] at this
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun j i => ?_)) this
  by_cases h : j ∈ I <;> simp [h]

def G1 (w : ℂ) : PowerSeries ℂ := .mk (w ^ ·)
theorem geometricSeries_eq_one_add (w : ℂ) : G1 w = 1 + .X * (.C w * G1 w) := by
  ext n; cases n <;> simp [G1, PowerSeries.coeff_one, pow_succ']
def row (z : ℕ → ℂ) (i : ℕ) : PowerSeries ℂ := .X ^ i * ∏ l ∈ range (i + 1), G1 (z l)
theorem row_succ (z : ℕ → ℂ) (i x : ℕ) :
    (row z i).coeff (x + 1) = z i * (row z i).coeff x + if i = 0 then 0 else (row z (i - 1)).coeff x := by
  cases i with
  | zero => simp [row, G1, pow_succ']
  | succ i =>
    have : row z (i + 1) = .X * (.C (z (i + 1)) * row z (i + 1) + row z i) := by
      simp only [row, prod_range_succ _ (i + 1)]
      linear_combination (PowerSeries.X ^ (i + 1) * ∏ l ∈ range (i + 1), G1 (z l)) * geometricSeries_eq_one_add (z (i + 1))
    conv_lhs => rw [this]
    simp
def schurFunction (z : ℕ → ℂ) (l : Fin N → ℕ) : ℂ := if Antitone l then CoefficientDeterminant (row z) l else 0
theorem an0 : Antitone (0 : Fin N → ℕ) := fun _ _ _ => le_rfl
theorem schurFunction_zero (z) : schurFunction (N := N) z 0 ≠ 0 := by
  have := Matrix.det_permute (Fin.revPerm (n := N)) (.of fun j i : Fin N => (row z i).coeff j)
  rw [Matrix.det_of_lowerTriangular (.of fun j i : Fin N => (row z i).coeff j) fun j i h => by
    simp [row, PowerSeries.coeff_X_pow_mul', show ¬ i ≤ j from not_le.2 h], prod_eq_one fun j _ => by
    simp [row, PowerSeries.coeff_X_pow_mul', map_prod, G1]] at this
  rw [schurFunction, if_pos an0, show CoefficientDeterminant (row z) 0 = _ from Eq.trans (congrArg Matrix.det (Matrix.ext fun j i => by simp)) this]
  simp
theorem Gen_sch_formula (z) : Gen (N := N) (∏ i ∈ range N, (1 + C (z i) * X)) (schurFunction z) := by
  refine ⟨fun l a => if_neg a, fun l a => Polynomial.funext fun y => ?_⟩
  let B : Matrix (Fin N) (Fin N) ℂ := .of fun i' i => (if i' = i then 1 + z i * y else 0) + if i'.val + 1 = i then y else 0
  have dB : B.det = ∏ i ∈ range N, (1 + z i * y) := by
    rw [Matrix.det_of_upperTriangular fun i j (h : j < i) => by
      simp [B, h.ne', show ¬ i.val + 1 = j by have := Fin.lt_def.1 h; omega], ← Fin.prod_univ_eq_prod_range]
    simp [B]
  rw [eval_generatingPoly, schurFunction, if_pos a, eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  rw [← dB, CoefficientDeterminant, ← Matrix.det_mul]
  refine Eq.trans (sum_congr rfl fun I _ => congrArg _ ?_) ((ml (fun j i => (row z i).coeff (l j + j.rev))
    (fun j i => (row z i).coeff (l j + j.rev + 1)) y).symm.trans (congrArg _ (Matrix.ext fun j i => ?_)))
  · rw [show schurFunction z (l + id1 I) = CoefficientDeterminant (row z) (l + id1 I) from ite_eq_left_iff.2 fun n => (wall _ (fun j j' h => by
      have := a h; have := id1_le I j'; simp only [Pi.add_apply]; omega) n).symm]
    exact congrArg _ (Matrix.ext fun j i => by by_cases h : j ∈ I <;> simp [id1, h, add_right_comm])
  · simp only [B, Matrix.of_apply, Matrix.mul_apply, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true,
      row_succ]
    obtain ⟨_ | i, hi⟩ := i
    · simp; ring
    · rw [sum_eq_single_of_mem ⟨i, by omega⟩ (mem_univ _) fun b _ n => if_neg fun h => n (Fin.ext (by simpa using h))]
      simp; ring

def AlternatingPieriSum (z : ℂ) (s : (Fin N → ℕ) → ℂ) (ν : Fin N → ℕ) : ℂ :=
  if Antitone ν then ∑ I : Finset (Fin N), (-z) ^ I.card * if id1 I ≤ ν then s (ν - id1 I) else 0 else 0
theorem Dz_sch_formula (z : ℕ → ℂ) : AlternatingPieriSum (N := N) (z 0) (schurFunction z) = schurFunction (Function.update z 0 0) := funext fun ν => by
  refine ite_congr rfl (fun a => ?_) fun _ => rfl
  refine Eq.trans (sum_congr rfl fun I _ => congrArg _ ?_) ((ml (fun j i => (row z i).coeff (ν j + j.rev))
    (fun j i => (.X * row z i : PowerSeries ℂ).coeff (ν j + j.rev)) (-z 0)).symm.trans (congrArg _ (Matrix.ext fun j i => ?_)))
  · have b := id1_le I
    have w : ∀ c, ∀ j j', j ≤ j' → ν j' + c - id1 I j' ≤ ν j + c - id1 I j + 1 := fun c j j' h => by
      have := a h; have := b j; omega
    split_ifs with h
    · rw [show schurFunction z (ν - id1 I) = CoefficientDeterminant (row z) (ν - id1 I) from ite_eq_left_iff.2 fun n => (wall _ (w 0) n).symm]
      refine congrArg _ (Matrix.ext fun j i => ?_)
      have := h j
      by_cases e : j ∈ I <;> simp only [id1, e, if_true, if_false, Matrix.of_apply, Pi.sub_apply, Nat.sub_zero] at this ⊢
      rw [← PowerSeries.coeff_succ_X_mul]; congr 2; omega
    · refine Eq.trans (Eq.symm (?_ : CoefficientDeterminant (fun i => .X * row z i) (fun j => ν j + 1 - id1 I j) = 0))
        (congrArg _ (Matrix.ext fun j i => by by_cases e : j ∈ I <;> simp [id1, e, add_right_comm _ 1]))
      by_contra n
      obtain ⟨j, hj⟩ := not_forall.1 h
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
      have : ν (.last n') + 1 - id1 I (.last n') ≤ ν j + 1 - id1 I j := (by_contra fun x => n (wall _ (w 1) x) : Antitone _) j.le_last
      refine n (Matrix.det_eq_zero_of_row_eq_zero (.last n') fun i => ?_)
      have := b j
      have : ν j < id1 I j := not_le.1 hj
      simp [show ν (.last n') + 1 - id1 I (.last n') = 0 by omega]
  · have : row (Function.update z 0 0) i = .C (-z 0) * (.X * row z i) + row z i := by
      simp only [row, prod_range_succ', Function.update_self, Function.update_of_ne (Nat.succ_ne_zero _), map_neg]
      have g := geometricSeries_eq_one_add 0
      rw [map_zero, zero_mul, mul_zero, add_zero] at g
      rw [g]
      linear_combination (-PowerSeries.X ^ i.val * ∏ l ∈ range i, G1 (z (l + 1))) * geometricSeries_eq_one_add (z 0)
    simp only [Matrix.of_apply, this, map_add, PowerSeries.coeff_C_mul]

def LinearFactorProduct₂ (a : Multiset ℂ) : ℂ[X] := (a.map fun z => 1 + C z * X).prod
theorem EE_cons_eq_mul_one_add (z a) : LinearFactorProduct₂ (z ::ₘ a) = LinearFactorProduct₂ a * (1 + C z * X) := by rw [LinearFactorProduct₂, Multiset.map_cons, Multiset.prod_cons, mul_comm, LinearFactorProduct₂]
theorem ex_f (a : Multiset ℂ) : ∀ N, a.card ≤ N → ∃ f : ℕ → ℂ, ∏ i ∈ range N, (1 + C (f i) * X) = LinearFactorProduct₂ a := by
  induction a using Multiset.induction_on with
  | empty => exact fun N _ => ⟨0, by simp [LinearFactorProduct₂]⟩
  | cons z a ih =>
    rintro (_ | N) h
    · simp at h
    obtain ⟨f, hf⟩ := ih N (by simpa using h)
    exact ⟨fun i => Nat.casesOn i z f, by rw [prod_range_succ', hf, EE_cons_eq_mul_one_add]; rfl⟩
theorem alternatingPieriSum_zero (z) (s : (Fin N → ℕ) → ℂ) : AlternatingPieriSum z s 0 = s 0 := by
  rw [AlternatingPieriSum, if_pos an0, sum_eq_single_of_mem ∅ (mem_univ _) fun I _ n => by
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 n
    rw [if_neg fun h => by simpa [id1, hj] using h j, mul_zero], if_pos (show id1 ∅ ≤ 0 from fun j => by simp [id1])]
  simp
theorem Gen.br {z a} {s : (Fin N → ℕ) → ℂ} (h : Gen (LinearFactorProduct₂ (z ::ₘ a)) s) (c : a.card < N) : Gen (LinearFactorProduct₂ a) (AlternatingPieriSum z s) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt c)
  obtain ⟨f, hf⟩ := ex_f a N (by omega)
  let g : ℕ → ℂ := fun i => Nat.casesOn i z f
  have g1 := (Gen_sch_formula (N := N + 1) g).smul (s 0 / schurFunction (N := N + 1) g 0)
  have g2 := (Gen_sch_formula (N := N + 1) (Function.update g 0 0)).smul (s 0 / schurFunction (N := N + 1) g 0)
  simp only [prod_range_succ', Function.update_self, Function.update_of_ne (Nat.succ_ne_zero _), g, hf] at g1 g2
  rw [map_zero, zero_mul, add_zero, mul_one, ← Dz_sch_formula] at g2
  rw [h.uq ((EE_cons_eq_mul_one_add z a).symm ▸ g1) (div_mul_cancel₀ _ (schurFunction_zero _)).symm]
  convert g2 using 2 with ν
  simp only [AlternatingPieriSum, mul_ite, mul_zero, mul_sum, mul_left_comm]
  rfl

end GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions
