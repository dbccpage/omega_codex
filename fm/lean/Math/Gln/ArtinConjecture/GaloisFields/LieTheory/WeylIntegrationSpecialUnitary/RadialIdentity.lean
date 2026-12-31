import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.LaurentPolynomials
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.CasimirPowerSums
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AddMonoidAlgebra
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

def TorusCoordinatePower (i : Fin N) (z : ℤ) : LL N := mo (Pi.single i z)

theorem laurentMonomial_mul_laurentMonomial₂ (v w : Fin N → ℤ) : mo v * mo w = mo (v + w) := by simp [mo, single_mul_single]
theorem laurentMonomial_zero₅ : mo (0 : Fin N → ℤ) = 1 := rfl
theorem Tp_mul_Tp_eq_add (i : Fin N) (a b : ℤ) : TorusCoordinatePower i a * TorusCoordinatePower i b = TorusCoordinatePower i (a + b) := by
  simp only [TorusCoordinatePower, laurentMonomial_mul_laurentMonomial₂, Pi.single_add]
theorem Tp_zero_eq_one (i : Fin N) : TorusCoordinatePower i 0 = 1 := by simp [TorusCoordinatePower, laurentMonomial_zero₅]

theorem Bv_eq_two_mul_sum_sub (v w : Fin N → ℤ) : DifferenceBilinearForm v w = 2 * (N * ∑ a, v a * w a - (∑ a, v a) * (∑ a, w a)) := by
  have h1 : ∀ i j, (v i - v j) * (w i - w j) = v i * w i - v i * w j - v j * w i + v j * w j := by intros; ring
  have h2 : ∑ i : Fin N, ∑ j : Fin N, v i * w j = (∑ a, v a) * (∑ a, w a) := by rw [Finset.sum_mul_sum]
  have h3 : ∑ i : Fin N, ∑ j : Fin N, v j * w i = (∑ a, v a) * (∑ a, w a) := by
    rw [Finset.sum_comm]; exact h2
  simp only [DifferenceBilinearForm, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, h2, h3]
  rw [← Finset.mul_sum]; ring

theorem Qv_eq_two_mul_sum_sq_sub_sq_sum (v : Fin N → ℤ) : DifferenceQuadraticForm v = 2 * (N * ∑ a, v a ^ 2 - (∑ a, v a) ^ 2) := by
  have : DifferenceQuadraticForm v = DifferenceBilinearForm v v := by simp only [DifferenceQuadraticForm, DifferenceBilinearForm, sq]
  rw [this, Bv_eq_two_mul_sum_sub]; simp only [sq]

theorem Bv_single_single (i j : Fin N) (k l : ℤ) :
    DifferenceBilinearForm (Pi.single i k) (Pi.single j l) = 2 * k * l * (N * (if i = j then 1 else 0) - 1) := by
  rw [Bv_eq_two_mul_sum_sub]
  have hs : ∀ (i : Fin N) (k : ℤ), ∑ a, (Pi.single i k : Fin N → ℤ) a = k := fun i k => by
    simp [Pi.single_apply]
  by_cases h : i = j
  · subst h
    have : ∑ a, (Pi.single i k : Fin N → ℤ) a * (Pi.single i l : Fin N → ℤ) a = k * l := by
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [this, hs, hs]; simp; ring
  · have : ∑ a, (Pi.single i k : Fin N → ℤ) a * (Pi.single j l : Fin N → ℤ) a = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = i
      · subst ha; simp [h]
      · simp [ha]
    rw [this, hs, hs]; simp [h]; ring

theorem Bop_sum_left {ι : Type} (s : Finset ι) (f : ι → LL N) (g : LL N) :
    PolarizedDiagonalOperator (∑ i ∈ s, f i) g = ∑ i ∈ s, PolarizedDiagonalOperator (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bop_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Bop_add_left, ih]
theorem Bop_sum_right {ι : Type} (s : Finset ι) (f : LL N) (g : ι → LL N) :
    PolarizedDiagonalOperator f (∑ i ∈ s, g i) = ∑ i ∈ s, PolarizedDiagonalOperator f (g i) := by
  rw [Bop_comm, Bop_sum_left]; simp only [Bop_comm f]
theorem polarizedDiagonalOperator_monomial (v w : Fin N → ℤ) : PolarizedDiagonalOperator (mo v) (mo w) = (DifferenceBilinearForm v w : ℂ) • mo (v + w) := by
  simp [mo, Bop_single, smul_single']
theorem Bop_smul_left (c : ℂ) (f g : LL N) : PolarizedDiagonalOperator (c • f) g = c • PolarizedDiagonalOperator f g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [Bop_zero_left]
  | add f f' hf hf' => rw [smul_add, Bop_add_left, Bop_add_left, hf, hf', smul_add]
  | single v a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [Bop_zero_right]
    | add g g' hg hg' => rw [Bop_add_right, Bop_add_right, hg, hg', smul_add]
    | single w b => rw [smul_single', Bop_single, Bop_single, smul_single']; congr 1; ring

theorem polarizedDiagonalOperator_powerSum (k l : ℤ) : PolarizedDiagonalOperator (pk (N := N) k) (pk l) = ((2 * k * l : ℤ) : ℂ) • ((N : ℂ) • pk (k + l) - pk k * pk l) := by
  simp only [pk, Bop_sum_left, Bop_sum_right, polarizedDiagonalOperator_monomial, Bv_single_single, Finset.sum_mul_sum, laurentMonomial_mul_laurentMonomial₂]
  have e1 : ∀ x x1 : Fin N, ((2 * k * l * ((N * if x1 = x then 1 else 0) - 1) : ℤ) : ℂ) • mo (Pi.single x1 k + Pi.single x l) =
      ((2 * k * l : ℤ) : ℂ) • ((if x1 = x then (N : ℂ) • mo (Pi.single x (k + l)) else 0) -
        mo (Pi.single x1 k + Pi.single x l)) := by
    intro x x1
    by_cases h : x1 = x
    · subst h; simp only [if_true, Pi.single_add]; push_cast; rw [smul_sub, smul_smul, ← sub_smul]; congr 1; ring
    · simp only [h, if_false]; push_cast; simp
  simp only [e1, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    if_true, smul_sub]
  congr 1
  rw [Finset.sum_comm]

theorem Dop_sum {ι : Type} (s : Finset ι) (f : ι → LL N) : QuadraticDiagonalOperator (∑ i ∈ s, f i) = ∑ i ∈ s, QuadraticDiagonalOperator (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dop_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Dop_add, ih]
theorem quadraticDiagonalOperator_monomial (v : Fin N → ℤ) : QuadraticDiagonalOperator (mo v) = (DifferenceQuadraticForm v : ℂ) • mo v := by simp [mo, Dop_single, smul_single']
theorem Dop_smul (c : ℂ) (f : LL N) : QuadraticDiagonalOperator (c • f) = c • QuadraticDiagonalOperator f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [Dop_zero]
  | add f f' hf hf' => rw [smul_add, Dop_add, Dop_add, hf, hf', smul_add]
  | single v a => rw [smul_single', Dop_single, Dop_single, smul_single']; congr 1; ring

theorem quadraticDiagonalOperator_powerSum (k : ℤ) : QuadraticDiagonalOperator (pk (N := N) k) = ((2 * k ^ 2 * (N - 1) : ℤ) : ℂ) • pk k := by
  simp only [pk, Dop_sum, quadraticDiagonalOperator_monomial, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2; rw [Qv_eq_two_mul_sum_sq_sub_sq_sum]
  have h1 : ∑ a, (Pi.single i k : Fin N → ℤ) a ^ 2 = k ^ 2 := by
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h2 : ∑ a, (Pi.single i k : Fin N → ℤ) a = k := by simp [Pi.single_apply]
  rw [h1, h2]; ring

theorem Bop_T (j : Fin N) (k : ℤ) :
    PolarizedDiagonalOperator (TorusCoordinatePower j 1) (pk k) = ((2 * k * N : ℤ) : ℂ) • TorusCoordinatePower j (1 + k) - ((2 * k : ℤ) : ℂ) • (TorusCoordinatePower j 1 * pk k) := by
  simp only [TorusCoordinatePower, pk, Bop_sum_right, polarizedDiagonalOperator_monomial, Bv_single_single, Finset.mul_sum, laurentMonomial_mul_laurentMonomial₂, Finset.smul_sum]
  have e1 : ∀ x : Fin N, ((2 * 1 * k * ((N * if j = x then 1 else 0) - 1) : ℤ) : ℂ) • mo (Pi.single j 1 + Pi.single x k) =
      (if j = x then ((2 * k * N : ℤ) : ℂ) • mo (Pi.single j (1 + k)) else 0) -
        ((2 * k : ℤ) : ℂ) • mo (Pi.single j 1 + Pi.single x k) := by
    intro x
    by_cases h : j = x
    · subst h; simp only [if_true, Pi.single_add]; push_cast; rw [← sub_smul]; congr 1; ring
    · simp only [h, if_false]; push_cast; simp
  simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

def hk (k : ℤ) (i j : Fin N) : LL N :=
  if 0 ≤ k then ∑ a ∈ Finset.range (k.toNat + 1), TorusCoordinatePower j a * TorusCoordinatePower i (k - a)
  else -∑ a ∈ Finset.range (k.natAbs - 1), TorusCoordinatePower j (-((a : ℤ) + 1)) * TorusCoordinatePower i (-((k.natAbs : ℤ) - 1 - a))

theorem sub_mul_geometric_sum_telescope (k : ℤ) (i j : Fin N) : (TorusCoordinatePower j 1 - TorusCoordinatePower i 1) * hk k i j = TorusCoordinatePower j (k + 1) - TorusCoordinatePower i (k + 1) := by
  unfold hk; split_ifs with h
  · set K := k.toNat
    have hK : (K : ℤ) = k := Int.toNat_of_nonneg h
    rw [Finset.mul_sum]
    have : ∀ a ∈ Finset.range (K + 1), (TorusCoordinatePower j 1 - TorusCoordinatePower i 1) * (TorusCoordinatePower j a * TorusCoordinatePower i (k - a)) =
        (fun a : ℕ => TorusCoordinatePower j a * TorusCoordinatePower i (k + 1 - a)) (a + 1) - (fun a : ℕ => TorusCoordinatePower j a * TorusCoordinatePower i (k + 1 - a)) a := by
      intro a _
      simp only [sub_mul, mul_assoc]
      rw [← mul_assoc (TorusCoordinatePower j 1), Tp_mul_Tp_eq_add, mul_comm (TorusCoordinatePower i 1), mul_assoc, Tp_mul_Tp_eq_add]
      push_cast; congr 2 <;> ring_nf
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun a : ℕ => TorusCoordinatePower j a * TorusCoordinatePower i (k + 1 - a)) (K + 1)]
    simp only [Nat.cast_add, Nat.cast_one, hK, Nat.cast_zero, sub_zero, Tp_zero_eq_one, mul_one, one_mul]
    ring_nf; rw [Tp_zero_eq_one, mul_one]
  · set m := k.natAbs
    have hm : (m : ℤ) = -k := by omega
    have hm1 : 1 ≤ m := by omega
    rw [mul_neg, Finset.mul_sum]
    have : ∀ a ∈ Finset.range (m - 1), (TorusCoordinatePower j 1 - TorusCoordinatePower i 1) * (TorusCoordinatePower j (-((a : ℤ) + 1)) * TorusCoordinatePower i (-((m : ℤ) - 1 - a))) =
        (fun a : ℕ => TorusCoordinatePower j (-(a : ℤ)) * TorusCoordinatePower i (-((m : ℤ) - 1 - a))) a -
          (fun a : ℕ => TorusCoordinatePower j (-(a : ℤ)) * TorusCoordinatePower i (-((m : ℤ) - 1 - a))) (a + 1) := by
      intro a _
      simp only [sub_mul, mul_assoc]
      rw [← mul_assoc (TorusCoordinatePower j 1), Tp_mul_Tp_eq_add, mul_comm (TorusCoordinatePower i 1), mul_assoc, Tp_mul_Tp_eq_add]
      push_cast; congr 2 <;> ring_nf
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub' (fun a : ℕ => TorusCoordinatePower j (-(a : ℤ)) * TorusCoordinatePower i (-((m : ℤ) - 1 - a))) (m - 1)]
    simp only [Nat.cast_zero, neg_zero, Tp_zero_eq_one, one_mul, Nat.cast_sub hm1, Nat.cast_one]
    rw [show -((m : ℤ) - 1 - ((m : ℤ) - 1)) = 0 by ring, Tp_zero_eq_one, mul_one]
    rw [hm]; ring_nf

theorem Bop_one (g : LL N) : PolarizedDiagonalOperator 1 g = 0 := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => exact Bop_zero_right _
  | add g g' hg hg' => rw [Bop_add_right, hg, hg', add_zero]
  | single w b =>
    rw [show (1 : LL N) = single 0 1 from rfl, Bop_single]
    simp [DifferenceBilinearForm]

theorem Bop_prod {ι : Type} (s : Finset ι) (f c : ι → LL N) (h : LL N) (hf : ∀ i ∈ s, PolarizedDiagonalOperator (f i) h = f i * c i) :
    PolarizedDiagonalOperator (∏ i ∈ s, f i) h = (∏ i ∈ s, f i) * ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bop_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Bop_mul_left, hf a (Finset.mem_insert_self a s),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    ring

def LaurentVandermonde (N : ℕ) : LL N := ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (TorusCoordinatePower j 1 - TorusCoordinatePower i 1)

theorem radial (k : ℤ) : PolarizedDiagonalOperator (LaurentVandermonde N) (pk k) =
    LaurentVandermonde N * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (((2 * k * N : ℤ) : ℂ) • hk k i j - ((2 * k : ℤ) : ℂ) • pk k) := by
  unfold LaurentVandermonde
  refine Bop_prod _ _ _ _ fun i _ => Bop_prod _ _ _ _ fun j _ => ?_
  have hsub : ∀ a b h : LL N, PolarizedDiagonalOperator (a - b) h = PolarizedDiagonalOperator a h - PolarizedDiagonalOperator b h := fun a b h => by
    rw [sub_eq_add_neg, Bop_add_left, ← neg_one_smul ℂ b, Bop_smul_left]; simp [sub_eq_add_neg]
  rw [hsub, Bop_T, Bop_T, mul_sub, mul_smul_comm, mul_smul_comm, sub_mul_geometric_sum_telescope, add_comm (1 : ℤ) k]
  simp only [smul_sub, sub_mul]
  abel

theorem sym_pairs (F : Fin N → Fin N → LL N) (hF : ∀ i j, F i j = F j i) :
    (2 : ℂ) • ∑ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ i, ∑ j, F i j - ∑ i, F i i := by
  have h1 : ∀ i, ∑ j, F i j = ∑ j ∈ Finset.Iio i, F i j + F i i + ∑ j ∈ Finset.Ioi i, F i j := fun i => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j => ¬ j < i) (fun j => j = i)]
    have e1 : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    have e2 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => j = i) = {i} := by
      ext j; simp; intro h; omega
    have e3 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => ¬ j = i) = Finset.Ioi i := by
      ext j; simp; omega
    rw [e1, e2, e3, Finset.sum_singleton]; abel
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, F i j = ∑ i, ∑ j ∈ Finset.Ioi i, F i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_ <;> intro p hp <;>
      simp_all [hF]
  simp only [h1, Finset.sum_add_distrib, h2]
  rw [two_smul]; abel

theorem laurentPowerSum_zero : pk (N := N) 0 = (N : ℂ) • 1 := by
  simp only [pk, Pi.single_zero, laurentMonomial_zero₅, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_smul_eq_nsmul]

theorem radialKernel_symm (k : ℤ) (i j : Fin N) : hk k i j = hk k j i := by
  unfold hk; split_ifs with h
  · have hK : (k.toNat : ℤ) = k := Int.toNat_of_nonneg h
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [mul_comm]; congr 2
    · push_cast [Nat.cast_sub (by omega : a ≤ k.toNat + 1 - 1)]; omega
    · push_cast [Nat.cast_sub (by omega : a ≤ k.toNat + 1 - 1)]; omega
  · have habs : |k| = -k := abs_of_neg (by omega)
    have hm : ((k.natAbs : ℕ) : ℤ) = -k := by omega
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    rw [mul_comm]; congr 2
    · push_cast [Nat.cast_sub (by omega : a ≤ k.natAbs - 1 - 1), Nat.cast_sub (by omega : 1 ≤ k.natAbs - 1)]; omega
    · push_cast [Nat.cast_sub (by omega : a ≤ k.natAbs - 1 - 1), Nat.cast_sub (by omega : 1 ≤ k.natAbs - 1)]; omega

theorem hk_apply_diag (k : ℤ) (i : Fin N) :
    hk k i i = if 0 ≤ k then ((k.toNat + 1 : ℕ) : ℂ) • TorusCoordinatePower i k else -(((k.natAbs - 1 : ℕ) : ℂ) • TorusCoordinatePower i k) := by
  unfold hk; split_ifs with h
  · rw [Finset.sum_congr rfl fun a _ => by rw [Tp_mul_Tp_eq_add, show (a : ℤ) + (k - a) = k by ring]]
    rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  · rw [Finset.sum_congr rfl fun a _ => by rw [Tp_mul_Tp_eq_add, show -((a : ℤ) + 1) + -((k.natAbs : ℤ) - 1 - a) = k by omega]]
    rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

def Sk (k : ℤ) : LL N := ∑ a ∈ Finset.range (k.natAbs - 1), pk (idx k (a + 1)) * pk (idx k (k.natAbs - 1 - a))

theorem sum_TT (a b : ℤ) : ∑ i : Fin N, ∑ j : Fin N, TorusCoordinatePower j a * TorusCoordinatePower i b = pk a * pk b := by
  rw [Finset.sum_comm, pk, pk, Finset.sum_mul_sum]; rfl

theorem sum_hk_eq_sum_powerSum_mul (k : ℤ) : ∑ i : Fin N, ∑ j : Fin N, hk k i j =
    if 0 ≤ k then ∑ a ∈ Finset.range (k.toNat + 1), pk a * pk (k - a)
    else -∑ a ∈ Finset.range (k.natAbs - 1), pk (-((a : ℤ) + 1)) * pk (-((k.natAbs : ℤ) - 1 - a)) := by
  by_cases h : 0 ≤ k
  · simp only [hk, if_pos h]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => sum_TT _ _
  · simp only [hk, if_neg h, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun a _ => sum_TT _ _

theorem radial2 (k : ℤ) :
    (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (((2 * k * N : ℤ) : ℂ) • hk k i j - ((2 * k : ℤ) : ℂ) • pk k) =
      ((2 * k.natAbs * N : ℕ) : ℂ) • (((N : ℂ) - k.natAbs) • pk k + Sk k) := by
  have e0 : ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (((2 * k * N : ℤ) : ℂ) • hk k i j - ((2 * k : ℤ) : ℂ) • pk k) =
      ((2 * k * N : ℤ) : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, hk k i j -
        ((2 * k : ℤ) : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, pk (N := N) k := by
    simp only [Finset.sum_sub_distrib, Finset.smul_sum]
  have e1 := sym_pairs (N := N) (hk k) (radialKernel_symm k)
  have e2 := sym_pairs (N := N) (fun _ _ => pk k) (fun _ _ => rfl)
  rw [e0, smul_sub, smul_comm (2 : ℂ) ((2 * k * N : ℤ) : ℂ), smul_comm (2 : ℂ) ((2 * k : ℤ) : ℂ), e1, e2, sum_hk_eq_sum_powerSum_mul]
  simp only [hk_apply_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · have hneg : ¬ 0 ≤ k := by omega
    simp only [if_neg hneg, Finset.sum_neg_distrib, ← Finset.smul_sum]
    have hS : ∑ a ∈ Finset.range (k.natAbs - 1), pk (N := N) (-((a : ℤ) + 1)) * pk (-((k.natAbs : ℤ) - 1 - a)) = Sk k := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.1 ha
      simp only [idx, if_neg hneg]; congr 2; push_cast [Nat.cast_sub (show a ≤ k.natAbs - 1 by omega),
        Nat.cast_sub (show 1 ≤ k.natAbs by omega)]; ring
    rw [hS, show ∑ i : Fin N, TorusCoordinatePower i k = pk k from rfl]
    have hm : ((k.natAbs : ℕ) : ℂ) = -k := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hk0]; push_cast; ring
    rw [Nat.cast_sub (show 1 ≤ k.natAbs by omega)]
    push_cast; rw [hm]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, sub_smul, add_smul, neg_smul]
    module
  · simp
  · have hpos : 0 ≤ k := le_of_lt hk0
    simp only [if_pos hpos, ← Finset.smul_sum]
    set K := k.toNat with hKdef
    have hK : (K : ℤ) = k := Int.toNat_of_nonneg hpos
    have hKm : k.natAbs = K := by omega
    have hK1 : 1 ≤ K := by omega
    rw [hKm, Finset.sum_range_succ', show K = (K - 1) + 1 by omega, Finset.sum_range_succ]
    have hS : ∑ a ∈ Finset.range (K - 1), pk (N := N) (((a + 1 : ℕ) : ℤ)) * pk (k - ((a + 1 : ℕ) : ℤ)) = Sk k := by
      rw [Sk, hKm]; refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.1 ha
      simp only [idx, if_pos hpos]; congr 2; push_cast [Nat.cast_sub (show a ≤ K - 1 by omega), Nat.cast_sub hK1]
      rw [hK]; ring
    rw [show K - 1 + 1 = K by omega, hS, show ((K : ℕ) : ℤ) = k from hK, sub_self, laurentPowerSum_zero,
      show k - ((0 : ℕ) : ℤ) = k by simp, show ((0:ℕ):ℤ) = 0 from rfl, laurentPowerSum_zero,
      show ∑ i : Fin N, TorusCoordinatePower i k = pk k from rfl]
    have hm : ((K : ℕ) : ℂ) = k := by exact_mod_cast hK
    push_cast; rw [hm]
    simp only [smul_sub, smul_add, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ, sub_smul, add_smul, mul_one, one_mul,
      smul_mul_assoc, mul_smul_comm]
    module
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
