import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

namespace PadicSections
namespace V

section TableRingDomain

variable (K : Type*) [Field K] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)

def TableRingImageX : MulTableRing K m c := Ideal.Quotient.mk _ (MvPolynomial.X none)

def TableRingImageOmega (i : Fin (m + 1)) : MulTableRing K m c := Ideal.Quotient.mk _ (MvPolynomial.X (some i))

theorem mulTableMonomial_eq_pow_mul (a : ℕ) (i : Fin (m + 1)) :
    MulTableMonomial K m c (a, i) = TableRingImageX K m c ^ a * TableRingImageOmega K m c i := by
  unfold MulTableMonomial TableRingImageX TableRingImageOmega
  rw [map_mul, map_pow]

theorem algebraMap_mulTableRing_eq_mk_C (r : K) :
    algebraMap K (MulTableRing K m c) r = Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

theorem tableRingImageOmega_zero : TableRingImageOmega K m c 0 = 1 := by
  unfold TableRingImageOmega
  rw [← map_one (Ideal.Quotient.mk (MulTableRelations K m c)), Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem tableRingImageOmega_mul (i j : Fin (m + 1)) :
    TableRingImageOmega K m c i * TableRingImageOmega K m c j =
      ∑ k, Polynomial.aeval (TableRingImageX K m c) (c i j k) * TableRingImageOmega K m c k := by
  have h : MvPolynomial.X (some i) * MvPolynomial.X (some j) -
      ∑ k, (c i j k).eval₂ MvPolynomial.C (MvPolynomial.X none) * MvPolynomial.X (some k) ∈
        MulTableRelations K m c :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have h2 := Ideal.Quotient.eq.mpr h
  unfold TableRingImageOmega
  rw [← map_mul, h2, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 2

theorem aeval_mul_tableRingImageOmega_eq_sum (p : Polynomial K) (t : Fin (m + 1)) :
    Polynomial.aeval (TableRingImageX K m c) p * TableRingImageOmega K m c t =
      ∑ n ∈ p.support, p.coeff n • MulTableMonomial K m c (n, t) := by
  conv_lhs => rw [p.as_sum_support]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.aeval_monomial, mulTableMonomial_eq_pow_mul, Algebra.smul_def, mul_assoc]

theorem mulTableMonomial_mul_eq_sum_coeff_smul (a b : ℕ) (i j : Fin (m + 1)) :
    MulTableMonomial K m c (a, i) * MulTableMonomial K m c (b, j) =
      ∑ t, ∑ n ∈ (Polynomial.X ^ (a + b) * c i j t).support,
        (Polynomial.X ^ (a + b) * c i j t).coeff n • MulTableMonomial K m c (n, t) := by
  have hx : MulTableMonomial K m c (a, i) * MulTableMonomial K m c (b, j) =
      ∑ t, Polynomial.aeval (TableRingImageX K m c) (Polynomial.X ^ (a + b) * c i j t) * TableRingImageOmega K m c t := by
    rw [mulTableMonomial_eq_pow_mul, mulTableMonomial_eq_pow_mul,
      show TableRingImageX K m c ^ a * TableRingImageOmega K m c i * (TableRingImageX K m c ^ b * TableRingImageOmega K m c j) =
        TableRingImageX K m c ^ (a + b) * (TableRingImageOmega K m c i * TableRingImageOmega K m c j) by ring,
      tableRingImageOmega_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_X, mul_assoc]
  rw [hx]
  exact Finset.sum_congr rfl fun t _ => aeval_mul_tableRingImageOmega_eq_sum K m c _ t

theorem span_mulTableMonomial_eq_top_of_field : Submodule.span K (Set.range (MulTableMonomial K m c)) = ⊤ := by
  set M := Submodule.span K (Set.range (MulTableMonomial K m c)) with hM
  have hgen : ∀ a, MulTableMonomial K m c a ∈ M := fun a => Submodule.subset_span ⟨a, rfl⟩
  have hmulx : ∀ y ∈ M, y * TableRingImageX K m c ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨a, i⟩, rfl⟩ := hz
      rw [mulTableMonomial_eq_pow_mul, show TableRingImageX K m c ^ a * TableRingImageOmega K m c i * TableRingImageX K m c =
        TableRingImageX K m c ^ (a + 1) * TableRingImageOmega K m c i by ring, ← mulTableMonomial_eq_pow_mul]
      exact hgen _
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact M.add_mem hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact M.smul_mem r hy
  have hmulw : ∀ j, ∀ y ∈ M, y * TableRingImageOmega K m c j ∈ M := by
    intro j y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨a, i⟩, rfl⟩ := hz
      have : TableRingImageOmega K m c j = MulTableMonomial K m c (0, j) := by rw [mulTableMonomial_eq_pow_mul, pow_zero, one_mul]
      rw [this, mulTableMonomial_mul_eq_sum_coeff_smul]
      exact M.sum_mem fun t _ => M.sum_mem fun n _ => M.smul_mem _ (hgen _)
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact M.add_mem hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact M.smul_mem r hy
  have hall : ∀ P, Ideal.Quotient.mk (MulTableRelations K m c) P ∈ M := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      have : Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.C r) = r • MulTableMonomial K m c (0, 0) := by
        rw [mulTableMonomial_eq_pow_mul, pow_zero, one_mul, tableRingImageOmega_zero, Algebra.smul_def, mul_one, algebraMap_mulTableRing_eq_mk_C]
      rw [this]; exact M.smul_mem r (hgen _)
    | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      cases v with
      | none => exact hmulx _ hp
      | some j => exact hmulw j _ hp
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact hall P

def TableRingMonomialBasis (hli : LinearIndependent K (MulTableMonomial K m c)) :
    Module.Basis (ℕ × Fin (m + 1)) K (MulTableRing K m c) :=
  Module.Basis.mk hli (span_mulTableMonomial_eq_top_of_field K m c).ge

theorem tableRingMonomialBasis_apply (hli : LinearIndependent K (MulTableMonomial K m c)) (u : ℕ × Fin (m + 1)) :
    TableRingMonomialBasis K m c hli u = MulTableMonomial K m c u := Module.Basis.mk_apply _ _ _

theorem tableRingMonomialBasis_repr_mul (hli : LinearIndependent K (MulTableMonomial K m c)) (u v w : ℕ × Fin (m + 1)) :
    (TableRingMonomialBasis K m c hli).repr (MulTableMonomial K m c u * MulTableMonomial K m c v) w =
      (Polynomial.X ^ (u.1 + v.1) * c u.2 v.2 w.2).coeff w.1 := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  obtain ⟨n0, t0⟩ := w
  rw [mulTableMonomial_mul_eq_sum_coeff_smul]
  simp only [← tableRingMonomialBasis_apply K m c hli, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply,
    Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single t0 (fun t _ ht => Finset.sum_eq_zero fun n _ => if_neg fun h => ht h.2)
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hn : n0 ∈ (Polynomial.X ^ (a + b) * c i j t0).support
  · rw [Finset.sum_eq_single n0 (fun n _ hn' => if_neg fun h => hn' h.1) (fun h => absurd hn h),
      if_pos ⟨rfl, rfl⟩]
  · rw [Finset.sum_eq_zero fun n hn' => if_neg (by rintro ⟨rfl, -⟩; exact hn hn'),
      Polynomial.notMem_support_iff.mp hn]

theorem table_weight_injective (d : Fin (m + 1) → ℕ) (hd : ∀ i, d i % (m + 1) = (i : ℕ)) :
    Function.Injective (fun u : ℕ × Fin (m + 1) => u.1 * (m + 1) + d u.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only at h
  have h1 : (a * (m + 1) + d i) % (m + 1) = (i : ℕ) := by
    rw [add_comm, Nat.add_mul_mod_self_right, hd]
  have h2 : (b * (m + 1) + d j) % (m + 1) = (j : ℕ) := by
    rw [add_comm, Nat.add_mul_mod_self_right, hd]
  have hij : i = j := Fin.ext (by rw [← h1, ← h2, h])
  subst hij
  have h3 : a * (m + 1) = b * (m + 1) := Nat.add_right_cancel h
  rw [Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h3]

theorem weight_le_add_weight_of_coeff_ne_zero (d : Fin (m + 1) → ℕ)
    (hdeg : ∀ i j k, c i j k ≠ 0 → (m + 1) * (c i j k).natDegree + d k ≤ d i + d j)
    (u v w : ℕ × Fin (m + 1)) (h : (Polynomial.X ^ (u.1 + v.1) * c u.2 v.2 w.2).coeff w.1 ≠ 0) :
    w.1 * (m + 1) + d w.2 ≤ (u.1 * (m + 1) + d u.2) + (v.1 * (m + 1) + d v.2) := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  obtain ⟨n, t⟩ := w
  simp only at h ⊢
  rw [Polynomial.coeff_X_pow_mul'] at h
  split_ifs at h with hab
  · have hc : c i j t ≠ 0 := fun h0 => h (by rw [h0, Polynomial.coeff_zero])
    have hle : n - (a + b) ≤ (c i j t).natDegree := Polynomial.le_natDegree_of_ne_zero h
    have h5 : (c i j t).natDegree * (m + 1) + d t ≤ d i + d j := by
      rw [mul_comm]; exact hdeg i j t hc
    have h3 : (n - (a + b)) * (m + 1) ≤ (c i j t).natDegree * (m + 1) := Nat.mul_le_mul_right _ hle
    have h4 : n * (m + 1) = a * (m + 1) + b * (m + 1) + (n - (a + b)) * (m + 1) := by
      rw [← add_mul, ← add_mul, Nat.add_sub_cancel' hab]
    rw [h4]
    linarith
  · exact absurd rfl h

theorem table_mul_leading_term (d : Fin (m + 1) → ℕ) (a b : ℕ) (i j : Fin (m + 1))
    (h : (m + 1) * (c i j (i + j)).natDegree + d (i + j) = d i + d j) :
    (Polynomial.X ^ (a + b) * c i j (i + j)).coeff (a + b + (c i j (i + j)).natDegree) =
        (c i j (i + j)).leadingCoeff ∧
      (a + b + (c i j (i + j)).natDegree) * (m + 1) + d (i + j) =
        (a * (m + 1) + d i) + (b * (m + 1) + d j) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rfl
  · have h' : (c i j (i + j)).natDegree * (m + 1) + d (i + j) = d i + d j := by
      rw [mul_comm]; exact h
    rw [add_mul, add_mul]
    linarith

theorem eq_sum_tableRingMonomialBasis_repr_smul (hli : LinearIndependent K (MulTableMonomial K m c)) (f : MulTableRing K m c) :
    f = ∑ u ∈ ((TableRingMonomialBasis K m c hli).repr f).support,
      (TableRingMonomialBasis K m c hli).repr f u • MulTableMonomial K m c u := by
  conv_lhs => rw [← (TableRingMonomialBasis K m c hli).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [tableRingMonomialBasis_apply]

theorem tableRing_isDomain_of_linearIndependent (d : Fin (m + 1) → ℕ) (hD : MulTableDegreeCondition m d c)
    (hli : LinearIndependent K (MulTableMonomial K m c)) : IsDomain (MulTableRing K m c) := by
  obtain ⟨_, hd, hdeg, htop⟩ := hD
  have hinj := table_weight_injective m d hd
  have : Nontrivial (MulTableRing K m c) := nontrivial_of_ne _ _ (hli.ne_zero (0, 0))
  have : NoZeroDivisors (MulTableRing K m c) := by
    constructor
    intro f g hfg
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hf, hg⟩ := hne
    set B := TableRingMonomialBasis K m c hli with hB
    have sf : (B.repr f).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hf (B.repr.map_eq_zero_iff.mp h)
    have sg : (B.repr g).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr fun h => hg (B.repr.map_eq_zero_iff.mp h)
    obtain ⟨u0, hu0, hmu⟩ := Finset.exists_max_image _ (fun u : ℕ × Fin (m + 1) => u.1 * (m + 1) + d u.2) sf
    obtain ⟨v0, hv0, hmv⟩ := Finset.exists_max_image _ (fun u : ℕ × Fin (m + 1) => u.1 * (m + 1) + d u.2) sg
    obtain ⟨htc, htd⟩ := table_mul_leading_term K m c d u0.1 v0.1 u0.2 v0.2 (htop u0.2 v0.2).2
    set w0 : ℕ × Fin (m + 1) := (u0.1 + v0.1 + (c u0.2 v0.2 (u0.2 + v0.2)).natDegree, u0.2 + v0.2)
      with hw0
    have hfg' : f * g = ∑ u ∈ (B.repr f).support, ∑ v ∈ (B.repr g).support,
        (B.repr f u * B.repr g v) • (MulTableMonomial K m c u * MulTableMonomial K m c v) := by
      conv_lhs => rw [eq_sum_tableRingMonomialBasis_repr_smul K m c hli f, eq_sum_tableRingMonomialBasis_repr_smul K m c hli g]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [smul_mul_smul_comm]
    have hval : B.repr (f * g) w0 = ∑ u ∈ (B.repr f).support, ∑ v ∈ (B.repr g).support,
        B.repr f u * B.repr g v * (Polynomial.X ^ (u.1 + v.1) * c u.2 v.2 w0.2).coeff w0.1 := by
      rw [hfg']
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        hB, tableRingMonomialBasis_repr_mul]
    have hkey : ∀ u ∈ (B.repr f).support, ∀ v ∈ (B.repr g).support,
        (Polynomial.X ^ (u.1 + v.1) * c u.2 v.2 w0.2).coeff w0.1 ≠ 0 → u = u0 ∧ v = v0 := by
      intro u hu v hv hne
      have hle : (u0.1 + v0.1 + (c u0.2 v0.2 (u0.2 + v0.2)).natDegree) * (m + 1) + d (u0.2 + v0.2) ≤
          (u.1 * (m + 1) + d u.2) + (v.1 * (m + 1) + d v.2) := weight_le_add_weight_of_coeff_ne_zero K m c d hdeg u v w0 hne
      have h1 := hmu u hu
      have h2 := hmv v hv
      exact ⟨hinj (le_antisymm h1 (by linarith)), hinj (le_antisymm h2 (by linarith))⟩
    rw [Finset.sum_eq_single u0 (fun u hu hne => Finset.sum_eq_zero fun v hv => by
        by_cases h0 : (Polynomial.X ^ (u.1 + v.1) * c u.2 v.2 w0.2).coeff w0.1 = 0
        · rw [h0, mul_zero]
        · exact absurd (hkey u hu v hv h0).1 hne)
      (fun h => absurd hu0 h)] at hval
    rw [Finset.sum_eq_single v0 (fun v hv hne => by
        by_cases h0 : (Polynomial.X ^ (u0.1 + v.1) * c u0.2 v.2 w0.2).coeff w0.1 = 0
        · rw [h0, mul_zero]
        · exact absurd (hkey u0 hu0 v hv h0).2 hne)
      (fun h => absurd hv0 h)] at hval
    rw [hfg, map_zero, Finsupp.zero_apply] at hval
    have ha := Finsupp.mem_support_iff.mp hu0
    have hb := Finsupp.mem_support_iff.mp hv0
    have hc : (Polynomial.X ^ (u0.1 + v0.1) * c u0.2 v0.2 w0.2).coeff w0.1 ≠ 0 := by
      simp only [hw0]; rw [htc]; exact (htop u0.2 v0.2).1.ne_zero
    exact mul_ne_zero (mul_ne_zero ha hb) hc hval.symm
  exact NoZeroDivisors.to_isDomain (MulTableRing K m c)

end TableRingDomain

theorem tableRingIsDomain_holds₂ : TableRingIsDomain := fun K _ m d c hD hli => tableRing_isDomain_of_linearIndependent K m c d hD hli

theorem tableRingIsDomain_holds : TableRingIsDomain.{0} := tableRingIsDomain_holds₂

end V
end PadicSections
