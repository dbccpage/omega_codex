import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.VirtualRepresentations.OpenNormalKernel
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.EigenvaluesOfPowers
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.UnitRootSlopeBounds
open HE HR VirtualRepresentationBasic OpenNormalKernel ProductFormulaTraceTheory.InductionInGroup
section
variable {F : Type} [Field F]
theorem multisetPolynomial_inj_of_zero_notMem {A B : Multiset F} (hA : 0 ∉ A) (hB : 0 ∉ B) (h : pp A = pp B) : A = B := by
  have c : ∀ A : Multiset F, 0 ∉ A → (A.map fun a => X - C a).prod.coeff 0 ≠ 0 := fun A h => by simpa [coeff_zero_multiset_prod] using h
  simpa using congrArg roots (rev_inj (c A hA) (c B hB) (by rwa [reverse_prod_X_sub_C_eq_pp, reverse_prod_X_sub_C_eq_pp]))
def rt (m : ℕ) (B : Multiset F) : Multiset F := B.bind (nthRoots m)
theorem mem_nthRootsMultiset_iff_pow_mem {m : ℕ} (hm : m ≠ 0) {B : Multiset F} {a : F} : a ∈ rt m B ↔ a ^ m ∈ B := by simp [rt, mem_nthRoots (Nat.pos_of_ne_zero hm)]
variable [IsAlgClosed F]
theorem pp_nthRoots {m : ℕ} (hm : m ≠ 0) (b : F) : pp (nthRoots m b) = 1 - C b * X ^ m := by
  rw [← reverse_prod_X_sub_C_eq_pp, nthRoots, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C b hm), sub_eq_add_neg, ← C_neg, reverse_add_C, natDegree_X_pow,
    ← one_mul (X ^ m), reverse_mul_X_pow, ← C_1, reverse_C]
  simp [sub_eq_add_neg]
theorem multisetPolynomial_nthRoots_eq_expand {m : ℕ} (hm : m ≠ 0) (B : Multiset F) : pp (rt m B) = expand F m (pp B) := by
  induction B using Multiset.induction_on with
  | empty => simp [rt, pp]
  | cons a s ih => rw [rt, Multiset.cons_bind, multisetPolynomial_add₂, ← rt, ih, pp_nthRoots hm]; simp [pp]
theorem rev_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) F) : M.charpolyRev = pp M.charpoly.roots := by
  rw [← reverse_prod_X_sub_C_eq_pp, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic M.charpoly_monic, reverse_charpoly]
theorem tw_ex (c : F) (m : ℕ) (B : Multiset F) : aeval (C c * X) (expand F m (pp B)) = expand F m (pp (B.map (c ^ m * ·))) := by
  simp [pp, map_multiset_prod, mul_pow, mul_assoc, mul_left_comm]
theorem map_sum_nthRootsMultiset_eq_map_mul (j : Qb →+* F) {ι : Type} [Fintype ι] {m : ι → ℕ} (hm : ∀ i, m i ≠ 0) {A : Multiset F} {B : ι → Multiset F} (hA : 0 ∉ A) (hB : ∀ i, 0 ∉ B i)
    (h : pp A = ∏ i, expand F (m i) (pp (B i))) {c : F} (hc : c ≠ 0) {B' : ι → Multiset Qb} (h' : ∀ i, (B' i).map j = (B i).map (c ^ m i * ·)) :
    (∑ i, rt (m i) (B' i)).map j = A.map (c * ·) := by
  refine multisetPolynomial_inj_of_zero_notMem ?_ (by simpa [hc] using hA) ?_
  · simp only [Multiset.mem_map, map_eq_zero, exists_eq_right, Multiset.mem_sum, mem_nthRootsMultiset_iff_pow_mem (hm _), zero_pow (hm _)]
    rintro ⟨i, -, hi⟩
    simpa [h', hc, hB] using Multiset.mem_map_of_mem j hi
  · rw [← aeval_C_mul_X_pp, h, ← multisetPolynomial_map, multisetPolynomial_sum, Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [multisetPolynomial_nthRoots_eq_expand (hm i), map_expand, multisetPolynomial_map, h', tw_ex]
end
variable (PP : ValuationSubring Qb) (p : ℕ)
def un (c : ℕ) (A : Multiset Qb) := (A.filter fun a => PP.valuation a = 1).map (reduceModPrimePow₃ PP p c)
theorem unitPart_add (c : ℕ) (A B : Multiset Qb) : un PP p c (A + B) = un PP p c A + un PP p c B := by simp [un]
theorem unitPart_sum (c : ℕ) {ι : Type} (s : Finset ι) (A : ι → Multiset Qb) : un PP p c (∑ i ∈ s, A i) = ∑ i ∈ s, un PP p c (A i) :=
  map_sum (⟨⟨un PP p c, rfl⟩, unitPart_add PP p c⟩ : _ →+ _) _ _
theorem pp_un_rt_eq_expand (c : ℕ) {m : ℕ} (hm : m ≠ 0) (B : Multiset Qb) : pp (un PP p c (rt m B)) = expand _ m (pp (un PP p c B)) := by
  induction B using Multiset.induction_on with
  | empty => simp [rt, pp, un]
  | cons b s ih =>
    rw [rt, Multiset.cons_bind, unitPart_add, multisetPolynomial_add₂, ← rt, ih, ← Multiset.singleton_add, unitPart_add, multisetPolynomial_add₂, map_mul]
    congr 1
    have h1 : ∀ a ∈ nthRoots m b, PP.valuation a = 1 ↔ PP.valuation b = 1 := fun a ha => by
      rw [← (mem_nthRoots (Nat.pos_of_ne_zero hm)).1 ha, FrobeniusPowerCharpolyReduction.val_pow_eq_one PP (Nat.pos_of_ne_zero hm)]
    by_cases h : PP.valuation b = 1
    · obtain ⟨L, hL⟩ := MatrixPowerEigenvalues.exists_multiset_map_eq_of_forall_exists PP.subtype (nthRoots m b) fun a ha => ⟨⟨a, (PP.valuation_le_one_iff a).1 ((h1 a ha).2 h).le⟩, rfl⟩
      lift b to PP using (PP.valuation_le_one_iff b).1 h.le
      have : pp L = 1 - C b * X ^ m := Polynomial.map_injective _ PP.subtype_injective (by rw [multisetPolynomial_map, hL, pp_nthRoots hm]; simp)
      have := congrArg (Polynomial.map (Ideal.Quotient.mk (Ideal.span {(p : PP) ^ c}))) this
      rw [multisetPolynomial_map] at this
      rw [un, un, Multiset.filter_eq_self.2 fun a ha => (h1 a ha).2 h, ← hL, Multiset.filter_eq_self.2 (by simpa using h)]
      simpa [reduceModPrimePow₃, pp] using this
    · rw [un, un, Multiset.filter_eq_nil.2 fun a ha => mt (h1 a ha).1 h, Multiset.filter_eq_nil.2 (by simpa using h)]; simp [pp]
theorem isUnit_of_mem_unitPart (c : ℕ) (A : Multiset Qb) : ∀ a ∈ un PP p c A, IsUnit a := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  have h := (Multiset.mem_filter.1 hb).2
  lift b to PP using (PP.valuation_le_one_iff b).1 h.le
  rw [reduceModPrimePow₃, dif_pos b.2]
  exact ((PP.valuation_eq_one_iff b).2 h).map _
def Bd (Ne d : ℕ) (a : Qb) : Prop := PP.valuation a ≠ 1 → PP.valuation (a ^ Ne) ≤ PP.valuation ((p : Qb) ^ d) ∨ PP.valuation ((a ^ Ne)⁻¹) ≤ PP.valuation ((p : Qb) ^ d)
variable {PP p}
theorem Bd.mul {Ne d : ℕ} {a : Qb} (h : Bd PP p Ne d a) (k : ℕ) : Bd PP p (Ne * k) (d * k) a := fun ha => by
  simpa only [← pow_mul, mul_comm k] using FrobeniusPowerCharpolyReduction.bound_pow PP p (k := k) (h ha)
theorem Bd.dvd {Ne Ne' d : ℕ} {a : Qb} (h : Bd PP p Ne d a) (h1 : Ne ∣ Ne') (h2 : 1 ≤ Ne') : Bd PP p Ne' d a := fun ha => by
  obtain ⟨k, rfl⟩ := h1
  have : PP.valuation ((p : Qb) ^ (d * k)) ≤ PP.valuation ((p : Qb) ^ d) := by
    rw [map_pow, map_pow]
    exact pow_le_pow_right_of_le_one' ((PP.valuation_le_one_iff _).2 (natCast_mem _ _)) (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h2))
  exact (h.mul k ha).imp this.trans' this.trans'
theorem Bd.root {Ne d m : ℕ} {a : Qb} (h : Bd PP p Ne (d * m) (a ^ m)) (hm : m ≠ 0) : Bd PP p Ne d a := fun ha => by
  have := h (mt (FrobeniusPowerCharpolyReduction.val_pow_eq_one PP (Nat.pos_of_ne_zero hm)).1 ha)
  rw [pow_right_comm, ← inv_pow, pow_mul, map_pow _ _ m, map_pow _ _ m, map_pow _ _ m] at this
  exact this.imp (le_of_pow_le_pow_left₀ hm zero_le) (le_of_pow_le_pow_left₀ hm zero_le)
variable (PP p) {K F : Type} [Field K] [Field F] (j : Qb →+* F)
def IsInverseFrobeniusOutside (S : ValuationSubringSet K) (g : GK K) (D : ℕ) : Prop := ∃ s, ProductFormulaTraceTheory.IsPlaceOff S s ∧ Fr p g⁻¹ s D
def HasVirtualUnitPartAndSlopeGap (H : Subgroup (GK K)) (r : GK K → ℕ → Multiset F) : Prop := ∃ (S : ValuationSubringSet K) (Ne : ℕ), S.Finite ∧ 1 ≤ Ne ∧
  (∀ g ∈ H, ∀ D (A : Multiset Qb), IsInverseFrobeniusOutside p S g D → A.map j = r g D → ∀ a ∈ A, Bd PP p Ne D a) ∧
  ∀ c, 1 ≤ c → IsVirtualRepWithOpenKernel (H ∩ ProductFormulaTraceTheory.InertiaOff₂ S) H fun g P => ∃ (D : ℕ) (A : Multiset Qb), IsInverseFrobeniusOutside p S g D ∧ A.map j = r g D ∧ P = pp (un PP p c A)
end PadicSections.G.FunctionFieldLanglands.UnitRootSlopeBounds
