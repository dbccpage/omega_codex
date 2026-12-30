import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.PowerSumsOfRoots

noncomputable section
open Matrix Polynomial
namespace PadicSections.G.TopologicallyUnipotent
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory
variable {l : ℕ} [Fact l.Prime] {d : ℕ}

theorem psm_charpoly_roots_eq_trace_pow (A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (j : ℕ) (hj : 1 ≤ j) : psm A.charpoly.roots j = (A ^ j).trace :=
  (TracePowRoots.trace_pow_roots A j hj).symm

theorem rev (M : Multiset (PadicAlgClosure₃ l)) (h : ∀ a ∈ M, a ≠ 0) :
    (M.map fun a => X - C a).prod.reverse.roots = M.map (·⁻¹) := by
  induction M using Multiset.induction_on with
  | empty => simpa using congrArg roots (reverse_C (1 : PadicAlgClosure₃ l))
  | cons a M ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have e : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
      rw [sub_eq_add_neg, ← C_neg, reverse_add_C, ← mul_one (X : (PadicAlgClosure₃ l)[X]), reverse_X_mul, ← C_1, reverse_C,
        mul_sub, ← C_mul]
      simp [ha, add_comm]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hn : ((X - C a) * (M.map fun a => X - C a).prod).reverse ≠ 0 := by
      rw [Ne, reverse_eq_zero]
      exact ((monic_X_sub_C a).mul (monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b)).ne_zero
    rw [reverse_mul_of_domain] at hn ⊢
    rw [roots_mul hn, ih fun b hb => h b (Multiset.mem_cons_of_mem hb), e, roots_C_mul _ (neg_ne_zero.2 ha),
      roots_X_sub_C, Multiset.singleton_add]

theorem roots_inv (A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (h : IsUnit A) :
    A⁻¹.charpoly.roots = A.charpoly.roots.map (·⁻¹) := by
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).1 h).ne_zero
  have h0 : A.charpoly.coeff 0 ≠ 0 := fun h0 => hd (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])
  have e : ((-1) ^ Fintype.card (Fin d) * C (Ring.inverse A.det) : (PadicAlgClosure₃ l)[X]) = C ((-1) ^ d * A.det⁻¹) := by simp
  rw [Matrix.charpoly_inv A h, e, Polynomial.roots_C_mul _ (by simp [hd]), ← Matrix.reverse_charpoly]
  conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
  refine rev _ fun a ha e => h0 ?_
  rw [Polynomial.coeff_zero_eq_eval_zero]; subst e
  exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).1 ha

theorem geom (b : PadicAlgClosure₃ l) (hb : ‖b - 1‖ < 1) (m : ℕ) (hm : ¬ l ∣ m) : ‖∑ i ∈ Finset.range m, b ^ i‖ = 1 := by
  have hb1 : ‖b‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (b - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hb.le le_rfl)
  have h1 : ∀ i, ‖b ^ i - 1‖ < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show b ^ (i + 1) - 1 = b * (b ^ i - 1) + (b - 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hb)
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb1).trans_lt ih
  have h2 : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, b ^ i - n‖ < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, show ∑ i ∈ Finset.range n, b ^ i + b ^ n - ((n + 1 : ℕ) : PadicAlgClosure₃ l) =
        (∑ i ∈ Finset.range n, b ^ i - n) + (b ^ n - 1) by push_cast; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (h1 n))
  have h3 : ‖(m : PadicAlgClosure₃ l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgClosure₃ l)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := ∑ i ∈ Finset.range m, b ^ i - m) (y := (m : PadicAlgClosure₃ l))
    (by rw [h3]; exact (h2 m).ne)
  rw [sub_add_cancel, h3] at this
  rw [this, max_eq_right (h2 m).le]

theorem kill (A : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) (hA : ∀ b ∈ A.charpoly.roots, ‖b - 1‖ < 1)
    (h : ∀ W ∈ nhds (1 : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)), ∃ m, ¬ l ∣ m ∧ A ^ m ∈ W) : A = 1 := by
  by_contra hne
  let R := LinearMap.range (Matrix.toLin' (A - 1))
  have hR : ∀ x ∈ R, Matrix.toLin' A x ∈ R := by
    rintro _ ⟨v, rfl⟩
    refine ⟨A.mulVec v, ?_⟩
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, mul_sub, sub_mul, mul_one, one_mul]
  have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.2 fun h0 => hne (by
    have := LinearMap.range_eq_bot.1 h0
    rwa [EmbeddingLike.map_eq_zero_iff, sub_eq_zero] at this)
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' A).restrict hR)
  obtain ⟨⟨u, v, hv⟩, hu⟩ := hb.exists_hasEigenvector
  have hu0 : u ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
  have hu1 : A.mulVec u = b • u := congrArg Subtype.val hu.apply_eq_smul
  have hbr : b ∈ A.charpoly.roots := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, ← Matrix.charpoly_toLin',
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := u) ⟨Module.End.mem_eigenspace_iff.2 hu1, hu0⟩
  have hv' : A.mulVec v - v = u := by
    rw [← hv, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hm : ∀ m : ℕ, (A ^ m).mulVec v - v = (∑ i ∈ Finset.range m, b ^ i) • u := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, eq_add_of_sub_eq ih, Matrix.mulVec_add, Matrix.mulVec_smul, hu1,
        add_sub_assoc, hv', geom_sum_succ, add_smul, one_smul, smul_smul, mul_comm]
  have hc : Continuous fun X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) => ‖X.mulVec v - v‖ := by fun_prop
  obtain ⟨m, hm1, hm2⟩ := h _ ((isOpen_lt hc continuous_const).mem_nhds
    (show ‖(1 : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)).mulVec v - v‖ < ‖u‖ by simpa using hu0))
  have h5 : ‖(A ^ m).mulVec v - v‖ < ‖u‖ := hm2
  rw [hm, norm_smul, geom b (hA b hbr) m hm1, one_mul] at h5
  exact lt_irrefl _ h5

end PadicSections.G.TopologicallyUnipotent
