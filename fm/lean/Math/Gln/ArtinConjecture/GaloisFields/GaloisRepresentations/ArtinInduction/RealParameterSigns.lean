import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
def ap : SymmetricPowerDeduction.RI × ℝ := ((Sum.inl (false, (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
def am : SymmetricPowerDeduction.RI × ℝ := ((Sum.inl (true, (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
def fz (z : ℂ) : SymmetricPowerDeduction.RI × ℝ := ((Sum.inl (decide (z = -1), (0 : ℝ)) : SymmetricPowerDeduction.RI), (0 : ℝ))
def sg (x : SymmetricPowerDeduction.RI × ℝ) : ℂ := if x = am then -1 else 1
def RealParameterSignSum (M : Multiset (SymmetricPowerDeduction.RI × ℝ)) : ℂ := (M.map sg).sum
theorem ap_ne_am : ap ≠ am := by simp [ap, am]
theorem eq_replicate_count_add_replicate_count (M : Multiset (SymmetricPowerDeduction.RI × ℝ)) (hM : ∀ x ∈ M, x = ap ∨ x = am) :
    M = Multiset.replicate (M.count ap) ap + Multiset.replicate (M.count am) am := by
  rw [← Multiset.filter_eq', ← Multiset.filter_eq']
  conv_lhs => rw [← Multiset.filter_add_not (· = ap) M]
  congr 1
  refine Multiset.filter_congr fun x hx => ?_
  rcases hM x hx with rfl | rfl
  · simp [ap_ne_am]
  · simp [ap_ne_am.symm]
theorem Sg_replicate_add_replicate (p m : ℕ) : RealParameterSignSum (Multiset.replicate p ap + Multiset.replicate m am) = (p : ℂ) - m := by
  simp [RealParameterSignSum, sg, ap_ne_am, Multiset.map_replicate]; ring
theorem eq_of_card_eq_of_signature_eq (M N : Multiset (SymmetricPowerDeduction.RI × ℝ)) (hM : ∀ x ∈ M, x = ap ∨ x = am) (hN : ∀ x ∈ N, x = ap ∨ x = am)
    (hc : M.card = N.card) (hs : RealParameterSignSum M = RealParameterSignSum N) : M = N := by
  rw [eq_replicate_count_add_replicate_count M hM, eq_replicate_count_add_replicate_count N hN] at hc hs ⊢
  rw [Sg_replicate_add_replicate, Sg_replicate_add_replicate] at hs
  simp only [Multiset.card_add, Multiset.card_replicate] at hc
  have h1 : ((M.count ap : ℕ) : ℂ) + M.count am = (N.count ap : ℂ) + N.count am := by exact_mod_cast hc
  have h2 : (M.count am : ℂ) = N.count am := by linear_combination (h1 - hs) / 2
  have h3 : (M.count ap : ℂ) = N.count ap := by linear_combination (h1 + hs) / 2
  rw [Nat.cast_inj.1 h2, Nat.cast_inj.1 h3]
theorem fz_eq_ap_or_am (z : ℂ) : fz z = ap ∨ fz z = am := by
  by_cases h : z = -1 <;> simp [fz, ap, am, h]
theorem sg_fz_of_eq_one_or_neg_one (z : ℂ) (hz : z = 1 ∨ z = -1) : sg (fz z) = z := by
  rcases hz with rfl | rfl
  · have : ¬ ((1 : ℂ) = -1) := by norm_num
    simp [sg, fz, am, this]
  · simp [sg, fz, am]
open Matrix in
theorem charpoly_roots_eq_one_or_neg_one_of_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A * A = 1) :
    ∀ z ∈ A.charpoly.roots, z = 1 ∨ z = -1 := by
  intro z hz
  have hr := (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).1 hz
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have e1 : A *ᵥ x = z • x := by
    rw [sub_mulVec, sub_eq_zero] at hx
    rw [← hx]; simp [Matrix.scalar_apply, smul_eq_mul]
  have e2 : x = (z * z) • x := by
    calc x = (A * A) *ᵥ x := by rw [hA, one_mulVec]
      _ = A *ᵥ (A *ᵥ x) := by rw [mulVec_mulVec]
      _ = (z * z) • x := by rw [e1, mulVec_smul, e1, smul_smul]
  have : z * z = 1 := by
    by_contra hne
    apply hx0
    have : ((z * z) - 1) • x = 0 := by rw [sub_smul, ← e2, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have : (z - 1) * (z + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h
theorem card_roots {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    A.charpoly.roots.card = Fintype.card ι := by
  rw [← Matrix.charpoly_natDegree_eq_dim A]
  exact (Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _))
theorem Sg_charpoly_roots_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A * A = 1) :
    RealParameterSignSum (A.charpoly.roots.map fz) = A.trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, RealParameterSignSum, Multiset.map_map]
  congr 1
  conv_rhs => rw [← Multiset.map_id A.charpoly.roots]
  exact Multiset.map_congr rfl fun z hz => sg_fz_of_eq_one_or_neg_one z (charpoly_roots_eq_one_or_neg_one_of_mul_self A hA z hz)
end ArtinGaloisProofs.ArtinInductionFamilies
