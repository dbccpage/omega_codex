import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

theorem goodExponent_of_degree_le {p : ℕ} [hp : Fact p.Prime] {d d' Q e : ℕ} (h : HE.IsFactorialSplittingExponent p d Q e)
    (hd : d' ≤ d) : HE.IsFactorialSplittingExponent p d' Q e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hdvd : d'.factorial ∣ d.factorial := Nat.factorial_dvd_factorial hd
  have hv : padicValNat p d'.factorial ≤ padicValNat p d.factorial :=
    padicValNat_dvd_iff_le (Nat.factorial_ne_zero d) |>.mp
      ((pow_padicValNat_dvd (n := d'.factorial)).trans hdvd)
  refine ⟨h1, (pow_dvd_pow p hv).trans h2, ?_⟩
  have hpd : p ^ padicValNat p d.factorial ∣ d.factorial := pow_padicValNat_dvd
  have hpd' : p ^ padicValNat p d'.factorial ∣ d'.factorial := pow_padicValNat_dvd
  have hc : d'.factorial / p ^ padicValNat p d'.factorial ∣ d.factorial / p ^ padicValNat p d.factorial := by
    have := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd p
    simpa [Nat.factorization_def _ hp.out] using this
  have hM : d'.factorial * (Q - 1) / p ^ padicValNat p d'.factorial ∣
      d.factorial * (Q - 1) / p ^ padicValNat p d.factorial := by
    rw [← Nat.div_mul_right_comm hpd', ← Nat.div_mul_right_comm hpd]
    exact Nat.mul_dvd_mul_right hc _
  exact Nat.ModEq.of_dvd hM h3

theorem isOpen_GLa {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (m b : ℕ)
    (hfd : FiniteDimensional K (D.Km m)) (hl : 1 ≤ l) :
    IsOpen (HE.GLa l D m b : Set (HE.GK K)) := by
  have hfin : ({x : HE.Cl K | x ^ (l ^ b) = 1} : Set (HE.Cl K)).Finite := by
    classical
    have hpos : 0 < l ^ b := pow_pos (by omega) b
    refine (Polynomial.nthRoots (l ^ b) (1 : HE.Cl K)).toFinset.finite_toSet.subset ?_
    intro x hx
    simpa [Polynomial.mem_nthRoots hpos] using hx
  have : Finite ({x : HE.Cl K | x ^ (l ^ b) = 1} : Set (HE.Cl K)) := hfin.to_subtype
  have : FiniteDimensional K (HE.adjRoots (K := K) l b) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have := hfd
  exact IntermediateField.fixingSubgroup_isOpen _

theorem exists_index_ge_forall_mem {K : Type} [Field K] (D : HE.Datum K) (hmono : Monotone D.R)
    (hall : ∀ x : D.Om, ∃ i, x ∈ D.R i) (s : Finset D.Om) (i0 : ℕ) :
    ∃ i, i0 ≤ i ∧ ∀ x ∈ s, x ∈ D.R i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i0, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨i, hi, hs⟩ := ih
    obtain ⟨j, hj⟩ := hall a
    refine ⟨max i j, hi.trans (le_max_left _ _), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmono (le_max_right _ _) hj
    · exact hmono (le_max_left _ _) (hs x hx)

theorem eval_mem_subring_of_coeff_mem₃ {F : Type} [Field F] (R : Subring F) (P : Polynomial F) (t : F)
    (hP : ∀ i, P.coeff i ∈ R) (ht : t ∈ R) : P.eval t ∈ R := by
  rw [Polynomial.eval_eq_sum_range]
  exact R.sum_mem fun i _ => R.mul_mem (hP i) (R.pow_mem ht i)

end G
end PadicSections

end
