import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.TeichmullerLifting
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

def residuesInFiniteFields : Prop :=
  ∀ z : PadicAlgCl p, ‖z‖ = 1 → ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ ‖z ^ m - 1‖ < 1

variable {p}

theorem teich_of (hA : residuesInFiniteFields p) : teichmullerResidueLifting p := by
  intro z hz
  rcases hz.lt_or_eq with hlt | heq
  · exact ⟨0, zero_mem _, by simp, by simpa using hlt⟩
  obtain ⟨m, hm, hpm, hzm⟩ := hA z heq
  have : NeZero (m : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) m
  have hprod := X_pow_sub_one_eq_prod hm hω
  have hev : z ^ m - 1 = ∏ a ∈ nthRootsFinset m (1 : PadicAlgCl p), (z - a) := by
    have := congrArg (Polynomial.eval z) hprod
    simpa [Polynomial.eval_prod] using this
  by_contra hno
  have hall : ∀ a ∈ nthRootsFinset m (1 : PadicAlgCl p), 1 ≤ ‖z - a‖ := by
    intro a ha
    have ham : a ^ m = 1 := (Polynomial.mem_nthRootsFinset hm 1).1 ha
    have haU : a ∈ padicPrimeToPRootsOfUnity p := ⟨m, hm, hpm, ham⟩
    have haK : a ∈ maxUnramified p := IntermediateField.subset_adjoin ℚ_[p] (padicPrimeToPRootsOfUnity p) haU
    have ha1 : ‖a‖ ≤ 1 := by
      have h1 : ‖a‖ ^ m = 1 := by rw [← norm_pow, ham, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h1).le
    by_contra h
    exact hno ⟨a, haK, ha1, not_le.1 h⟩
  have h2 : 1 ≤ ‖z ^ m - 1‖ := by
    rw [hev, norm_prod]
    calc (1 : ℝ) = ∏ a ∈ nthRootsFinset m (1 : PadicAlgCl p), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hall
  linarith

theorem exists_norm_aeval_lt_one_of_residuesInFiniteFields (hA : residuesInFiniteFields p) (P : Polynomial (completedMaxUnramified p)) (hP : P.Monic)
    (hn : 0 < P.natDegree) (hc : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) :
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 :=
  completedUnramified_exists_residue_root (teich_of hA) P hP hn hc

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
