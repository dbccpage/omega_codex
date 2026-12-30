import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.De
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped IntermediateField
noncomputable section

theorem genus_eq_of_change_of_coordinate (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [A : Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (A' : Algebra (RatFunc k) M) (hf : @FiniteDimensional (RatFunc k) M _ _ A'.toModule)
    (ht : @IsScalarTower k (RatFunc k) M _ A'.toSMul _) :
    @gen k _ M _ A' _ = @gen k _ M _ A _ := by
  have h0 := @rh k _ _ _ M _ A _ _ _
  unfold RiemannHurwitzFormula at h0
  have h := @h0 M _ (Algebra.id M) (Module.Finite.self M) A' hf _ ht IsScalarTower.right (fun _ => 1) (by
    intro V' V t hV htu
    have hV' : V' = V := by
      apply Subtype.ext
      rw [← hV]
      ext x
      simp
    subst hV'
    exact (ord_unif V' htu).symm)
  obtain ⟨-, h2⟩ := h
  have hz : (∑ᶠ V' : Place k M, ((fun _ : Place k M => (1 : ℤ)) V' - 1)) = 0 := by simp
  rw [hz, Module.finrank_self, Nat.cast_one, one_mul, add_zero] at h2
  have h3 : (@gen k _ M _ A' _ : ℤ) = @gen k _ M _ A _ := by linarith
  exact_mod_cast h3

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem mem_range_algebraMap_of_isAlgebraic₃ {u : M} (hu : IsAlgebraic k u) : u ∈ Set.range (algebraMap k M) := by
  have hi : IsIntegral k u := hu.isIntegral
  exact minpoly.mem_range_of_degree_eq_one k u
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi))

theorem exists_transcendental_single_pole (P : Place k M) : ∃ u : M, Transcendental k u ∧ ∀ V : Place k M, V ≠ P → 0 ≤ ord V u := by
  set D : Dv k M := Finsupp.single P ((gen k M : ℤ) + 1) with hD
  obtain ⟨hfin, -, hrr, -⟩ := (rr : RiemannRochTheorem k M) D
  have hdeg : deg D = (gen k M : ℤ) + 1 := by rw [hD]; unfold deg; rw [Finsupp.sum_single_index rfl]
  have hdm : 2 ≤ dm k (LL D) := by
    have : (0 : ℤ) ≤ dm k (WW D) := by positivity
    omega
  by_contra hne
  push Not at hne
  have hsub : ∀ u ∈ LL D, u ∈ Submodule.span k {(1 : M)} := by
    intro u hu
    by_cases hc : IsAlgebraic k u
    · obtain ⟨c, rfl⟩ := mem_range_algebraMap_of_isAlgebraic₃ hc
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rcases hu with rfl | hu
      · exact Submodule.zero_mem _
      · obtain ⟨V, hV, hlt⟩ := hne u hc
        have := hu V
        rw [hD, Finsupp.single_eq_of_ne hV] at this
        omega
  have hle : Submodule.span k (LL D) ≤ Submodule.span k {(1 : M)} := Submodule.span_le.2 hsub
  have h1 : Module.finrank k (Submodule.span k (LL D)) ≤ 1 :=
    (Submodule.finrank_mono hle).trans (finrank_span_singleton one_ne_zero).le
  unfold dm at hdm
  omega
