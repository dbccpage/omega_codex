import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FiniteFibres.FibreEquations
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

theorem pow_prod_eq_sum_fibreEquations {K0 : Type} [Field K0] {e m : ℕ} (c : Fin (m + 2) → Fin (m + 2) → K0ˣ)
    (s0 : Fin e) (i0 j0 : Fin (m + 2)) (hij : i0 < j0)
    (hZ : {x : Fin e → Fin (m + 2) → AlgebraicClosure K0 |
      (∀ s, x s 0 = 0 ∧ x s 1 = 1 ∧ Function.Injective (x s)) ∧
      ∀ i j, i < j → ∏ s, (x s j - x s i) = algebraMap K0 (AlgebraicClosure K0) (c i j)}.Finite) :
    ∃ (t : ℕ) (y : Fin t → AlgebraicClosure K0) (N : ℕ)
      (q : (Fin e ⊕ Fin e) ⊕ (Fin (m + 2) × Fin (m + 2)) →
        MvPolynomial (Fin e × Fin (m + 2)) (AlgebraicClosure K0)),
      (∀ ν, y ν ≠ 0) ∧ (∏ ν, (X (s0, j0) - X (s0, i0) - C (y ν))) ^ N =
        ∑ a, q a * fibreEquations₂ (fun i j => algebraMap K0 (AlgebraicClosure K0) (c i j)) a := by
  classical
  set Ω := AlgebraicClosure K0
  set Z := {x : Fin e → Fin (m + 2) → Ω |
      (∀ s, x s 0 = 0 ∧ x s 1 = 1 ∧ Function.Injective (x s)) ∧
      ∀ i j, i < j → ∏ s, (x s j - x s i) = algebraMap K0 Ω (c i j)} with hZdef
  set Y := (hZ.image fun x => x s0 j0 - x s0 i0).toFinset
  refine ⟨Y.card, fun ν => (Y.equivFin.symm ν : Ω), ?_⟩
  set F := fibreEquations₂ (e := e) (fun i j => algebraMap K0 Ω (c i j))
  set f : MvPolynomial (Fin e × Fin (m + 2)) Ω :=
    ∏ ν, (X (s0, j0) - X (s0, i0) - C ((Y.equivFin.symm ν : Ω)))
  have hf : f ∈ vanishingIdeal Ω (zeroLocus Ω (Ideal.span (Set.range F))) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hx' : ∀ a, eval x (F a) = 0 := fun a => by
      have := hx (F a) (Ideal.subset_span ⟨a, rfl⟩)
      exact this
    obtain ⟨h1, h2⟩ := mem_fibre_of_fibreEquations_eq_zero _ (fun i j => by simp) x hx'
    have hmem : (fun s i => x (s, i)) ∈ Z := ⟨h1, h2⟩
    have hY : x (s0, j0) - x (s0, i0) ∈ Y := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨_, hmem, rfl⟩
    show eval x f = 0
    simp only [f, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Y.equivFin ⟨_, hY⟩))
    simp
  rw [vanishingIdeal_zeroLocus_eq_radical] at hf
  obtain ⟨N, hN⟩ := hf
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hN
  refine ⟨N, q, ?_, hq.symm⟩
  intro ν
  have hmem := (Y.equivFin.symm ν).2
  rw [Set.Finite.mem_toFinset] at hmem
  obtain ⟨x, ⟨h1, _⟩, hx⟩ := hmem
  show (Y.equivFin.symm ν : Ω) ≠ 0
  rw [← hx]
  exact sub_ne_zero.mpr ((h1 s0).2.2.ne (ne_of_gt hij))
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
