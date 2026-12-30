import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module LinearMap
theorem exists_eigenvector_or_rootMultiplicity_lt {K V Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z] [Module.Finite K V] [Module.Finite K Z] (A : End K V) (T : End K Z) (c : V →ₗ[K] Z)
    (e : ∀ u, T (c u) = c (A u)) {z : Z} {μ : K} {v : V} (h : T z = μ • z + c v) (n : ∀ u, c u ≠ z) :
    (∃ u ≠ 0, c u = 0 ∧ A u = μ • u) ∨ A.charpoly.rootMultiplicity μ < T.charpoly.rootMultiplicity μ := by
  refine or_iff_not_imp_left.2 fun k => ?_
  have pw : ∀ (m : ℕ) u, ((T - μ • 1) ^ m) (c u) = c (((A - μ • 1) ^ m) u) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun u => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, ← ih]; simp [e]
  have inj : ∀ (m : ℕ) u, c u = 0 → ((A - μ • 1) ^ m) u = 0 → u = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih => exact fun u a b => by_contra fun d => k ⟨u, d, a, sub_eq_zero.1 (ih ((A - μ • 1) u) (by simp [← e, a]) b)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_iInf_range_pow_eq (A - μ • 1))
  obtain ⟨u, hu⟩ := ((hN N le_rfl).symm.trans (hN _ N.le_succ)).le ⟨v, rfl⟩
  rw [← finrank_maxGenEigenspace_eq, ← finrank_maxGenEigenspace_eq, ← finrank_range_of_inj (f := c ∘ₗ (A.maxGenEigenspace μ).subtype) ((injective_iff_map_eq_zero _).2 fun w a =>
    ((End.mem_maxGenEigenspace ..).1 w.2).elim fun m b => Subtype.ext (inj m _ a b))]
  refine Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨?_, z - c u, (End.mem_maxGenEigenspace ..).2 ⟨N + 1, ?_⟩, fun ⟨w, a⟩ => n (w + u) ((map_add ..).trans (eq_sub_iff_add_eq.1 a))⟩)
  · rintro _ ⟨w, rfl⟩
    exact (End.mem_maxGenEigenspace ..).2 (((End.mem_maxGenEigenspace ..).1 w.2).imp fun m b => (pw m w).trans (by rw [b, map_zero]))
  · rw [map_sub, pw, hu, ← pw, pow_succ, End.mul_apply]; simp [h]
end ProPGrothendieck.MarkedExtensions₂.B
