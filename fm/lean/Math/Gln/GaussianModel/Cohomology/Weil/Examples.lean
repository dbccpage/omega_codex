import Gln.GaussianModel.Cohomology.Weil.Statement

namespace GaussianCohomology.Weil

open MvPolynomial

variable {k ι : Type} [Field k] {n : ℕ}

theorem smoothEquations_space : SmoothEquations (∅ : Set (MvPolynomial ι k)) 0 := ⟨by simp, fun _ _ _ => ⟨Fin.elim0, by simp⟩⟩

theorem smoothEquations_hypersurface {f : MvPolynomial ι k} (h : f.IsHomogeneous n)
    (s : ∀ x : ι → AlgebraicClosure k, aeval x f = 0 → (∀ j, aeval x (pderiv j f) = 0) → x = 0) : SmoothEquations {f} 1 :=
  ⟨by simpa using ⟨n, h⟩, fun x ne z => ⟨fun _ => f, by simp, linearIndependent_unique_iff.2 fun e => ne (s x (z f rfl) (congrFun e)),
    fun g m => ⟨1, by simp [Set.mem_singleton_iff.1 m]⟩⟩⟩

theorem smoothEquations_fermat [Fintype ι] (h : (n : k) ≠ 0) : SmoothEquations {(∑ i, X i ^ n : MvPolynomial ι k)} 1 := by
  classical
  have : (n : AlgebraicClosure k) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero (algebraMap k (AlgebraicClosure k))).2 h
  refine smoothEquations_hypersurface (.sum _ _ n fun i _ => isHomogeneous_X_pow i n) fun x _ z => funext fun j => eq_zero_of_pow_eq_zero (n := n - 1) ?_
  simpa [Pi.single_apply, this] using z j

end GaussianCohomology.Weil
