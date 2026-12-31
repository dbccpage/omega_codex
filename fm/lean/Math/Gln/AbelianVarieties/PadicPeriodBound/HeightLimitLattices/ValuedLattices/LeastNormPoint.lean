import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Hadamard

theorem leastNormPointOfOrbitHull_holds : LeastNormPointOfOrbitHull := by
  intro X _ _ _ ι φ F hφ
  let K₀ : Set X := {x | ∀ K : Set X, IsClosed K → GConvex K → F ∈ K → (∀ i, ∀ x ∈ K, φ i x ∈ K) → x ∈ K}
  have hF : F ∈ K₀ := fun _ _ _ h _ => h
  have hc : IsClosedConvexNonempty K₀ := by
    refine ⟨isClosed_of_closure_subset fun x hx K a b c d => ?_,
      fun x hx y hy t ht K a b c d => b x (hx K a b c d) y (hy K a b c d) t ht, ⟨F, hF⟩⟩
    exact closure_minimal (s := K₀) (fun y hy => hy K a b c d) a hx
  obtain ⟨hm, hs⟩ := proj_spec hc (0 : X)
  refine ⟨proj K₀ 0, fun i => proj_unique hc (fun K a b c d => d i _ (hm K a b c d)) ?_, ?_, hm⟩
  · have h0 : φ i 0 = 0 := by simpa using (hφ i).2 0 0
    rw [← (hφ i).1.dist_eq 0 (proj K₀ 0), h0]
  · have := hs F hF
    rw [dist_comm 0, dist_comm 0] at this
    simp only [ip, nrm]
    linarith

end HeightLimitLattices
