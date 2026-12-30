import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.SetOfPrimes.Level
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.SetOfPrimes.Cusp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem subPadic_prime_set_of_lemmas (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (ilp : ProPGrothendieck.HyperbolicCurves.IL') (n1 : ProPGrothendieck.HyperbolicCurves.N1) : ProPGrothendieck.HyperbolicCurves.NPg := by
  classical
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 hy iu
  obtain ⟨M, l, ⟨G, rfl⟩, fx, im⟩ := ilp p P K Ω' L' C' a1 a2 a3 a5 a6 a7 b2 iu
  obtain ⟨u, u1, u2⟩ : ∃ u, (∀ s ∈ NuS L' C' P, s.1 u = u) ∧ ((∃ u, IsNonconstantCoveringUnit P L' C' u) → IsNonconstantCoveringUnit P L' C' u) := by
    by_cases h : ∃ u, IsNonconstantCoveringUnit P L' C' u
    · exact h.imp fun u a => ⟨a.2.1, fun _ => a⟩
    · exact ⟨0, fun _ _ => map_zero _, fun a => (h a).elim⟩
  refine exists_algHom_inducing_hom n1 ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b3, b4, b5, b6⟩ (insert u G) (fun s m x o => ?_) fun M' h f m => ?_
  · obtain ⟨s, n, rfl⟩ := b1.le m
    exact (Finset.mem_insert.1 o).elim (fun o => o ▸ u1 s n) fun o => fx s n x (subset_adjoin _ _ o)
  have := hs_alg l
  have := hs_alg h
  have ab := fun M h f => (sm p P K Ω' L' C' a1 a2 a3 a5 a6 a7 b2 M h _ f le_rfl (klF h f a7)).1
  have l' : adjoin K (G : Set Ω') ≤ M' := adjoin_le_iff.2 fun x o => m x (Finset.mem_insert_of_mem o)
  refine ⟨ab M' h f, hy.imp (And.imp_right fun a => ⟨u, (u2 a).1, fun s _ => s.1.commutes ⟨u, m u (Finset.mem_insert_self _ _)⟩, (u2 a).2.2⟩) (Or.imp_left (And.imp_right fun c => ?_)),
    (sm p {p} K Ω' _ (valuationSubringsOver l C') a1 rfl a3 ⟨G, rfl⟩ (by rw [hs_tr, ← hs_tr L', a6]) (klF l ⟨G, rfl⟩ a7) (ab _ l ⟨G, rfl⟩) M' l' _ f (fun _ o => o) (klF h f a7)).2.1 im⟩
  obtain ⟨V, v, o⟩ : ∃ V, IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L' Ω') ∈ C' := by
    by_contra! n
    exact c (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun V v => imp_congr_left (iff_of_true (n V v) (Set.notMem_empty _)))))))
  exact nuS_ne_nuS_empty_of_cusp a1 f (by rw [hs_tr, ← hs_tr L', a6]) (klF h f a7) (ab M' h f) v o
end ProPGrothendieck.HyperbolicCurves
