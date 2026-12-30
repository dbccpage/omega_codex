import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part23

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem mem_integralFunctions_of_mem_intFun {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (O : Subalgebra ℂ C(X, ℂ)) (p : C(Y, X)) (q : C(Y, NonPolarizableAndCovers.Pts O))
    (hq : ∀ y (a : O), (q y).hom a = a.1 (p y)) (f : C(Y, ℂ)) (hf : f ∈ NonPolarizableAndCovers.IntFun q) :
    f ∈ IntegralFunctions O p := by
  obtain ⟨P, hm, hP⟩ := hf
  refine ⟨P.natDegree, fun i => (P.coeff i).1, fun i => (P.coeff i).2, fun y => ?_⟩
  have h1 := congrArg (fun g : C(Y, ℂ) => g y) hP
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree] at h1
  have h2 : ∀ a : O, (NonPolarizableAndCovers.pull q a) y = a.1 (p y) := fun a => hq y a
  rw [Fin.sum_univ_eq_sum_range (fun i => (P.coeff i).1 (p y) * f y ^ i)]
  simpa [ContinuousMap.sum_apply, h2, add_comm] using h1

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
