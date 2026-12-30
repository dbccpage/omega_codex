import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.TwistedLiftPoleOrders
import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.CountFiniteSupport
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.MultisetCounting

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.SolubleTowerFiniteSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SolubleTowerLemmas

theorem finite_support_count_sub (r : ℕ) (l : Fin r → List ℂ) (l' : List ℂ) (p : Fin r → Multiset ℂ) (Q : ℂ) (hQ : Q ≠ 0) (o : Fin r → ℂ → ℤ)
    (ho : ∀ j, ∀ z ≠ 0, o j z = ((l j).count z : ℤ) - (l j).count (z / Q) - (p j).count z) :
    {z : ℂ | z ≠ 0 ∧ (fun y : ℂ => ∑ j, o j y - ((l'.count y : ℤ) - l'.count (y / Q))) z ≠ 0}.Finite := by
  have h1 := fun j => CountFiniteSupport.finite_support_order_sub_count (l j) [] (p j) Q hQ (o j) (ho j)
  have h2 := CountFiniteSupport.finite_support_order_sub_count [] l' 0 Q hQ (fun _ => 0) (fun z _ => by simp)
  refine ((Set.finite_iUnion h1).union h2).subset ?_
  rintro z ⟨hz, hC⟩
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_and, not_not] at hn
  apply hC
  have a1 : ∀ j, o j z = 0 := fun j => by simpa using hn.1 j hz
  have a2 := hn.2 hz
  simp only [a1, Finset.sum_const_zero]
  exact a2

end GeneralLinearForms.Proofs₂.SolubleTowerFiniteSupport
