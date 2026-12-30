import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EntireContinuation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerFactorPushforward
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanConverse

theorem eul_add (A B : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (A + B) X = eulerFactorPolynomial A X * eulerFactorPolynomial B X := by
  unfold eulerFactorPolynomial
  rw [Multiset.map_add, Multiset.prod_add]

theorem eul_sum {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (∑ i ∈ s, f i) X = ∏ i ∈ s, eulerFactorPolynomial (f i) X := by
  induction s using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eul_add, ih]

theorem ten_add_left₂ (A B D : Multiset ℂ) : ten (A + B) D = ten A D + ten B D := by
  unfold ten
  rw [Multiset.add_bind]

theorem ten_add_right₂ (A B D : Multiset ℂ) : ten A (B + D) = ten A B + ten A D := by
  unfold ten
  rw [← Multiset.bind_add]
  simp only [Multiset.map_add]

theorem ten_sum_left₂ {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (D : Multiset ℂ) : ten (∑ i ∈ s, f i) D = ∑ i ∈ s, ten (f i) D := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ten_add_left₂, ih]

theorem ten_sum_right₂ {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (A : Multiset ℂ) : ten A (∑ i ∈ s, f i) = ∑ i ∈ s, ten A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ten_add_right₂, ih]

theorem tensor_map_pow (A B : Multiset ℂ) (f : ℕ) : ten (A.map (· ^ f)) (B.map (· ^ f)) = (ten A B).map (· ^ f) := by
  unfold ten
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ => (mul_pow z y f).symm

theorem tensor_twist_left (A B : Multiset ℂ) (c : ℂ) : ten (A.map (· * c)) B = (ten A B).map (· * c) := by
  unfold ten
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun y _ => by simp only [Function.comp]; ring

theorem main : QuadraticBaseChangeEulerProduct := by
  intro F K _ _ _ _ _ T S S' κ a b ι ι' _ _ α β Λ hq hTS hov ha hb hE
  have P := GeneralLinearForms.Proofs₂.EulerFactorPushforward.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main GeneralLinearForms.Proofs₂.PlacesAbove₅.main F K κ S S' (fun u => ten (a u) (b u))
    (fun s => ∏ i, ∏ j, Λ i j s) (fun v hv => hq v fun h => hv (hTS h)) hov ?_
  · intro s hs
    convert P s hs using 4 with v
    beta_reduce
    rw [GeneralLinearForms.Proofs₂.EulerFactorPushforward.eul_dbl]
    unfold ArchimedeanConverse.dbl
    beta_reduce
    rw [ten_add_left₂, tensor_twist_left, eul_add, Multiset.prod_map_mul]
    unfold eulerFactorPolynomial
    rw [Multiset.map_map]
    rfl
  · intro s hs
    have := hasProd_prod (s := Finset.univ) fun i _ => hasProd_prod (s := Finset.univ) fun j _ => hE i j s hs
    convert this using 2 with w
    unfold res
    beta_reduce
    rw [← tensor_map_pow, ha w.1 w.2, hb w.1 w.2, ten_sum_left₂, eul_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ten_sum_right₂, eul_sum, ← Finset.prod_inv_distrib]

end GeneralLinearForms.Proofs₂.EulerFactorTwist
