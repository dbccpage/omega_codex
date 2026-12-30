import Gln.AutomorphicForms.GeneralLinear.PairGroupings.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.PairGroupingTensorProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs GeneralLinearForms.PairGroupings GeneralLinearForms

theorem tensor_comm₆ (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun w _ => Multiset.map_congr rfl fun z _ => mul_comm _ _

theorem ten_bind_left {X : Type} (m : Multiset X) (f : X → Multiset ℂ) (b : Multiset ℂ) :
    ten (m.bind f) b = m.bind fun x => ten (f x) b := by
  unfold ten; rw [Multiset.bind_assoc]

theorem ten_bind_right₂ {X : Type} (m : Multiset X) (f : X → Multiset ℂ) (a : Multiset ℂ) :
    ten a (m.bind f) = m.bind fun x => ten a (f x) := by
  rw [tensor_comm₆, ten_bind_left]; exact Multiset.bind_congr fun x _ => tensor_comm₆ _ _

theorem ten_map_mul_left (a b : Multiset ℂ) (c : ℂ) : ten (a.map (· * c)) b = (ten a b).map (· * c) := by
  unfold ten
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ => by simp only [Function.comp]; ring

theorem ten_map_mul_right (a b : Multiset ℂ) (c : ℂ) : ten a (b.map (· * c)) = (ten a b).map (· * c) := by
  rw [tensor_comm₆, ten_map_mul_left, tensor_comm₆]

theorem tensor_assoc₅ (a b c : Multiset ℂ) : ten (ten a b) c = ten a (ten b c) := by
  unfold ten
  rw [Multiset.bind_assoc]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun y _ => ?_
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ => by simp only [Function.comp]; ring

theorem map_conj_ten (a b : Multiset ℂ) : (ten a b).map conj = ten (a.map conj) (b.map conj) := by
  unfold ten
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ => by simp

theorem main : NumberFieldPlaces.St_q1 → MultisetTensorRulesAllFields := by
  intro hq k _ _
  refine ⟨tensor_comm₆, tensor_assoc₅, map_conj_ten, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; funext v; simp [cj, Multiset.map_map, Function.comp_def]
  · intro S a b m h v hv
    show ten ((a v).map conj) ((b v).map conj) = _
    rw [← map_conj_ten, h v hv, Multiset.map_bind, Multiset.bind_map]
    refine Multiset.bind_congr fun x _ => ?_
    show _ = (((x.2 v).map conj)).map _
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun w _ => by simp
  · intro S a b r m h v hv
    rw [h v hv, ten_bind_left]
    unfold tot
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun x _ => (ten_map_mul_left _ _ _).symm
  · intro S a b r m h v hv
    rw [h v hv, ten_bind_right₂]
    unfold tot
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun x _ => (ten_map_mul_right _ _ _).symm
  · intro S a b c d m m' h h' v hv
    rw [h v hv, h' v hv, ten_bind_left]
    unfold tot
    rw [Multiset.bind_assoc]
    refine Multiset.bind_congr fun x _ => ?_
    rw [ten_bind_right₂, Multiset.bind_map]
    refine Multiset.bind_congr fun y _ => ?_
    rw [ten_map_mul_left, ten_map_mul_right, Multiset.map_map]
    have hp : 0 < q v := lt_of_lt_of_le two_pos ((hq k).1 v)
    refine Multiset.map_congr rfl fun w _ => ?_
    simp only [Function.comp, Real.rpow_add hp]
    push_cast; ring

end GeneralLinearForms.Proofs₂.PairGroupingTensorProduct
