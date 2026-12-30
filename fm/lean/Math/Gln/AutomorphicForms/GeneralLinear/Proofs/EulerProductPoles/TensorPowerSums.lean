import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open GeneralLinearForms.SatakeSystemBackground
noncomputable section
namespace GeneralLinearForms.Proofs₂.PowerSumRules

theorem tensor_cons (z : ℂ) (a b : Multiset ℂ) : ten (z ::ₘ a) b = b.map (z * ·) + ten a b := by
  simp [ten]

theorem powerSum_tensor₄ (a b : Multiset ℂ) (j : ℕ) :
    ((ten a b).map (· ^ j)).sum = (a.map (· ^ j)).sum * (b.map (· ^ j)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih =>
    rw [tensor_cons, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_map]
    simp only [Function.comp_def, mul_pow, Multiset.sum_map_mul_left, Multiset.map_cons, Multiset.sum_cons]
    ring

theorem tensor_map_pow (a b : Multiset ℂ) (j : ℕ) : ten (a.map (· ^ j)) (b.map (· ^ j)) = (ten a b).map (· ^ j) := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih =>
    rw [Multiset.map_cons, tensor_cons, tensor_cons, ih, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun w _ => by simp [mul_pow]

theorem tensor_card (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih => rw [tensor_cons, Multiset.card_add, ih, Multiset.card_map, Multiset.card_cons]; ring

theorem exteriorSquare_cons₂ (z : ℂ) (a : Multiset ℂ) : exteriorSquareParameters (z ::ₘ a) = exteriorSquareParameters a + a.map (z * ·) := by
  simp only [exteriorSquareParameters]
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.powersetCard_one, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun w _ => by simp

theorem tensor_cons_right (a b : Multiset ℂ) (z : ℂ) : ten a (z ::ₘ b) = a.map (· * z) + ten a b := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons w a ih =>
    rw [tensor_cons, tensor_cons, ih, Multiset.map_cons, Multiset.map_cons]
    simp only [← Multiset.singleton_add]
    abel

theorem tensor_self_eq_symSquare_add_exteriorSquare (a : Multiset ℂ) : ten a a = sym2 a + exteriorSquareParameters a := by
  induction a using Multiset.induction_on with
  | empty => simp [ten, sym2, exteriorSquareParameters, Multiset.powersetCard_zero_right 1]
  | cons z a ih =>
    rw [tensor_cons, tensor_cons_right, ih, Multiset.map_cons]
    simp only [sym2]
    rw [exteriorSquare_cons₂, Multiset.map_cons]
    have e : a.map (· * z) = a.map (z * ·) := Multiset.map_congr rfl fun w _ => mul_comm w z
    rw [e, ← pow_two]
    simp only [← Multiset.singleton_add]
    abel

end GeneralLinearForms.Proofs₂.PowerSumRules
