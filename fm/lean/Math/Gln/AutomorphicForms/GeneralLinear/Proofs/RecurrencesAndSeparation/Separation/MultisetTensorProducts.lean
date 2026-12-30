import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationParameterNumber
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IsobaricUniqueness

theorem card_tensor_eq_mul₂ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih => simp only [ten] at ih ⊢; simp [ih, add_mul, add_comm]

theorem powerSum_tensor₇ (a b : Multiset ℂ) (j : ℕ) :
    ((ten a b).map (· ^ j)).sum = (a.map (· ^ j)).sum * (b.map (· ^ j)).sum := by
  induction a using Multiset.induction_on with
  | empty => simp [ten]
  | cons z a ih =>
    simp only [ten] at ih ⊢
    simp [ih, add_mul, mul_pow, Multiset.sum_map_mul_left]

theorem zero_notMem_ten₂ (a b : Multiset ℂ) (ha : (0 : ℂ) ∉ a) (hb : (0 : ℂ) ∉ b) : (0 : ℂ) ∉ ten a b := by
  intro h
  simp only [ten, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨z, hz, w, hw, h0⟩ := h
  rcases mul_eq_zero.1 h0 with rfl | rfl
  · exact ha hz
  · exact hb hw

theorem sum_app {X P : Type} (φ : X → P → ℂ) (m : Multiset X) (p : P) :
    EisensteinSums.sm φ m p = (m.map fun x => φ x p).sum := by
  unfold EisensteinSums.sm
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp [ih]

section
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)}

theorem evalTerms_eq_bind_singleton (m : Multiset (ShiftedCuspidalTerm S)) (v : Pl k) : evO m v = m.bind fun x => ev {x.1} v := by
  simp [evO, ev, Multiset.bind_map]

theorem isSum (m : Multiset (ShiftedCuspidalTerm S)) : IsSum satakeSystemTheory S (m.map Subtype.val) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
  exact y.2 y.1 (Multiset.mem_singleton_self _)

theorem sum_map_eq_powerSum_evalTerms (m : Multiset (ShiftedCuspidalTerm S)) (p : PlaceExponentPair k) :
    (m.map fun x => fn x.1 p).sum = ((evO m p.1).map (· ^ (p.2 : ℕ))).sum := by
  rw [evalTerms_eq_bind_singleton]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    simp [fn, ps]
end

end GeneralLinearForms.Proofs₂.SeparationParameterNumber
