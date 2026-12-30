import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.ParameterLists

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultisetPairingProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

section gen
variable {α β : Type*}
def B (op : α → α → α) (a b : Multiset α) : Multiset α := a.bind fun x => b.map fun y => op x y

theorem B_comm (op : α → α → α) (h : ∀ x y, op x y = op y x) (a b : Multiset α) : B op a b = B op b a := by
  unfold B; rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun y _ => Multiset.map_congr rfl fun x _ => h x y

theorem B_assoc (op : α → α → α) (h : ∀ x y z, op (op x y) z = op x (op y z)) (a b c : Multiset α) :
    B op (B op a b) c = B op a (B op b c) := by
  simp only [B, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, h]

theorem B_map (op : α → α → α) (op' : β → β → β) (f : α → β) (h : ∀ x y, f (op x y) = op' (f x) (f y)) (a b : Multiset α) :
    (B op a b).map f = B op' (a.map f) (b.map f) := by
  simp only [B, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, h]
end gen

def mE (x y : ℤ × ℂ) : ℤ × ℂ := (x.1 + y.1, x.2 * y.2)

theorem tR_B (a b : Multiset (ℤ × ℂ)) : tR a b = B (fun x y => x + y) a b := rfl
theorem tensor_eq_bind_mul (a b : Multiset ℂ) : GeneralLinearForms.SatakeSystemBackground.ten a b = B (fun x y => x * y) a b := rfl

theorem pF_eq_map_entF (r : ℝ) (a : Multiset (ℕ × ℂ)) : pF r a = (weightMultiset a).map fun x => x.2 * (r : ℂ) ^ x.1 := by
  simp only [pF, weightMultiset, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => ?_
  rw [← Multiset.coe_range, Multiset.map_coe]
  rfl

theorem pF_sc_eq_map_mul (r : ℝ) (a : Multiset (ℕ × ℂ)) (z : ℂ) : pF r (sc a z) = (pF r a).map (· * z) := by
  simp only [pF, sc, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  simp only [seg, Multiset.map_coe, List.map_map, Function.comp_def]
  congr 2; funext i; ring

theorem eq_map_pF_of_fst_eq_zero (r : ℝ) (a : Multiset (ℕ × ℂ)) (h0 : ∀ x ∈ a, x.1 = 0) : a = (pF r a).map fun z => (0, z) := by
  rw [pF, Multiset.map_bind]
  symm
  calc _ = a.bind fun x => {id x} := Multiset.bind_congr fun x hx => by
          obtain ⟨x1, x2⟩ := x
          have e : x1 = 0 := h0 _ hx
          subst e
          simp [seg]
    _ = a := by rw [Multiset.bind_singleton, Multiset.map_id]

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.WeightMultisetClebschGordan → GeneralLinearForms.ConverseTheoremPreliminaries.ParameterListTensorRules := fun he => by
  have eB : ∀ a b, weightMultiset (tF a b) = B mE (weightMultiset a) (weightMultiset b) := he.2
  have mc : ∀ x y, mE x y = mE y x := fun x y => Prod.ext (add_comm _ _) (mul_comm _ _)
  have ma : ∀ x y z, mE (mE x y) z = mE x (mE y z) := fun x y z => Prod.ext (add_assoc _ _ _) (mul_assoc _ _ _)
  refine ⟨fun a b c => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a b c => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun ι s =>
    ⟨fun g b => Multiset.bind_assoc, fun g b => Multiset.bind_assoc⟩, fun r a b hr => ⟨?_, pF_eq_map_entF r a, pF_sc_eq_map_mul r a, eq_map_pF_of_fst_eq_zero r a⟩⟩
  · rw [tR_B, tR_B]; exact B_comm _ (fun x y => add_comm x y) a b
  · rw [tR_B, tR_B, tR_B, tR_B]; exact B_assoc _ (fun x y z => add_assoc x y z) a b c
  · exact Multiset.add_bind _ _ _
  · simp [tR]
  · simp [tR, Multiset.card_bind]
  · intro ha hb
    unfold IsSignSymmetricList at *
    rw [tR_B, B_map _ (fun x y => x + y) _ (fun x y => Prod.ext (by simp; ring) rfl), ha, hb]
  · intro y
    simp only [tR, shR, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun w _ => ?_
    exact Prod.ext (by simp) (by simp only [Prod.snd_add]; ring)
  · rw [tR_B, pR, B_map _ (fun x y => x + y) _ (fun x y => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)]; rfl
  · exact he.1 (by rw [eB, eB, B_comm _ mc])
  · exact he.1 (by rw [eB (tF a b), eB a b, eB a (tF b c), eB b c, B_assoc _ ma])
  · exact Multiset.add_bind _ _ _
  · simp [tF]
  · intro z
    simp only [tF, sc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun x _ => Multiset.bind_congr fun y _ => Multiset.map_congr rfl fun i _ => ?_
    exact Prod.ext rfl (mul_right_comm _ _ _)
  · intro x hx
    simp only [tF, Multiset.mem_bind, Multiset.mem_map] at hx
    obtain ⟨y, hy, y', hy', i, -, rfl⟩ := hx
    exact ⟨y, hy, y', hy', rfl, Nat.sub_le _ _⟩
  · have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [pF_eq_map_entF r (tF a b), eB, pF_eq_map_entF r a, pF_eq_map_entF r b, tensor_eq_bind_mul,
      B_map _ (fun x y => x * y) _ (fun x y => by simp only [mE]; rw [zpow_add₀ r0]; ring)]

end GeneralLinearForms.Proofs₂.MultisetPairingProducts
