import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CommutatorCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SeriesGrowthTranscendence
open scoped Matrix
section
variable {R S : Type} [CommRing R] [CommRing S] {h : ℕ}
def pairingCrossTerm (d w : Ix h → R) (i : Fin h) : R := (d (.inl i) - 1) * w (.inr i) - (d (.inr i) - 1) * w (.inl i)
def pairingCorrectionVector (d : Ix h → R) (i : Fin h) : Ix h → R := Sum.elim (fun j => (if i < j then 1 - d (.inr j) else 0) - if i = j then d (.inr j) else 0)
  fun j => (if i < j then d (.inl j) - 1 else 0) - if i = j then 1 else 0
def cocyclePairingMatrix (d d' : Ix h → R) : Matrix (Ix h) (Ix h) R := .of fun k j => (if k = j then d k.swap else 0) - (d' k - 1) * pairingCorrectionVector d (k.elim id id) j
theorem cocyclePairingMatrix_map (f : R →+* S) (d d' : Ix h → R) : (cocyclePairingMatrix d d').map f = cocyclePairingMatrix (f ∘ d) (f ∘ d') := by
  ext k (j | j) <;> simp [cocyclePairingMatrix, pairingCorrectionVector, apply_ite f]
theorem pairingCorrectionVector_dotProduct (d w : Ix h → R) (i : Fin h) : pairingCorrectionVector d i ⬝ᵥ w = (∑ j, if i < j then pairingCrossTerm d w j else 0) - (w (.inr i) + d (.inr i) * w (.inl i)) := by
  simp only [dotProduct, Fintype.sum_sum_type, pairingCorrectionVector, Sum.elim_inl, Sum.elim_inr, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul]
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, add_comm (w _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [pairingCrossTerm]; ring
  · simp
theorem sy_pairingMatrix_mulVec (d d' w w' : Ix h → R) : sy w' (cocyclePairingMatrix d d' *ᵥ w) =
    ∑ i, (d (.inl i) * w' (.inl i) * w (.inr i) - d (.inr i) * w' (.inr i) * w (.inl i) + pairingCrossTerm d' w' i * pairingCorrectionVector d i ⬝ᵥ w) := by
  have : ∀ k, (cocyclePairingMatrix d d' *ᵥ w) k = d k.swap * w k - (d' k - 1) * pairingCorrectionVector d (k.elim id id) ⬝ᵥ w := fun k => by
    simp only [Matrix.mulVec, dotProduct, cocyclePairingMatrix, Matrix.of_apply, Finset.mul_sum, sub_mul (ite _ _ _), Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [this, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, id, pairingCrossTerm]
  ring
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ c c' e : Q → ℂ_[p]} (H : HeisenbergCochainCondition O ψ c c' e)
include H
theorem cocycle_list_prod_eq_sum_of_character_eq_one {n : ℕ} (k : Fin n → O) (hk : ∀ i, ψ (k i) = 1) : c (List.ofFn k).prod = ∑ i, c (k i) ∧
    e (List.ofFn k).prod = ∑ i, (e (k i) + c' (k i) * ∑ j, if i < j then c (k j) else 0) := by
  induction n with
  | zero =>
    have a : c 1 = 0 := by simpa [H.1.2.2.1] using (H.1.2.2.2 1 O.one_mem 1 O.one_mem).2
    have b := H.2.2.2 1 O.one_mem 1 O.one_mem
    simpa [a] using b
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i => k i.succ) fun i => hk _
    rw [List.ofFn_succ, List.prod_cons, Subgroup.coe_mul, (H.1.2.2.2 _ (k 0).2 _ (Subtype.prop _)).2, H.2.2.2 _ (k 0).2 _ (Subtype.prop _), a, b, hk]
    simp only [Fin.sum_univ_succ, if_false, Fin.succ_pos, if_true, Fin.not_lt_zero, Fin.succ_lt_succ_iff, zero_add, one_mul, mul_one, true_and]
    ring
theorem corner_commutator_eq {a b : Q} (ha : a ∈ O) (hb : b ∈ O) : e (a * b * a⁻¹ * b⁻¹) = ψ a * c' a * c b - ψ b * c' b * c a - c' (a * b * a⁻¹ * b⁻¹) * (c b + ψ b * c a) := by
  have t := H.2.2.2 _ (O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb)) _ (O.mul_mem hb ha)
  rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, H.2.2.2 a ha b hb, H.2.2.2 b hb a ha, (H.1.2.2.2 b hb a ha).2, (cocycle_commutator_eq H.1 ha hb).1] at t
  linear_combination -t
end
theorem pairingMatrixExists_of_layer_properties (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.PairingMatrixExists := by
  intro p _ Y S O h x sx ch
  have W := (hB.2.1 p Y S O h x sx ch).1
  obtain ⟨-, z, hz, sf⟩ := sx
  obtain rfl : x = fun i => (z i).1 := funext hz
  refine ⟨cocyclePairingMatrix (fun i => ⟨_, W (z i)⟩) fun i => ⟨_, W (z i).1⁻¹⟩, fun ψ => ?_⟩
  have iv : ∀ i, ψ.1 (z i) * ψ.1 (z i).1⁻¹ = 1 := fun i => by
    rw [← (ψ.2.1.2.2.2 _ (z i).2 _ (O.inv_mem (z i).2)).1, mul_inv_cancel, ψ.2.1.2.2.1]
  have n0 : ∀ i, ψ.1 (z i) ≠ 0 := fun i => left_ne_zero_of_mul_eq_one (iv i)
  have m : (cocyclePairingMatrix (fun i => (⟨_, W (z i)⟩ : AnalyticFunctionAlgebra₂ p O)) fun i => ⟨_, W (z i).1⁻¹⟩).map (·.1 ψ) = cocyclePairingMatrix (fun i => ψ.1 (z i)) fun i => (ψ.1 (z i))⁻¹ :=
    (cocyclePairingMatrix_map ((Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val.toRingHom) _ _).trans (congrArg _ (funext fun i => eq_inv_of_mul_eq_one_right (iv i)))
  rw [m]
  refine ⟨fun o => ?_, fun w => ?_, fun c c' e H => ?_⟩
  · ext k j
    simp [cocyclePairingMatrix, o _ (z _).2, Matrix.one_apply]
  · rw [sy_pairingMatrix_mulVec, ← neg_eq_zero, sy, ← Finset.sum_neg_distrib, Finset.sum_congr rfl]
    intro i _
    have a := mul_inv_cancel₀ (n0 (.inl i))
    have b := mul_inv_cancel₀ (n0 (.inr i))
    simp only [pairingCrossTerm, Pi.sub_apply, Function.comp_apply, Pi.inv_apply, Pi.one_apply]
    linear_combination -w (.inr i) * a + w (.inl i) * b
  · have A := fun i => cocycle_commutator_eq H.1 (z (.inl i)).2 (z (.inr i)).2
    have B := fun i => (cocycle_commutator_eq H.2.1 (z (.inl i)).2 (z (.inr i)).2).2
    have P := (cocycle_list_prod_eq_sum_of_character_eq_one H (fun i => z (.inl i) * z (.inr i) * (z (.inl i))⁻¹ * (z (.inr i))⁻¹) fun i => (A i).1).2
    have o := (cocycle_list_prod_eq_sum_of_character_eq_one H (n := 0) Fin.elim0 fun i => i.elim0).2
    rw [show (List.ofFn fun i => z (.inl i) * z (.inr i) * (z (.inl i))⁻¹ * (z (.inr i))⁻¹).prod = (List.ofFn Fin.elim0).prod from sf.2.1, o, Finset.sum_of_isEmpty] at P
    rw [sy_pairingMatrix_mulVec]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans P.symm
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, corner_commutator_eq H (z _).2 (z _).2, (A _).2, B, pairingCorrectionVector_dotProduct, pairingCrossTerm, Function.comp_apply, Pi.inv_apply]
    ring
end ProPGrothendieck.HyperbolicCurves
