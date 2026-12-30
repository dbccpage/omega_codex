import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedCellOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BruhatParabolicDoubleCosets

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace GeometricLemmaExponents
open ParabolicInducedRepresentation
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k i j : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {e : Level v} {I : Adm v n} {x : I.V}
  {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {L : Place v} {c : ℂ}
theorem factor (hi : i ≤ m) (hj : j ≤ m') (hc : c ≠ 0) {y : τ.V ⊗[ℂ] τ'.V} (hy : y ≠ 0) (H : TensorProduct.map (τ.HeckeLinearMap₂ e L i) (τ'.HeckeLinearMap₂ e L j) y = c • y) :
    ∃ c₁ c₂, c = c₁ * c₂ ∧ τ.Exponent L i c₁ ∧ τ'.Exponent L j c₂ := by
  let E := Module.End.eigenspace (TensorProduct.map (τ.HeckeLinearMap₂ e L i) (τ'.HeckeLinearMap₂ e L j)) c
  have le : E ≤ leviFixed τ τ' e := fun y a => ((leviFixed τ τ' e).smul_mem_iff hc).1 <| by
    rw [← Module.End.mem_eigenspace_iff.1 a]
    clear a
    induction y with
    | tmul x x' => exact leviFixed_eq τ τ' e ▸ ⟨⟨_, τ.T_fixed e L i x⟩ ⊗ₜ ⟨_, τ'.T_fixed e L j x'⟩, by simp⟩
    | add _ _ a b => rw [map_add]; exact add_mem a b
  have := Submodule.finiteDimensional_of_le le
  have : Nontrivial E := nontrivial_of_ne ⟨y, Module.End.mem_eigenspace_iff.2 H⟩ 0 fun a => hy (congrArg Subtype.val a)
  have st : ∀ y ∈ E, TensorProduct.map (τ.HeckeLinearMap₂ e L i) 1 y ∈ E := fun y a => Module.End.mem_eigenspace_iff.2 <| by
    rw [← map_smul, ← Module.End.mem_eigenspace_iff.1 a, ← Module.End.mul_apply, ← Module.End.mul_apply, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one]
  obtain ⟨c₁, a⟩ := Module.End.exists_eigenvalue ((TensorProduct.map (τ.HeckeLinearMap₂ e L i) 1).restrict st)
  obtain ⟨⟨y, b⟩, a⟩ := a.exists_hasEigenvector
  have hy : y ≠ 0 := fun d => a.2 (Subtype.ext d)
  have a : TensorProduct.map (τ.HeckeLinearMap₂ e L i) 1 y = c₁ • y := congrArg Subtype.val a.apply_eq_smul
  have b : c₁ • TensorProduct.map 1 (τ'.HeckeLinearMap₂ e L j) y = c • y := by
    rw [← map_smul, ← a, ← Module.End.mul_apply, ← TensorProduct.map_mul, one_mul, mul_one, Module.End.mem_eigenspace_iff.1 b]
  have h₁ : c₁ ≠ 0 := fun d => smul_ne_zero hc hy (by rw [← b, d, zero_smul])
  obtain ⟨l, hl⟩ := exists_contractRight hy
  obtain ⟨l', hl'⟩ := exists_contractLeft hy
  refine ⟨c₁, c₁⁻¹ * c, (mul_inv_cancel_left₀ h₁ c).symm, ⟨hi, e, _, h₁, hl, ?_⟩, hj, e, _, mul_ne_zero (inv_ne_zero h₁) hc, hl', ?_⟩
  · rw [← map_smul, ← a, contractRight_map, Adm.heckeLinearMap_apply₂]; rfl
  · rw [← map_smul, mul_smul, ← b, inv_smul_smul₀ h₁, contractLeft_map, Adm.heckeLinearMap_apply₂]; rfl
theorem rank_drop (hi : i ≤ m) (hj : m + j ≤ n) {z : Blk n (i + j) → kv v} {p} (hp : Fourth m i j p) (hz : ‖e.1‖⁻¹ < ‖z p‖) :
    ∃ κ ∈ e.grp n, cornerRank m (i + j) (shuffleElement v hi hj * uni z * κ) < j := by
  obtain ⟨⟨α, β⟩, c⟩ := p
  obtain ⟨d, d'⟩ := hp
  dsimp only at c d d'
  have p := norm_pos_iff.2 e.2.1
  have p' := (inv_pos.2 p).trans hz
  have ne : β ≠ α := fun a => by omega
  let t := (z ⟨(α, β), c⟩)⁻¹
  let f : Fin j ↪ Fin n := ⟨fun a => ⟨m + a, by omega⟩, fun a b w => by simpa [Fin.ext_iff] using w⟩
  refine ⟨⟨transvection β α (-t), transvection β α t, by simp [transvection_mul_transvection_same _ _ ne], by simp [transvection_mul_transvection_same _ _ ne]⟩,
    Level.mem_grp.2 fun a b => ?_, (cornerRank_le_card ((Finset.univ.map f).erase (f ⟨α - i, by omega⟩))
      fun a ha ma b hb => ?_).trans_lt ((Finset.card_erase_lt_of_mem (Finset.mem_map_of_mem f (Finset.mem_univ _))).trans_eq (by simp))⟩
  · simp only [transvection, add_sub_cancel_left, single, of_apply]
    split_ifs
    · rw [norm_neg, norm_inv]; exact (inv_lt_of_inv_lt₀ p hz).le
    · simp
  · have r := shufflePerm_val hi hj a
    have s : shufflePerm hi hj a = α ∨ m + j ≤ (shufflePerm hi hj a).val := by
      by_contra! u
      refine ha (Finset.mem_erase.2 ⟨fun w => u.1 (Fin.ext ?_), Finset.mem_map.2 ⟨⟨a - m, ?_⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le ma)⟩⟩)
      · have : a.val = m + (α - i) := congrArg Fin.val w
        split_ifs at r <;> omega
      · split_ifs at r <;> omega
    rw [mul_assoc, shuffleElement, permUnit_mul_apply, Units.val_mul]
    generalize shufflePerm hi hj a = a' at s
    obtain rfl | u := eq_or_ne b α
    · rw [mul_transvection_apply_same, uni_apply, uni_apply, dite_eq_right (by omega)]
      obtain rfl | s := s
      · rw [dite_eq_left c, ite_eq_left rfl, neg_mul, inv_mul_cancel₀ (norm_pos_iff.1 p'), add_neg_cancel]
      · rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero]
    · rw [mul_transvection_apply_of_ne _ _ _ _ u, uni_apply, dite_eq_right (by omega), ite_eq_right (by omega)]
theorem outside (H : I.IsInduced h τ τ' ℓ) (hi : i ≤ m) (hj : m + j ≤ n) (E : I.Eigenvector L (i + j) c e x) (h0 : ∀ g, cornerRank m (i + j) g < j → ℓ (I.ρ g x) = 0)
    (z : Blk n (i + j) → kv v) (hz : ‖e.1‖ < ‖res (Fourth m i j) z‖) : ℓ (I.ρ (shuffleElement v hi hj * uni z) x) = 0 := by
  have p := norm_pos_iff.2 e.2.1
  have p' := norm_pos_iff.2 L.ϖ.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos (p.trans hz) p) (norm_unif_lt L.unif)
  induction N generalizing z with
  | zero =>
    rw [pow_zero, ← div_lt_iff₀ p, one_div, ← not_le, pi_norm_le_iff_of_nonneg (inv_pos.2 p).le, not_forall] at hN
    obtain ⟨s, hs⟩ := hN
    obtain ⟨κ, a, b⟩ := rank_drop hi hj s.2 (not_le.1 hs)
    rw [← h0 _ b, rep_mul _ κ, E.fixed κ a]
  | succ N ih =>
    have := T_outside (L := L) H hi hj rfl E.fixed hz fun z' t => ih z' (t ▸ hz.trans_le (le_div_self (norm_nonneg _) p' (norm_unif_lt L.unif).le))
      (by rwa [t, div_mul_eq_mul_div, lt_div_iff₀ p', ← pow_succ])
    rwa [E.2.2, map_smul, map_smul, smul_eq_zero_iff_right E.1] at this
theorem move (E : I.Eigenvector L k c e x) {κ} (a : κ ∈ KO v n) (b : κ ∈ diagBlocks k) : I.Eigenvector L k c e (I.ρ κ x) :=
  ⟨E.1, rep_ne_zero κ E.2.1, by rw [← map_smul, ← E.2.2, I.T_eq, I.T_eq, map_smul, I.move_avg e a, ← rep_mul, ← rep_mul, dia_mul_comm_of_mem_diagBlocks b]⟩
end GeometricLemmaExponents

open ParabolicInducedRepresentation GeometricLemmaExponents in
theorem s_geometric {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_geometric L := by
  intro n m m' h I τ τ' ℓ k c e x H hk E
  obtain ⟨g, hg, min⟩ := exists_minimalFor_of_wellFoundedLT _ (cornerRank m k) (H.exists_ne E.2.1)
  obtain ⟨i, hi, hj, ij, y, a, b, w, d, hw, _, ⟨z, rfl⟩, κ, o, o', rfl⟩ := s_bruhat v n m m' h k g hk
  generalize r : cornerRank m k (y * w * uni z * κ) = j at *
  subst ij
  have hj' : m + j ≤ n := by omega
  obtain rfl := eq_shuf_of_val_eq_shuffle hi hj' hw
  have E' := move E o o'
  have out := outside H hi hj' E' fun g s => by_contra fun t => by
    have u : cornerRank m (i + j) (g * κ) < j := by rwa [cornerRank_right (mem_diagBlocks.1 o').1]
    exact u.not_ge (min (by rwa [← rep_mul] at t) u.le)
  have nz : ℓ (I.ρ (shuffleElement v hi hj' * uni z) (I.ρ κ x)) ≠ 0 := fun s => hg (by rw [rep_mul, mul_assoc]; exact (H.equivariant_functional_comp_action _).zero d.parab s)
  have nw : ℓ (I.ρ (shuffleElement v hi hj') (I.ρ κ x)) ≠ 0 := fun s => by
    obtain ⟨a, b, -, u⟩ := value_res (e := e) H hi hj' (res_extendBlockByZero _ (res (Fourth m i j) z)).symm
    exact nz (by rw [u, rep_mul, E'.fixed _ (uni_mem_grp.2 ((norm_extendBlockByZero_le ..).trans (not_lt.1 fun t => nz (out z t)))), s, map_zero])
  obtain ⟨c₁, c₂, s, t, u⟩ := factor hi hj E.1 nw ((T_centre H hi hj' rfl E'.fixed out).symm.trans (by rw [E'.2.2, map_smul, map_smul]))
  refine ⟨i, j, c₁, c₂, rfl, s, t, u, fun p p' => Nat.pos_of_ne_zero fun p'' => hg ?_⟩
  obtain ⟨a, b, d⟩ := exists_blocks h (mem_parab.2 fun a b s t => cornerRank_eq_zero.1 (r.trans p'') a b t (s.trans_eq p.symm))
  rw [H.jacquet _ _ _ _ d, p', map_zero]

end GeneralLinearForms.LocalBijection
