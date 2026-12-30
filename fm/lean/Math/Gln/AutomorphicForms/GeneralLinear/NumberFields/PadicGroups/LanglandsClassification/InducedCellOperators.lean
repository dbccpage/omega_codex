import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.FrobeniusReciprocity

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k i j : ℕ} {h : m + m' = n} {τ : Irr v m} {τ' : Irr v m'} {e : Level v} {I : Adm v n} {x : I.V}
  {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {L : Place v}

namespace ParabolicInducedRepresentation
section
variable (P : Blk n k → Prop)
def res (z : Blk n k → kv v) : Subtype P → kv v := fun p => z p.1
def extendBlockByZero (t : Subtype P → kv v) : Blk n k → kv v := fun p => if c : P p then t ⟨p, c⟩ else 0
theorem res_extendBlockByZero (t : Subtype P → kv v) : res P (extendBlockByZero P t) = t := funext fun p => dite_eq_left p.2
theorem norm_res (z : Blk n k → kv v) : ‖res P z‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm z p.1
theorem norm_extendBlockByZero_le (t : Subtype P → kv v) : ‖extendBlockByZero P t‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => by
  unfold extendBlockByZero; split_ifs
  exacts [norm_le_pi_norm t _, by simp]
theorem compact_upper (e : Level v) : IsCompact ((e.sub n ⊓ upperGrp k : Subgroup (GLv v n)) : Set (GLv v n)) := e.compact_inf isClosed_upper
variable {J : Type} [AddCommGroup J] [Module ℂ J] (Λ : I.V →ₗ[ℂ] J) {y : J}
theorem apply_mean_upper (H : ∀ z : Blk n k → kv v, ‖z‖ ≤ ‖e.1‖ → Λ (I.ρ (uni z) x) = y) : Λ (I.mean (e.sub n ⊓ upperGrp k) x) = y :=
  apply_mean_const I.smooth (compact_upper e) Λ (by rintro _ ⟨a, z, rfl⟩; exact H z (uni_mem_grp.1 a))
theorem apply_mean_ball (H : ∀ z, ‖z‖ ≤ ‖e.1‖ → Λ (I.ρ (uni z) x) = if ‖res P z‖ ≤ ‖L.ϖ.val‖ * ‖e.1‖ then y else 0) :
    (q v : ℂ) ^ Fintype.card (Subtype P) • Λ (I.mean (e.sub n ⊓ upperGrp k) x) = y := by
  obtain ⟨S, a, b, c⟩ := exists_ball_reps L.unif (Subtype P) e.2.1
  have d s (hs : s ∈ S) : ‖-extendBlockByZero P s‖ ≤ ‖e.1‖ := by rw [norm_neg]; exact (norm_extendBlockByZero_le P s).trans (b s hs)
  refine Eq.trans ?_ (apply_mean_upper (k := k) (e := e) (x := x) (∑ s ∈ S, Λ ∘ₗ I.ρ (uni (-extendBlockByZero P s))) fun z hz => ?_)
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_congr rfl fun s hs => congrArg Λ (mean_fixed I.smooth (compact_upper e) x _ ⟨uni_mem_grp.2 (d s hs), uni_mem_upper _⟩),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, ← ofReal_pow, ← a, ofReal_natCast]
  · obtain ⟨s, ⟨hs, p⟩, u⟩ := c _ ((norm_res P z).trans hz)
    have t s (hs : s ∈ S) : (Λ ∘ₗ I.ρ (uni (-extendBlockByZero P s))) (I.ρ (uni z) x) = if ‖res P z - s‖ ≤ ‖L.ϖ.val‖ * ‖e.1‖ then y else 0 := by
      rw [LinearMap.comp_apply, ← rep_mul, ← uni_add, H _ ((IsUltrametricDist.norm_add_le_max ..).trans (max_le (d s hs) hz)), neg_add_eq_sub,
        show res P (z - extendBlockByZero P s) = res P z - res P (extendBlockByZero P s) from rfl, res_extendBlockByZero]
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem s hs fun s' a b => by rw [t _ a, ite_eq_right fun c => b (u _ ⟨a, c⟩)], t s hs, ite_eq_left p]
end
theorem T_upper (hx : Fixed I.ρ (e.grp n) x) : I.T L k e x = half v n k • I.mean (e.sub n ⊓ upperGrp k) (I.ρ (blockScalarDiagonal k L.ϖ) x) := by
  rw [I.T_eq]
  refine congrArg _ (mean_eq_of_split I.smooth (e.compact n) (compact_upper e) inf_le_left fun κ a => ?_)
  obtain ⟨u, b, c⟩ := grp_split k a
  have := hx _ (grp_parabBar_conj (norm_unif_lt L.unif).le 1 (Level.mul_mem (Level.inv_mem b.1) a) c)
  refine ⟨u, b, ?_⟩
  rw [← this, ← rep_mul, ← rep_mul, this, ← rep_mul]
  congr 2; group

variable (m i j) in
def Fourth (p : Blk n k) : Prop := i ≤ p.1.1.val ∧ p.1.2.val < m + j
theorem card_fourth (hi : i ≤ m) (hj : m + j ≤ n) : Fintype.card (Subtype (Fourth (n := n) (k := i + j) m i j)) = j * (m - i) := by
  rw [← Fintype.card_fin j, ← Fintype.card_fin (m - i), ← Fintype.card_prod, Fintype.card_fin]
  exact Fintype.card_congr
    { toFun p := (⟨p.1.1.1 - i, by have := p.1.2.1; have := p.2.1; omega⟩, ⟨p.1.1.2 - (i + j), by have := p.1.2.2; have := p.2.2; omega⟩)
      invFun p := ⟨⟨(⟨p.1 + i, by omega⟩, ⟨p.2 + (i + j), by omega⟩), by dsimp only; omega⟩, by dsimp only [Fourth]; omega⟩
      left_inv p := Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (Nat.sub_add_cancel p.2.1)) (Fin.ext (Nat.sub_add_cancel p.1.2.2))))
      right_inv p := by simp }
theorem scalar (h : m + m' = n) (hi : i ≤ m) (hj : j ≤ m') :
    half v n (i + j) * sqrtDelta (blockScalarDiagonal i L.ϖ : GLv v m) (blockScalarDiagonal j L.ϖ : GLv v m') = (q v : ℂ) ^ (j * (m - i)) * (half v m i * half v m' j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
  have s : ((√(q v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 q_pos).ne'
  have t : (q v : ℂ) = ((√(q v) : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt q_pos.le]
  rw [sqrtDelta_dia_uniformizer L.unif hi hj, t, half, half, half, show n - (i + j) = a + b by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← pow_mul, ← pow_add, ← pow_add,
    ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ s]
  congr 1; push_cast; ring

variable (H : I.IsInduced h τ τ' ℓ) (hi : i ≤ m) (hj : m + j ≤ n)
include H
theorem value_res {z z' : Blk n (i + j) → kv v} (c : res (Fourth m i j) z = res (Fourth m i j) z') : ∃ a b, (‖z - z'‖ ≤ ‖e.1‖ → a ∈ e.grp m ∧ b ∈ e.grp m') ∧
    ∀ x, ℓ (I.ρ (shuffleElement v hi hj * uni z) x) = levi τ τ' a b (ℓ (I.ρ (shuffleElement v hi hj * uni z') x)) := by
  obtain ⟨a, -, b, -, d⟩ := exists_blocks_shuffle_conj_uni h hi hj (z - z') fun p s t => sub_eq_zero.2 (congrFun c ⟨p, s, t⟩)
  refine ⟨a, b, fun s => d.grp ((Level.conj_iff (shuffle_mem_KO hi hj)).1 (uni_mem_grp.2 s)), fun x => ?_⟩
  rw [← H.jacquet _ _ _ _ d, ← rep_mul, sub_eq_add_neg, uni_add, uni_neg]
  congr 3; group
theorem value_partialScalar_eq_normalisedLeviAction (z : Blk n (i + j) → kv v) (t : (kv v)ˣ) :
    ℓ (I.ρ (shuffleElement v hi hj * uni z) (I.ρ (blockScalarDiagonal (i + j) t) x)) = levi τ τ' (blockScalarDiagonal i t) (blockScalarDiagonal j t) (ℓ (I.ρ (shuffleElement v hi hj * uni (t⁻¹.val • z)) x)) := by
  rw [← H.jacquet _ _ _ _ (blocks_bd h _ _), ← shuffle_conj_dia h hi hj, ← partialScalar_conj_unipotentBlock, partialScalar_inv, ← rep_mul, ← rep_mul]
  congr 3; group
omit H in
theorem norm_res_smul (P : Blk n k → Prop) (z : Blk n k → kv v) (t : (kv v)ˣ) : ‖res P (t⁻¹.val • z)‖ = ‖res P z‖ / ‖t.val‖ :=
  (norm_smul t⁻¹.val (res P z)).trans (by rw [Units.val_inv_eq_inv_val, norm_inv, inv_mul_eq_div])
theorem T_outside (hk : i + j = k) (hx : Fixed I.ρ (e.grp n) x) {z : Blk n k → kv v} (hz : ‖e.1‖ < ‖res (Fourth m i j) z‖)
    (c : ∀ z' : Blk n k → kv v, ‖res (Fourth m i j) z'‖ = ‖res (Fourth m i j) z‖ / ‖L.ϖ.val‖ → ℓ (I.ρ (shuffleElement v hi hj * uni z') x) = 0) :
    ℓ (I.ρ (shuffleElement v hi hj * uni z) (I.T L k e x)) = 0 := by
  subst hk
  rw [T_upper hx, map_smul, map_smul]
  refine smul_eq_zero_of_right _ (apply_mean_upper (ℓ ∘ₗ I.ρ _) fun z' d => ?_)
  have d := ((norm_res (Fourth m i j) z').trans d).trans_lt hz
  rw [LinearMap.comp_apply, ← rep_mul, mul_assoc, ← uni_add, value_partialScalar_eq_normalisedLeviAction H, c _ _, map_zero]
  rw [norm_res_smul, ← max_eq_left d.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm d.ne']; rfl
theorem T_centre (hk : i + j = k) (hx : Fixed I.ρ (e.grp n) x) (c : ∀ z : Blk n k → kv v, ‖e.1‖ < ‖res (Fourth m i j) z‖ → ℓ (I.ρ (shuffleElement v hi hj * uni z) x) = 0) :
    ℓ (I.ρ (shuffleElement v hi hj) (I.T L k e x)) = TensorProduct.map (τ.HeckeLinearMap₂ e L i) (τ'.HeckeLinearMap₂ e L j) (ℓ (I.ρ (shuffleElement v hi hj) x)) := by
  subst hk
  have s := smooth_leviRep τ τ'
  have hC : IsCompact ((e.sub m).prod (e.sub m') : Set (GLv v m × GLv v m')) := (e.compact m).prod (e.compact m')
  have p : 0 < ‖L.ϖ.val‖ := norm_pos_iff.2 L.ϖ.ne_zero
  have := apply_mean_ball (L := L) (e := e) (x := I.ρ (blockScalarDiagonal (i + j) L.ϖ) x) (Fourth (k := i + j) m i j) (mean (leviRep τ τ') ((e.sub m).prod (e.sub m')) ∘ₗ ℓ ∘ₗ I.ρ (shuffleElement v hi hj))
    (y := mean (leviRep τ τ') ((e.sub m).prod (e.sub m')) (levi τ τ' (blockScalarDiagonal i L.ϖ) (blockScalarDiagonal j L.ϖ) (ℓ (I.ρ (shuffleElement v hi hj) x)))) fun z hz => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rep_mul]
      split_ifs with d
      · obtain ⟨a, b, t, u⟩ := value_res (e := e) H hi hj (res_extendBlockByZero _ (res (Fourth m i j) z)).symm
        have t := t (sub_eq_add_neg z _ ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le hz ((norm_neg _).trans_le ((norm_extendBlockByZero_le ..).trans ((norm_res ..).trans hz)))))
        rw [u, ← leviRep_apply, mean_move s hC (κ := (a, b)) t, value_partialScalar_eq_normalisedLeviAction H, rep_mul, hx _ (uni_mem_grp.2 _)]
        rw [norm_smul, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ p]
        exact (norm_extendBlockByZero_le ..).trans d
      · rw [value_partialScalar_eq_normalisedLeviAction H, c _ _, map_zero, map_zero]
        rwa [norm_res_smul, lt_div_iff₀' p, ← not_le]
  refine smul_right_injective _ (pow_ne_zero (j * (m - i)) (ofReal_ne_zero.2 (q_pos (v := v)).ne')) ?_
  rw [card_fourth hi hj, LinearMap.comp_apply, LinearMap.comp_apply] at this
  dsimp only
  rw [← mean_of_fixed s hC (H.value_mem (I.T_fixed e L _ x) (shuffle_mem_KO hi hj)), T_upper hx, map_smul, map_smul, map_smul, smul_comm, this,
    mean_leviRep τ τ' (e.compact m) (e.compact m') e.level_le_maximalCompact e.level_le_maximalCompact, levi_eq, LinearMap.smul_apply, map_smul, smul_smul, scalar h hi (by omega), mul_smul, mul_smul,
    Adm.HeckeLinearMap₂, Adm.HeckeLinearMap₂, TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_mul]
  rfl
end ParabolicInducedRepresentation

end GeneralLinearForms.LocalBijection
