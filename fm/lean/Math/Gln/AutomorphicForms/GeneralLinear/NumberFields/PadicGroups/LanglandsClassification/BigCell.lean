import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BlockDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

namespace LowerRadicalCell
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k : ℕ}

theorem stable {F : Type} [Field F] (h : m + m' = n) (g : GL (Fin n) F) (H : ∀ a b, (g⁻¹.val * shift F n * g.val) (lo h a) (hi h b) = 0) (a b) : g.val (lo h a) (hi h b) = 0 := by
  obtain ⟨Θ, e⟩ : ∃ Θ, g⁻¹.val * shift F n * g.val = Θ := ⟨_, rfl⟩
  have e1 : shift F n * g.val.submatrix id (hi h) = g.val.submatrix id (hi h) * Θ.submatrix (hi h) (hi h) := Matrix.ext fun r c => by
    refine (congrFun₂ (show shift F n * g.val = g.val * Θ by simp [← e, ← mul_assoc]) r (hi h c)).trans ?_
    rw [e] at H
    simp [mul_apply, sum_lo_hi h, H]
  have e2 (j : ℕ) : shift F n ^ j * g.val.submatrix id (hi h) = g.val.submatrix id (hi h) * Θ.submatrix (hi h) (hi h) ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have e3 : g⁻¹.val.submatrix (hi h) id * g.val.submatrix id (hi h) = 1 := Matrix.ext fun r c => (congrFun₂ g.inv_val _ _).trans (by simp [one_apply])
  have nil : IsNilpotent (Θ.submatrix (hi h) (hi h)) := ⟨n, by
    rw [← Matrix.one_mul (_ ^ n), ← e3, Matrix.mul_assoc, ← e2, show shift F n ^ n = 0 from Matrix.ext fun r c => by rw [Howe.shift_pow, ite_eq_right (by omega)]; rfl]; simp⟩
  have e4 := (Θ.submatrix (hi h) (hi h)).aeval_self_charpoly
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent nil).eq_zero, map_pow, Polynomial.aeval_X, Fintype.card_fin] at e4
  have := congrFun₂ (e2 m') ⟨a + m', by omega⟩ b
  rw [e4, mul_apply, Finset.sum_eq_single (lo h a)] at this
  · simpa [Howe.shift_pow] using this
  · intro c _ hc; rw [Howe.shift_pow, ite_eq_right fun d => hc (Fin.ext (by simpa using d.symm)), zero_mul]
  · simp
theorem stable_mod (h : m + m' = n) {κ : GLv v n} (hκ : κ ∈ KO v n) (H : ∀ a b, ‖(κ⁻¹.val * shift (kv v) n * κ.val) (lo h a) (hi h b)‖ < 1) (a b) : ‖κ.val (lo h a) (hi h b)‖ < 1 := by
  obtain ⟨o, rfl⟩ := hκ
  have e {F : Type} [Field F] (f : v.adicCompletionIntegers K →+* F) :
      (GeneralLinearGroup.map f o)⁻¹.val * shift F n * (GeneralLinearGroup.map f o).val = (o⁻¹.val * shift _ n * o.val).map f := by
    rw [Matrix.map_mul, Matrix.map_mul]; congr 2; ext; simp [shift, apply_ite f]
  simp only [e, Valued.toNormedField.norm_lt_one_iff] at H ⊢
  exact (Proofs₂.CompletedIntegersResidueField.res_zero v _).1 (stable h (GeneralLinearGroup.map (IsLocalRing.residue _) o) (fun a b => by rw [e]; exact (Proofs₂.CompletedIntegersResidueField.res_zero v _).2 (H a b)) a b)
theorem near {e : Level v} {κ : GLv v n} (hκ : κ ∈ KO v n) (H : ∀ a b : Fin n, a.val < k → k ≤ b.val → ‖κ.val a b‖ ≤ ‖e.1‖) : ∃ o ∈ e.grp n, o * κ ∈ parabBar k := by
  obtain ⟨o, a, b⟩ := exists_Kl e.2.2 (x := 1 - blk (fun p : Blk n k => κ.val p.1.1 p.1.2) * κ⁻¹.val) fun r c => by
    simpa using entry_mul (norm_nonneg e.1) zero_le_one ((blk_le (norm_nonneg _)).2 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => H _ _ p.2.1 p.2.2)) (mem_integralGL_iff_norm_det_eq_one.1 (inv_mem hκ)).1 r c
  exact ⟨o, a, mem_parabBar.2 fun r c d f => by simp [b, sub_mul, blk, d, f]⟩
theorem compact (e : Level v) {p : GLv v n} (hp : p ∈ parabBar k) :
    ∃ Ω : Set (GLv v n), Ω ⊆ lower k ∧ IsCompact Ω ∧ ∀ κ ∈ e.grp n, ∃ u ∈ upper k, ∃ y ∈ diagBlocks k, ∃ u' ∈ Ω, κ * p = u * y * u' := by
  obtain ⟨d, d1, -, d2, -⟩ := parabBar_split hp
  refine ⟨(fun u => d⁻¹ * u * d⁻¹⁻¹ * (d⁻¹ * p)) '' (e.grp n ∩ lower k), ?_, ((e.isCompact n).inter_right isClosed_lower).image (by fun_prop), fun κ hκ => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (lowerGrp k).mul_mem (lower_conj (inv_mem (mem_diagBlocks.1 d1).2) hu.2) d2
  · obtain ⟨u, a, b⟩ := grp_split k hκ
    have c := Level.mul_mem (Level.inv_mem a.1) hκ
    obtain ⟨y, y1, -, y2, -, y3⟩ := parabBar_split b
    exact ⟨u, a.2, _, (leviGrp k).mul_mem y1 d1, _, ⟨_, ⟨Level.mul_mem (Level.inv_mem (y3 e c)) c, y2⟩, rfl⟩, by group⟩
end LowerRadicalCell

open LowerRadicalCell in
theorem s_cell {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_cell L := fun n k c e g S => or_iff_not_imp_left.2 fun H => by
  obtain ⟨κ, hκ, p, hp, rfl⟩ := iwasawa_parabBar' k g
  let E : Level v := ⟨L.ϖ, L.ϖ.ne_zero, norm_unif_lt L.unif⟩
  have small {x : kv v} (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖E.1‖ := by simpa using norm_le_unif L.unif (x' := 1) (by simpa using hx)
  obtain ⟨o, ho, ho'⟩ := near (e := E) (k := k) hκ fun a b ha hb => by
    have h := Nat.add_sub_cancel' (hb.trans b.2.le)
    refine small ((show hi h ⟨b - k, by omega⟩ = b from Fin.ext (Nat.add_sub_cancel' hb)) ▸ stable_mod h hκ (fun r s => ((S.ker _).1 fun x hx => ?_).trans_lt S.1) ⟨a, ha⟩ _)
    obtain ⟨u, u1, u2⟩ := exists_Kl S.1 (x := 1 + single (hi h s) (lo h r) x) fun i j => by
      rw [add_sub_cancel_left, single_apply]; split_ifs <;> simp [hx]
    have u3 : u ∈ lower k := mem_lower.2 fun i j d => by
      rw [u2, Matrix.add_apply, single_apply, ite_eq_right, add_zero, one_apply]
      rintro ⟨rfl, rfl⟩; simp at d
    have u4 : κ * p * (p⁻¹ * u * p⁻¹⁻¹) * (κ * p)⁻¹ = κ * u * κ⁻¹ := by group
    by_contra d
    refine H ⟨_, lower_conj (inv_mem hp) u3, u4 ▸ Kl_conj hκ u1, ?_⟩
    have t := sup_one (R := kv v) (n := n)
    rw [sup_eq_trace, Units.val_one, mul_one] at t
    rwa [u4, sup_eq_trace, Units.val_mul, Units.val_mul, u2, mul_add, add_mul, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_add, mul_one, trace_add, t, zero_add,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, trace_mul_single, op_smul_eq_mul, mul_comm _ x]
  obtain ⟨Ω, a, b, d⟩ := compact E (mul_mem ho' hp)
  exact ⟨Ω, a, b, fun y hy => by simpa only [mul_assoc, inv_mul_cancel_left] using d _ (Level.mul_mem (Kl_mono (small S.1) hy) (Level.inv_mem ho))⟩

end GeneralLinearForms.LocalBijection
