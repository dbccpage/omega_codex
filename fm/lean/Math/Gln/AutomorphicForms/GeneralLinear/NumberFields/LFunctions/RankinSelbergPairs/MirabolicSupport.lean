import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedSupports

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)

namespace Mirabolic
open Localised
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {L : Place v} {c e : (kv v)ˣ} {H : GLv v n → ℂ}
theorem exists_uni {x : Matrix (Fin n) (Fin n) (kv v)} (h : ∀ a b, b ≤ a → x a b = 0) : ∃ u : GLv v n, Uni u ∧ u.val = 1 + x := by
  have U : WeightedShifting.Unipotent (of.symm (1 + x)) := fun a b k => by simp [h a b k, one_apply]
  have E : (WeightedShifting.gl (of.symm (1 + x))).val = 1 + x := WeightedShifting.mx_gl_of_det_ne_zero (by rw [U.det]; exact one_ne_zero)
  exact ⟨_, fun a b k => by rw [E]; exact U a b k, E⟩
theorem exists_col {i j : Fin n} (hj : i.val + 1 = j.val) {x : Fin n → kv v} (h : ∀ a, j ≤ a → x a = 0) :
    ∃ u : GLv v n, Uni u ∧ u.val = 1 + vecMulVec x (Pi.single j 1) ∧ sup 0 u = x i := by
  obtain ⟨u, h1, h2⟩ := exists_uni (x := vecMulVec x (Pi.single j 1)) fun a b k => by
    by_cases e : b = j
    · simp [vecMulVec_apply, h a (e ▸ k)]
    · simp [vecMulVec_apply, e]
  refine ⟨u, h1, h2, ?_⟩
  rw [sup_eq_trace, h2, mul_add, mul_one, trace_add, trace_shift, zero_add, mul_vecMulVec, trace_vecMulVec, dotProduct_single, mul_one]
  simp [mulVec, dotProduct, shift, ← hj, Fin.val_inj]
theorem core (hs : L.Scale c e) (h1 : Left (L.ψ.mulShift c) H) (h2 : ∀ g, ∀ k ∈ PrincipalCongruenceSubgroup₉ v n e.val, Uni k → H (g * k) = L.ψ.mulShift c (sup 0 k) * H g)
    (h3 : ∀ g, ∀ k ∈ PrincipalCongruenceSubgroup₉ v n e.val, H g = 0 → H (g * k) = 0) (p : ℕ) : p ≤ n - 1 → ∀ g : GLv v n, (∀ a : Fin n, p ≤ a.val → g.val a = Pi.single a 1) → H g ≠ 0 → g ∈ coset e 1 := by
  induction p with
  | zero => exact fun _ g hg _ => ⟨g, fun a b _ => by simp [hg a, Pi.single_apply, eq_comm], 1, (congr v n e.val).one_mem, by simp⟩
  | succ p ih =>
    intro hp g hg h0
    let i : Fin n := ⟨p, by omega⟩
    let j : Fin n := ⟨p + 1, by omega⟩
    have A (b : Fin n) (hb : b ≤ i) : ‖(g.val - 1) i b‖ ≤ ‖e.val‖ := (hs.ker _).1 fun z hz => by
      have ne (a) (ha : j ≤ a) : a ≠ b := fun E => by have : p + 1 ≤ p := ha.trans (E ▸ hb); omega
      obtain ⟨k, k1, k2, k3⟩ := exists_col (i := i) (j := j) rfl (x := Pi.single b z) fun a ha => Pi.single_eq_of_ne (ne a ha) _
      obtain ⟨u, u1, u2, u3⟩ := exists_col (i := i) (j := j) rfl (x := g.val *ᵥ Pi.single b z) fun a ha => by
        simp [hg a ha, (ne a ha).symm]
      have E : u * g = g * k := Units.ext (by
        rw [Units.val_mul, Units.val_mul, u2, k2, add_mul, mul_add, mul_vecMulVec, vecMulVec_mul, single_one_vecMul, one_mul, mul_one, ← hg j le_rfl]; rfl)
      have := h1 u g u1
      rw [E, h2 g k ((mem_Kl hs.1).2 fun a a' => by
        rw [k2, add_sub_cancel_left, vecMulVec_apply, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp [hz]) k1, k3, u3] at this
      have := mul_right_cancel₀ h0 this
      refine mul_right_cancel₀ (char_ne (L.ψ.mulShift c) ((Pi.single b z : Fin n → kv v) i)) ?_
      rw [one_mul, ← AddChar.mulShift_apply, ← AddChar.map_add_eq_mul, this]
      congr 1
      simp only [mulVec_single, Matrix.sub_apply, one_apply, Pi.single_apply]
      split_ifs <;> simp [mul_sub, mul_comm]
    obtain ⟨k, k1, k2⟩ := exists_Kl hs.1 (x := 1 + vecMulVec (Pi.single i 1) fun b => if b ≤ i then (g.val - 1) i b else 0) fun a b => by
      rw [add_sub_cancel_left, vecMulVec_apply, Pi.single_apply]
      split_ifs with _ h <;> simp [← Matrix.sub_apply, -Matrix.sub_apply, A b, *]
    obtain ⟨w, w1, w2⟩ := exists_uni (x := vecMulVec (Pi.single i 1) fun b => if b ≤ i then 0 else -g.val i b) fun a b h => by
      rw [vecMulVec_apply, Pi.single_apply]
      split_ifs with h1 h2 <;> simp
      exact (h2 (h1 ▸ h)).elim
    have V : (fun b => if b ≤ i then 0 else -g.val i b) ᵥ* g.val = (fun b => if b ≤ i then 0 else -g.val i b) ᵥ* 1 := funext fun b => by
      simp only [vecMul, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a ≤ i
      · simp [h]
      · simp [hg a (not_le.1 h), one_apply, Pi.single_apply, eq_comm]
    have B (a : Fin n) (ha : p ≤ a.val) : (w * g).val a = k.val a := by
      rw [Units.val_mul, w2, k2, add_mul, vecMulVec_mul, V, vecMul_one, one_mul]
      funext b
      by_cases h : a = i
      · subst h
        by_cases h' : b ≤ i
        · simp [vecMulVec_apply, h']
        · simp [vecMulVec_apply, h', one_apply_ne (not_le.1 h').ne]
      · have : a.val ≠ p := fun E => h (Fin.ext E)
        simp [vecMulVec_apply, h, hg a (by omega), one_apply, Pi.single_apply, eq_comm]
    obtain ⟨u, u1, k', k3, E⟩ := ih (by omega) (w * g * k⁻¹) (fun a ha => funext fun b => by
      have : (w * g * k⁻¹).val a b = (k * k⁻¹).val a b := by rw [Units.val_mul, Units.val_mul k, mul_apply, mul_apply, B a ha]
      simp [this, one_apply, Pi.single_apply, eq_comm]) fun E => by
      have := h3 _ k k1 E
      rw [inv_mul_cancel_right, h1 _ _ w1] at this
      exact mul_ne_zero (char_ne _ _) h0 this
    exact ⟨w⁻¹ * u, uni_mul (uni_inv w1) u1, k' * k, (congr v n e.val).mul_mem k3 k1, by rw [eq_inv_mul_of_mul_eq (eq_mul_of_mul_inv_eq E)]; group⟩
theorem last (hs : L.Scale c e) (hH : IsHowe (L.ψ.mulShift c) e H) {g : GLv v n} (hg : IsUnipotentFromRow (n - 1) g) (h0 : H g ≠ 0) : g ∈ coset e 1 :=
  core hs hH.left (fun g k h _ => hH.right g k h) (fun g k h E => by rw [hH.right g k h, E, mul_zero]) _ le_rfl g
    (fun a ha => funext fun b => by rw [hg a b ha (by have := b.2; exact Fin.le_def.2 (by omega)), Pi.single_apply]; simp [eq_comm]) h0
theorem first (hs : L.Scale c e) (hH : IsHowe (L.ψ.mulShift c) e H) {g : GLv v n} (hg : ∀ i k : Fin n, k.val = 0 → g.val i k = if i = k then 1 else 0) (h0 : H g ≠ 0) : g ∈ coset e 1 := by
  have N (x : kv v) : L.ψ.mulShift (-c).val x = L.ψ.mulShift c (-x) := by simp
  refine coset_flip (core (H := fun g => H (flip g)) hs.neg (fun u g hu => ?_) (fun g k hk hu => ?_) (fun g k hk E => ?_) _ le_rfl _ (fun a ha => funext fun b => ?_) (by rwa [Localised.flip_flip]))
  · beta_reduce
    rw [flip_mul, N, ← (uni_weyl hu).2]
    exact hH.left _ _ (uni_weyl hu).1
  · rw [flip_mul, N, ← (uni_weyl hu).2]
    exact hH.right _ _ (Kl_weyl _ hk)
  · rw [flip_mul]
    exact (hH.right _ _ (Kl_weyl _ hk)).trans (by rw [E, mul_zero])
  · have a2 := a.2
    have b2 := b.2
    have t : (turn n.zero_le a).val = 0 := by rw [turn_val]; simp; omega
    have : g⁻¹.val (turn n.zero_le b) (turn n.zero_le a) = (g⁻¹ * g).val (turn n.zero_le b) (turn n.zero_le a) := by
      simp only [Units.val_mul, mul_apply, hg _ _ t]; simp
    rw [Localised.flip, Units.val_mul, Units.val_mul, weylUnit_val, mul_weyl n.zero_le, weyl_mul n.zero_le]
    refine this.trans ?_
    simp only [inv_mul_cancel, Units.val_one, one_apply, Pi.single_apply, Fin.ext_iff, turn_val]
    congr 1
    simp; omega
theorem blocks (he : ‖e.val‖ < 1) (le : m ≤ n) {h : GLv v m} {x} (hg : up le h * rows le x ∈ coset e 1) : h ∈ coset e 1 ∧ ‖x‖ ≤ ‖e.val‖ := by
  have val (h : GLv v m) : (up le h * rows le x).val = of (block n h x) := by simp [rows, ← block_zero le, block_mul le]
  obtain ⟨u, u1, k, k1, E⟩ := hg
  obtain ⟨u', -, b, b1, u2, b2, rfl⟩ := gauss he k1
  obtain ⟨w, w1, E⟩ : ∃ w, Uni w ∧ b = w * (up le h * rows le x) := ⟨_, uni_inv (uni_mul u1 u2), by rw [E]; group⟩
  obtain ⟨w', w2, w3⟩ := exists_uni (x := (w.val - 1).submatrix (Fin.castLE le) (Fin.castLE le)) fun a b k => by
    simp [w1 (a.castLE le) (b.castLE le) k, one_apply]
  have : w = up le w' := Units.ext (Matrix.ext fun i k => by
    rw [up_apply, w3]
    split_ifs with h1 h2
    · simp [one_apply, Fin.ext_iff, Fin.castLE]
    · simp [w1 k k le_rfl, h2]
    · rcases le_or_gt k i with h3 | h3
      · simp [w1 i k h3, h2]
      · have : ¬k.val < m := fun h4 => h1 ⟨(Fin.lt_def.1 h3).trans h4, h4⟩
        rw [← b2 i k h3, E, Units.val_mul, val]
        simp [mul_apply, block, this])
  rw [this, ← mul_assoc, ← map_mul] at E
  have B := b1.2
  rw [E, val] at B
  refine ⟨⟨w'⁻¹, uni_inv w2, w' * h, (mem_Kl he).2 fun i k => ?_, by simp⟩, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_⟩
  · simpa [block, one_apply] using B (i.castLE le) (k.castLE le)
  · have := k.2
    have := B ⟨m + r, by omega⟩ (k.castLE le)
    rw [Matrix.sub_apply, one_apply_ne fun E => by simp [Fin.ext_iff] at E; omega] at this
    simpa [block] using this
end Mirabolic

theorem s_mirabolic (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_mirabolic K := fun v L n c e H hs hH => by
  refine ⟨fun g hg => hg.elim (Mirabolic.last hs hH) (Mirabolic.first hs hH), fun m lt h x h0 => Mirabolic.blocks hs.1 lt.le (Mirabolic.last hs hH (fun a b ha _ => ?_) (by rwa [extendByZero_block lt.le] at h0))⟩
  have : (up lt.le h * rows lt.le x).val = of (block n h x) := by simp [rows, ← block_zero lt.le, block_mul lt.le]
  simp only [this, of_apply, block, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end GeneralLinearForms.Pairs
