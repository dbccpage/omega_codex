import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CosetOrbitCount

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Finset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.TwistCentralCharacter

theorem main : NumberFieldPlaces.St_q1 → St_cos → St_adj := by
  intro hq hcos k _ _ v n ϖ P a b c hϖ ha hb hP hK hc hA hB
  have q0 : (0 : ℝ) < q v := by linarith [(hq k).1 v]
  have bi2 : ∀ x ∈ KO v n, ∀ x' ∈ KO v n, ∀ y, P 1 (x * y * x') = P 1 y := fun x hx x' hx' y => by
    rw [(hK x' hx' 1 (x * y)).2.1]
    have h1 := (hK x hx x⁻¹ y).2.2
    rw [mul_inv_cancel] at h1
    rw [h1]
    have h2 := (hK x⁻¹ ((KO v n).inv_mem hx) 1 y).1
    rwa [one_mul] at h2
  have bi1 : ∀ x ∈ KO v n, ∀ x' ∈ KO v n, ∀ y, P (x * y * x') 1 = P y 1 := fun x hx x' hx' y => by
    rw [(hK x' hx' (x * y) 1).1]
    have h1 := (hK x hx y x⁻¹).2.2
    rw [mul_inv_cancel] at h1
    rw [h1]
    have h2 := (hK x⁻¹ ((KO v n).inv_mem hx) y 1).2.1
    rwa [one_mul] at h2
  have hz : ∀ x, (blockScalarDiagonal n ϖ : GL (Fin n) (v.adicCompletion k)) * x = x * blockScalarDiagonal n ϖ := scalarMatrix_comm₃ ϖ
  have zA : ∀ g h, P (g * blockScalarDiagonal n ϖ) h = a.prod * P g h := fun g h => by
    have := (orbit_one (KO v n) (blockScalarDiagonal n ϖ) (fun y => P (g * y) h) hz
      (fun y x hx => by rw [← mul_assoc]; exact (hK x hx _ _).1)).symm.trans (hA n le_rfl g h)
    rw [this, ← ha, esymm_card]; simp
  have zB : ∀ g h, P g (h * blockScalarDiagonal n ϖ) = b.prod * P g h := fun g h => by
    have := (orbit_one (KO v n) (blockScalarDiagonal n ϖ) (fun y => P g (h * y)) hz
      (fun y x hx => by rw [← mul_assoc]; exact (hK x hx _ _).2.1)).symm.trans (hB n le_rfl g h)
    rw [this, ← hb, esymm_card]; simp
  have hbp : b.prod ≠ 0 := fun e => by
    have h1 := hc n le_rfl 1 1
    rw [mul_one] at h1
    have h2 := zA 1 (blockScalarDiagonal n ϖ)
    have h3 := zB 1 1
    rw [one_mul] at h2 h3
    rw [h2, h3, e, zero_mul, mul_zero] at h1
    have h4 := hc n le_rfl (blockScalarDiagonal n ϖ)⁻¹ (blockScalarDiagonal n ϖ)⁻¹
    rw [mul_inv_cancel] at h4
    rcases mul_eq_zero.1 h1.symm with h5 | h5
    · rw [h5, zero_mul] at h4; exact hP h4
    · exact hP h5
  refine fin a b c n ha hb hbp fun i hi => ?_
  obtain ⟨U, hU1, hU2⟩ := hcos k v n i ϖ hϖ hi
  obtain ⟨U', hU1', hU2'⟩ := hcos k v n (n - i) ϖ hϖ (Nat.sub_le _ _)
  obtain ⟨f1, n1⟩ := count (q v) i U _ _ (fun I => (hU1 I).1) hU2
  obtain ⟨f2, n2⟩ := count (q v) (n - i) U' _ _ (fun I => (hU1' I).1) hU2'
  have nn : (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard =
      (MulAction.orbit (KO v n) ((blockScalarDiagonal (n - i) ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard := by
    have : ((MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard : ℝ) =
      (MulAction.orbit (KO v n) ((blockScalarDiagonal (n - i) ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard := by rw [n1, n2, cnt_symm _ i hi]
    exact_mod_cast this
  have E1 := (orbit_sum (KO v n) (blockScalarDiagonal i ϖ) (fun y => P (1 * y) 1)
    (fun x hx x' hx' => by simp only [one_mul]; exact bi1 x hx x' hx' _) f1).symm.trans (hA i hi 1 1)
  have E2 := (orbit_sum (KO v n) (blockScalarDiagonal (n - i) ϖ) (fun y => P 1 (1 * y))
    (fun x hx x' hx' => by simp only [one_mul]; exact bi2 x hx x' hx' _) f2).symm.trans (hB (n - i) (Nat.sub_le _ _) 1 1)
  have E3 := hc i hi 1 (blockScalarDiagonal i ϖ)⁻¹
  have E4 := zB 1 (blockScalarDiagonal i ϖ)⁻¹
  rw [mul_one, mul_inv_cancel] at E3
  rw [← nn, Nat.sub_sub_self hi, mul_comm (n - i) i] at E2
  simp only [one_mul] at E1 E2
  have E5 : P 1 ((blockScalarDiagonal i ϖ)⁻¹ * blockScalarDiagonal n ϖ) = P 1 (blockScalarDiagonal (n - i) ϖ) := by
    have cI : ((univ.filter fun a : Fin n => a.val < i)ᶜ).card = n - i := by
      rw [card_compl, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hi]
    have ne : (U' (univ.filter fun a : Fin n => a.val < i)ᶜ).Nonempty := by
      rw [← card_pos]
      have := (hU1' (univ.filter fun a : Fin n => a.val < i)ᶜ).1
      have h0 : (0 : ℝ) < ((U' (univ.filter fun a : Fin n => a.val < i)ᶜ).card : ℝ) := by rw [this]; positivity
      exact_mod_cast h0
    obtain ⟨u, hu⟩ := ne
    obtain ⟨x, hx⟩ := hU2'.mapsTo (show ((univ.filter fun a : Fin n => a.val < i)ᶜ, u) ∈
      {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = n - i ∧ x.2 ∈ U' x.1} from ⟨cI, hu⟩)
    have hx' : (((x : GL (Fin n) (v.adicCompletion k)) * blockScalarDiagonal (n - i) ϖ : GL (Fin n) _) : _ ⧸ KO v n) =
      ((u * dg fun j => if j ∈ (univ.filter fun a : Fin n => a.val < i)ᶜ then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n) := hx
    have hw := QuotientGroup.eq.1 hx'
    rw [← blockScalar_mul_diagonal_compl i ϖ, inv_mul_cancel_left]
    have e : (dg fun j => if j ∈ (univ.filter fun a : Fin n => a.val < i)ᶜ then ϖ else 1 : GL (Fin n) (v.adicCompletion k)) =
        (u⁻¹ * (x : GL (Fin n) (v.adicCompletion k))) * blockScalarDiagonal (n - i) ϖ * (((x : GL (Fin n) (v.adicCompletion k)) * blockScalarDiagonal (n - i) ϖ)⁻¹ *
          (u * dg fun j => if j ∈ (univ.filter fun a : Fin n => a.val < i)ᶜ then ϖ else 1)) := by group
    rw [e]
    exact bi2 _ ((KO v n).mul_mem ((KO v n).inv_mem ((hU1' _).2 u hu).1) x.2) _ hw _
  rw [E5] at E4
  have s0 : ((√(q v) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 q0))
  apply mul_left_cancel₀ (mul_ne_zero s0 hP)
  linear_combination (-b.prod) * E1 +
    b.prod * ((MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard : ℂ) * E3 -
    ((MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).ncard : ℂ) * c ^ i * E4 + c ^ i * E2

end GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint
