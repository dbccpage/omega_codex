import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.BlockEquations
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitalIntegrability
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt cont_cAt)
open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

variable (y : Fin r → Q.y.K) (hjr : n ≤ j + r)
include y hjr

section D
variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n)
include h2 in
theorem columnRecoveryStep_translated_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z zq : Fin r × Fin (n - j - 1) → Q.x.K) (p : Fin r × Fin (n - j - 1))
    (hq : ∀ p', rkZ (r := r) (j := j) (n := n) p' < rkZ p → zq p' = z p') :
    recoverColumnStep Q h hrj h2 (TbY Q y h X yd yk z) zq p = z p := by
  obtain ⟨i, t⟩ := p
  have h2δ := two_δ_ne Q
  unfold recoverColumnStep
  by_cases hb : (lowerBlockColumn hrj t).val < n - 2 * r
  · rw [dif_pos hb]
    have hbv : (lowerBlockColumn hrj t).val = j + 1 - r + t.val := rfl
    set a : Fin (n - r) := ⟨n - 2 * r + i.val, by have := i.isLt; omega⟩ with ha
    have hR := translated_lowerRight_unitriangular Q y hjr h hrj X yd yk z _ a rfl (lowerBlockColumn hrj t) (by rw [Fin.le_def]; simp [ha]; omega)
    rw [if_neg (fun e => by rw [Fin.ext_iff] at e; simp [ha] at e; omega)] at hR
    simp only [RbY, Matrix.sub_apply, Matrix.mul_apply] at hR
    rw [sum_split_low Q _ i (fun c hc => by
      rw [translated_lowerLeft_eq_zero_of_lower_row Q y hjr h hrj h2 X yd yk z _ a rfl (by simp [ha]; omega) c (by left; simp [ha]; have := Fin.lt_def.1 hc; omega),
        zero_mul])] at hR
    rw [translated_lowerLeft_diag_eq_two_mul_delta Q y hjr h hrj h2 X yd yk z i (by omega)] at hR
    have hs : ∑ c ∈ Finset.Ioi i, (TbY Q y h X yd yk z).toBlocks₂₁ a c * Q.σ (OrbitalUnipotentUpperRightBlock Q h zq c (lowerBlockColumn hrj t)) =
        ∑ c ∈ Finset.Ioi i, (TbY Q y h X yd yk z).toBlocks₂₁ a c * Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) c (lowerBlockColumn hrj t) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_Ioi] at hc
      rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn]
      show _ = _ * Q.σ (OrbitalUnipotentUpperRightBlock Q h z c (lowerBlockColumn hrj t))
      rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn, hq (c, t) (by unfold rkZ; dsimp only; rw [if_pos (by omega), if_pos (by omega)]; have := Fin.lt_def.1 hc; omega)]
    rw [hs]
    have e : (TbY Q y h X yd yk z).toBlocks₂₂ a (lowerBlockColumn hrj t) -
        ∑ c ∈ Finset.Ioi i, (TbY Q y h X yd yk z).toBlocks₂₁ a c * Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) c (lowerBlockColumn hrj t) =
        2 * Q.δv * Q.σ (z (i, t)) := by
      have : Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z) i (lowerBlockColumn hrj t) = Q.σ (z (i, t)) := by
        show Q.σ _ = _; rw [orbitalUnipotentUpperRightBlock_lowerBlockColumn]
      rw [this] at hR
      linear_combination hR
    rw [e, mul_div_cancel_left₀ _ h2δ, σσ]
  · rw [dif_neg hb]
    have hbv : (lowerBlockColumn hrj t).val = j + 1 - r + t.val := rfl
    set c : Fin r := ⟨(lowerBlockColumn hrj t).val - (n - 2 * r), by have := (lowerBlockColumn hrj t).isLt; omega⟩ with hc
    have e1 := e1_applyY Q y hjr h hrj X yd yk z i c
    rw [sum_split_high Q _ (lowerBlockColumn hrj t) (fun b hb' => by
      rw [translated_lowerLeft_eq_zero_of_lower_row Q y hjr h hrj h2 X yd yk z _ b rfl (by have := Fin.lt_def.1 hb'; omega) c
        (by left; simp [hc]; have := Fin.lt_def.1 hb'; omega), mul_zero])] at e1
    have hd : (TbY Q y h X yd yk z).toBlocks₂₁ (lowerBlockColumn hrj t) c = 2 * Q.δv := by
      rw [← translated_lowerLeft_diag_eq_two_mul_delta Q y hjr h hrj h2 X yd yk z c (by simp [hc]; omega)]
      congr 1; ext; simp [hc]; omega
    rw [hd, orbitalUnipotentUpperRightBlock_lowerBlockColumn] at e1
    have hs : ∑ b ∈ Finset.Iio (lowerBlockColumn hrj t), OrbitalUnipotentUpperRightBlock Q h zq i b * (TbY Q y h X yd yk z).toBlocks₂₁ b c =
        ∑ b ∈ Finset.Iio (lowerBlockColumn hrj t), OrbitalUnipotentUpperRightBlock Q h z i b * (TbY Q y h X yd yk z).toBlocks₂₁ b c := by
      refine Finset.sum_congr rfl fun b hb' => ?_
      rw [Finset.mem_Iio] at hb'
      by_cases hb0 : j + 1 - r ≤ b.val
      · rw [orbitalUnipotentUpperRightBlock_apply_of_le (Q := Q) (h := h) (hrj := hrj) (z := zq) (i := i) (b := b) (hb := hb0),
          orbitalUnipotentUpperRightBlock_apply_of_le (Q := Q) (h := h) (hrj := hrj) (z := z) (i := i) (b := b) (hb := hb0), hq]
        unfold rkZ
        have := Fin.lt_def.1 hb'
        dsimp only
        split_ifs <;> omega
      · rw [orbitalUnipotentUpperRightBlock_eq_zero_of_lt (Q := Q) (h := h) (z := zq) (i := i) (b := b) (hb := by omega),
          orbitalUnipotentUpperRightBlock_eq_zero_of_lt (Q := Q) (h := h) (z := z) (i := i) (b := b) (hb := by omega)]
    rw [hs, div_eq_iff h2δ]
    linear_combination -e1

end D

section E
variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
include hrj h2 in
theorem rowRecoveryStep_translated_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (q : (TYd n r j → Q.y.K) × (TYk n r j → Q.x.K)) (b : Fin (n - r))
    (hd : ∀ d : TYd n r j, d.1.2 < b → q.1 d = yd d) (hk : ∀ e : TYk n r j, e.1.2 < b → q.2 e = yk e) :
    (∀ d : TYd n r j, d.1.2 = b → (recoverRowStep Q h (TbY Q y h X yd yk z) z q).1 d = yd d) ∧
    (∀ e : TYk n r j, e.1.2 = b → (recoverRowStep Q h (TbY Q y h X yd yk z) z q).2 e = yk e) := by
  have h2δ := two_δ_ne Q
  constructor
  · intro d hdb
    obtain ⟨⟨a, b'⟩, hab, hd2⟩ := d
    simp only at hdb hab hd2; subst hdb
    simp only [recoverRowStep]
    have hR : OrbitalRowRecursionMatrix Q h (TbY Q y h X yd yk z) z = RbY Q y h X yd yk z := rfl
    rw [hR]
    have hs : ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 a k * RbY Q y h X yd yk z k b' =
        ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * RbY Q y h X yd yk z k b' :=
      Finset.sum_congr rfl fun k hk' => by
        rw [Y_agree Q h X yd yk q b' hd hk a k (Finset.mem_Ioo.1 hk').2]
    rw [hs]
    have e := sum_lowerRight_mul_translated_sub_eq_conj Q y hjr h hrj X yd yk z a b'
    rw [show ((TbY Q y h X yd yk z).toBlocks₂₂ - HMul.hMul (TbY Q y h X yd yk z).toBlocks₂₁ (Q.entrywiseConjugate (OrbitalUnipotentUpperRightBlock Q h z))) =
      RbY Q y h X yd yk z from rfl] at e
    rw [sum_Y Q h X yd yk a _ b' (le_of_lt hab) (fun k hk' => by
      rw [translated_lowerRight_unitriangular Q y hjr h hrj X yd yk z _ k rfl b' (le_of_lt hk'), if_neg (ne_of_lt hk')])] at e
    rw [sum_Icc_eq_add_sum_Ioo_add Q _ a b' hab, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
    rw [translated_lowerRight_unitriangular Q y hjr h hrj X yd yk z _ b' rfl b' le_rfl, if_pos rfl, mul_one] at e
    have hy : OrbitalSectionLowerRightBlock Q h X yd yk a b' = Q.δv * Q.e.f (yd ⟨(a, b'), hab, hd2⟩) := by
      rw [orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt hab), dif_pos hab, dif_neg hd2]
    rw [hy, map_mul, σδ, σe] at e
    rw [show -(RbY Q y h X yd yk z a b' + ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * RbY Q y h X yd yk z k b') =
      2 * Q.δv * Q.e.f (yd ⟨(a, b'), hab, hd2⟩) by linear_combination -e, cAt_two]
  · intro e hdb
    obtain ⟨⟨a, b'⟩, hab, ha, hb2⟩ := e
    simp only at hdb hab ha hb2; subst hdb
    simp only [recoverRowStep]
    set c : Fin r := ⟨b'.val - (n - 2 * r), by have := b'.isLt; omega⟩ with hc
    have hs : ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h 0 q.1 q.2 a k * (TbY Q y h X yd yk z).toBlocks₂₁ k c =
        ∑ k ∈ Finset.Ioo a b', OrbitalSectionLowerRightBlock Q h X yd yk a k * (TbY Q y h X yd yk z).toBlocks₂₁ k c :=
      Finset.sum_congr rfl fun k hk' => by
        rw [Y_agree Q h X yd yk q b' hd hk a k (Finset.mem_Ioo.1 hk').2]
    rw [hs]
    have e := sum_lowerRight_mul_translated_lowerLeft Q y hjr h hrj X yd yk z a c
    rw [sum_Y Q h X yd yk a _ b' (le_of_lt hab) (fun k hk' => by
      rw [translated_lowerLeft_eq_zero_of_lower_row Q y hjr h hrj h2 X yd yk z _ k rfl (by have := Fin.lt_def.1 hab; have := Fin.lt_def.1 hk'; omega) c
        (by left; simp [hc]; have := Fin.lt_def.1 hk'; omega)])] at e
    rw [sum_Icc_eq_add_sum_Ioo_add Q _ a b' hab, orbitalSectionLowerRightBlock_apply_self, one_mul] at e
    have hd' : (TbY Q y h X yd yk z).toBlocks₂₁ b' c = 2 * Q.δv := by
      rw [← translated_lowerLeft_diag_eq_two_mul_delta Q y hjr h hrj h2 X yd yk z c (by simp [hc]; omega)]
      congr 1; ext; simp [hc]; omega
    rw [hd', E2_applyY Q y hjr, if_neg (by simp [hc]; have := Fin.lt_def.1 hab; omega), if_neg (by simp [hc]; have := Fin.lt_def.1 hab; omega), orbitalSectionLowerLeftBlock_apply, dif_neg (by omega)] at e
    have hy : OrbitalSectionLowerRightBlock Q h X yd yk a b' = yk ⟨(a, b'), hab, ha, hb2⟩ := by
      rw [orbitalSectionLowerRightBlock_apply, if_neg (ne_of_lt hab), dif_pos hab, dif_pos ⟨ha, hb2⟩]
    rw [hy] at e
    rw [div_eq_iff h2δ]
    linear_combination -e

include hrj in
theorem recoverX_translated_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    recoverLowerLeftCoords Q h hjn (TbY Q y h X yd yk z) (yd, yk) = X := by
  funext p
  obtain ⟨a', c⟩ := p
  simp only [recoverLowerLeftCoords]
  rw [← orbitalSectionLowerRightBlock_eq_zero_arg Q h X yd yk]
  have e := sum_lowerRight_mul_translated_lowerLeft Q y hjr h hrj X yd yk z ⟨a'.val, by have := a'.isLt; omega⟩ c
  rw [e, E2_applyY Q y hjr, if_neg (by simp; have := a'.isLt; omega), if_neg (by simp; have := a'.isLt; omega), orbitalSectionLowerLeftBlock_apply, dif_pos (by simp)]
  convert cAt_two Q (X (a', c)) using 2
  ring
end E

section F
variable (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
theorem recoverZ_eqY (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : recoverZ Q h hrj h2 (TbY Q y h X yd yk z) = z := by
  have H : ∀ L : ℕ, ∀ p, rkZ (n := n) (r := r) (j := j) p < L →
      (recoverColumnStep Q h hrj h2 (TbY Q y h X yd yk z))^[L] 0 p = z p := by
    intro L
    induction L with
    | zero => intro p hp; omega
    | succ L ih =>
      intro p hp
      rw [Function.iterate_succ_apply']
      exact columnRecoveryStep_translated_eq Q y hjr h hrj h2 X yd yk z _ p fun p' hp' => ih p' (by omega)
  funext p
  exact H _ p (by
    unfold rkZ; have := p.2.isLt; have := p.1.isLt
    split_ifs <;> omega)

include hrj h2 in
theorem recoverY_eqY (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : recoverY Q h (TbY Q y h X yd yk z) z = (yd, yk) := by
  have H : ∀ L : ℕ, (∀ d : TYd n r j, d.1.2.val < L → ((recoverRowStep Q h (TbY Q y h X yd yk z) z)^[L] (0, 0)).1 d = yd d) ∧
      (∀ e : TYk n r j, e.1.2.val < L → ((recoverRowStep Q h (TbY Q y h X yd yk z) z)^[L] (0, 0)).2 e = yk e) := by
    intro L
    induction L with
    | zero => exact ⟨fun d hd => absurd hd (Nat.not_lt_zero _), fun e he => absurd he (Nat.not_lt_zero _)⟩
    | succ L ih =>
      rw [Function.iterate_succ_apply']
      constructor
      · intro d hd
        exact (rowRecoveryStep_translated_eq Q y hjr h hrj h2 X yd yk z _ d.1.2
          (fun d' hd' => ih.1 d' (by have := Fin.lt_def.1 hd'; omega))
          (fun e' he' => ih.2 e' (by have := Fin.lt_def.1 he'; omega))).1 d rfl
      · intro e he
        exact (rowRecoveryStep_translated_eq Q y hjr h hrj h2 X yd yk z _ e.1.2
          (fun d' hd' => ih.1 d' (by have := Fin.lt_def.1 hd'; omega))
          (fun e' he' => ih.2 e' (by have := Fin.lt_def.1 he'; omega))).2 e rfl
  have H' := H n
  refine Prod.ext (funext fun d => H'.1 d (by have := d.1.2.isLt; omega)) (funext fun e => H'.2 e (by have := e.1.2.isLt; omega))

theorem orbitMapLeftInverse_translated_eq (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) : orbitMapLeftInverse Q h hrj h2 hjn (TbY Q y h X yd yk z) = (X, (yd, (yk, z))) := by
  simp only [orbitMapLeftInverse, recoverZ_eqY Q y hjr h hrj h2, recoverY_eqY Q y hjr h hrj h2, recoverX_translated_eq Q y hjr h hrj hjn]

end F
end ArtinGaloisProofs.a5y_reg
