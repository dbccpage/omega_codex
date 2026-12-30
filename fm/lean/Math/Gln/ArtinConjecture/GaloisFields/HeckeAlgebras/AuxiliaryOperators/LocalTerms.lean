import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.InvolutionDiagonal
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AuxiliaryPlaceOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

def IsUniformizerPowerCongruent (D : Datum B) (w : RamanujanSelberg.Pl D.K) (X Y ϖ : w.adicCompletion D.K) : Prop :=
  ∃ (m : ℕ) (E : w.adicCompletion D.K), X = ϖ ^ m * E ∧
    (if Str D w then Valued.v (E - Y) < 1 else Valued.v (E * Y - 1) < 1)

theorem localTerm_triv {b : GLw D w} (hb : b ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (hb' : b⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (ϖ : w.adicCompletion D.K) : IsUniformizerPowerCongruent D w (leviLowerBlockDet D w (B.b + 1) b) (lowerBlockDet D (B.b + 1) b) ϖ := by
  unfold leviLowerBlockDet IsUniformizerPowerCongruent
  by_cases hs : Str D w
  · refine ⟨0, lowerBlockDet D (B.b + 1) b, by rw [if_pos hs, pow_zero, one_mul], ?_⟩
    rw [if_pos hs, sub_self, Valuation.map_zero]; exact zero_lt_one
  · refine ⟨0, lowerBlockDet D (B.b + 1) b⁻¹, by rw [if_neg hs, pow_zero, one_mul, blockDet_thetaGL_eq_blockDet_inv], ?_⟩
    rw [if_neg hs]
    have h := blockDet_mul_congr_of_mem_parahoric hb' hb
    rw [inv_mul_cancel, blockDet_one₂, ← Valuation.map_neg, neg_sub] at h
    exact h

theorem localTerm_w0 {a1 a2 T : GLw D w} (h1 : a1 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h1' : a1⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h2 : a2 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h2' : a2⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (h12 : a1 * a2 ∈ BlockCongruenceSubgroup D w (B.b + 1) 1) (h12' : (a1 * a2)⁻¹ ∈ BlockCongruenceSubgroup D w (B.b + 1) 1)
    (ϖ : w.adicCompletion D.K) (hϖ : Valued.v ϖ < 1) (hϖ0 : ϖ ≠ 0) (k : ℕ)
    (hT : T.val = Matrix.diagonal fun j : Fin D.N => if j.val < k then (if Str D w then ϖ else ϖ⁻¹) else 1) :
    IsUniformizerPowerCongruent D w (leviLowerBlockDet D w (B.b + 1) (a1 * T * a2)) (lowerBlockDet D (B.b + 1) (a1 * a2)) ϖ := by
  unfold leviLowerBlockDet IsUniformizerPowerCongruent
  by_cases hs : Str D w
  · have hT' : T.val = Matrix.diagonal fun j : Fin D.N => if j.val < k then ϖ else 1 := by
      rw [hT]; congr 1; funext j; rw [if_pos hs]
    obtain ⟨m, E, hE, hc⟩ := blk_d Valued.v (B.b + 1) ϖ hϖ.le k a1.val a2.val (valued_apply_le_one_of_mem_parahoric h1) (valued_apply_le_one_of_mem_parahoric h2)
      (fun i l hi hl => valued_lowerLeft_lt_one_of_mem_parahoric hs h1 i l hi hl) (valued_blockDet_eq_one_of_mem_parahoric h2 h2')
    refine ⟨m, E, ?_, ?_⟩
    · rw [if_pos hs, blockDet_eq_det_block, Units.val_mul, Units.val_mul, hT']; exact hE
    · rw [if_pos hs]
      refine v_sub_lt Valued.v (b := lowerBlockDet D (B.b + 1) a1 * lowerBlockDet D (B.b + 1) a2) hc ?_
      rw [← Valuation.map_neg, neg_sub]; exact blockDet_mul_congr_of_mem_parahoric h1 h2
  · have hT' : (inverseTransposeHom₄ T).val = Matrix.diagonal fun j : Fin D.N => if j.val < k then ϖ else 1 := by
      rw [th_diag T (fun j : Fin D.N => if j.val < k then ϖ⁻¹ else 1) (fun j => by split_ifs <;> simp [hϖ0])
        (by rw [hT]; congr 1; funext j; rw [if_neg hs])]
      congr 1; funext j; split_ifs <;> simp
    have hu2 : Valued.v (bS (B.b + 1) (inverseTransposeHom₄ a2).val).det = 1 := by
      rw [← blockDet_eq_det_block, blockDet_thetaGL_eq_blockDet_inv]; exact valued_blockDet_eq_one_of_mem_parahoric h2' (by rw [inv_inv]; exact h2)
    obtain ⟨m, E, hE, hc⟩ := blk_d Valued.v (B.b + 1) ϖ hϖ.le k (inverseTransposeHom₄ a1).val (inverseTransposeHom₄ a2).val (th_int h1) (th_int h2)
      (fun i l hi hl => th_str hs h1' i l hi hl) hu2
    refine ⟨m, E, ?_, ?_⟩
    · rw [if_neg hs, blockDet_eq_det_block, map_mul, map_mul, Units.val_mul, Units.val_mul, hT']; exact hE
    · rw [if_neg hs]
      rw [← blockDet_eq_det_block, ← blockDet_eq_det_block, blockDet_thetaGL_eq_blockDet_inv, blockDet_thetaGL_eq_blockDet_inv] at hc
      set P := lowerBlockDet D (B.b + 1) a1⁻¹ * lowerBlockDet D (B.b + 1) a2⁻¹ with hP
      set Y := lowerBlockDet D (B.b + 1) (a1 * a2) with hY
      set c := lowerBlockDet D (B.b + 1) (a1 * a2)⁻¹ with hc'
      have hYi : Valued.v Y ≤ 1 := valued_blockDet_le_one_of_mem_parahoric _ h12
      have k1 : Valued.v (c - P) < 1 := by
        rw [hc', mul_inv_rev, hP, mul_comm (lowerBlockDet D (B.b + 1) a1⁻¹)]; exact blockDet_mul_congr_of_mem_parahoric h2' h1'
      have k2 : Valued.v (Y * c - 1) < 1 := blockDet_mul_blockDet_inv_congr_one h12 h12'
      have e : E * Y - 1 = (E - P) * Y + (P - c) * Y + (Y * c - 1) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (v_mul_lt Valued.v hc hYi) (v_mul_lt Valued.v ?_ hYi))) k2)
      rw [← Valuation.map_neg, neg_sub]; exact k1

theorem term_str {n : ℕ} (i : Fin D.r) (rU rD : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) (h : rU = rD) :
    (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n rU))) : DiamondGroupModPow D n) =
      (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n rD))) : DiamondGroupModPow D n) ^ (1 : ℤ) := by
  rw [h, zpow_one]

theorem term_tr {n : ℕ} (i : Fin D.r) (rU rD : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ) (h : rU * rD = 1) :
    (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n rU))) : DiamondGroupModPow D n) =
      (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd (D.lg i n rD))) : DiamondGroupModPow D n) ^ (-1 : ℤ) := by
  rw [eq_inv_of_mul_eq_one_left h, map_inv, toAdd_inv, Pi.single_neg, ofAdd_neg, zpow_neg_one]

theorem term_eq (n : ℕ) (w : RamanujanSelberg.Pl D.K) (X Y : w.adicCompletion D.K) (hY : Valued.v Y = 1)
    (hres : ∀ i : Fin D.r, PlaceLiesAbove w (D.q i n) → ∀ Z : w.adicCompletion D.K, Valued.v Z ≤ 1 →
      ∃ y : 𝓞 D.F, Valued.v (Z - baseToCompletion (D := D) w (y : D.F)) < 1)
    (hEU : ∀ i : Fin D.r, PlaceLiesAbove w (D.q i n) →
      (∃ e : (D.q i n).adicCompletion D.F →+* w.adicCompletion D.K, ∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧
      ∀ e e' : (D.q i n).adicCompletion D.F →+* w.adicCompletion D.K, (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
        (∀ x : D.F, e' (algebraMap D.F _ x) = baseToCompletion (D := D) w x) →
        Valued.v (e (D.unif i n)) < 1 ∧ e (D.unif i n) = e' (D.unif i n))
    (hPE : ∀ i : Fin D.r, PlaceLiesAbove w (D.q i n) → ∀ e0 : (D.q i n).adicCompletion D.F →+* w.adicCompletion D.K,
      (∀ x : D.F, e0 (algebraMap D.F _ x) = baseToCompletion (D := D) w x) → IsUniformizerPowerCongruent D w X Y (e0 (D.unif i n))) :
    (if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
      Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
        fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ (e : (D.q h.choose n).adicCompletion D.F →+* w.adicCompletion D.K)
          (a : ℤ) (y : 𝓞 D.F), (∀ z : D.F, e (algebraMap D.F _ z) = baseToCompletion (D := D) w z) ∧
          Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
          Valued.v (X * (e (D.unif h.choose n)) ^ (-a) - baseToCompletion (D := D) w (y : D.F)) < 1))))
      else 1 : DiamondGroupModPow D n) =
    (if h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n) then
      (Multiplicative.ofAdd (Pi.single h.choose (Multiplicative.toAdd (D.lg h.choose n (Classical.epsilon
        fun r : (𝓞 D.F ⧸ (D.q h.choose n).asIdeal)ˣ => ∃ y : 𝓞 D.F, Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ (D.q h.choose n).asIdeal) ∧
          Valued.v (Y - baseToCompletion (D := D) w (y : D.F)) < 1)))) : DiamondGroupModPow D n) ^
        (if Str D w then (1 : ℤ) else -1) else 1) := by
  by_cases h : ∃ i : Fin D.r, PlaceLiesAbove w (D.q i n)
  · rw [dif_pos h, dif_pos h]
    have hi := h.choose_spec
    obtain ⟨⟨e0, he0⟩, hE⟩ := hEU _ hi
    obtain ⟨m, E, hX, hc⟩ := hPE _ hi e0 he0
    obtain ⟨y0, hy0⟩ := hres _ hi Y hY.le
    have hD := residueChoice_logD_eq hi hY hy0
    by_cases hs : Str D w
    · rw [if_pos hs] at hc ⊢
      have hE1 : Valued.v E = 1 := v_eq_of_sub_lt Valued.v hY hc
      have hU := residueChoice_logU2_eq hi hE e0 he0 m hX hE1 (v_sub_lt Valued.v hc hy0)
      exact term_str _ _ _ (Units.ext (hU.trans hD.symm))
    · rw [if_neg hs] at hc ⊢
      have hEY : Valued.v (E * Y) = 1 := v_eq_of_sub_lt Valued.v (b := 1) (map_one _) hc
      have hE1 : Valued.v E = 1 := by rw [map_mul, hY, mul_one] at hEY; exact hEY
      obtain ⟨y1, hy1⟩ := hres _ hi E hE1.le
      have hU := residueChoice_logU2_eq hi hE e0 he0 m hX hE1 hy1
      refine term_tr _ _ _ (Units.ext ?_)
      rw [Units.val_mul, hU, hD, Units.val_one, ← map_mul, ← map_one (Ideal.Quotient.mk (D.q h.choose n).asIdeal)]
      refine resU hi ?_
      rw [toCompletion_mul₂, toKw_map_one]
      have e : baseToCompletion (D := D) w (y1 : D.F) * baseToCompletion (D := D) w (y0 : D.F) - 1 =
          (baseToCompletion (D := D) w (y1 : D.F) - E) * baseToCompletion (D := D) w (y0 : D.F) + E * (baseToCompletion (D := D) w (y0 : D.F) - Y) + (E * Y - 1) := by ring
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (v_mul_lt Valued.v ?_ (valuation_toKw_le w y0)) (v_mul_lt' Valued.v hE1.le ?_))) hc)
      · rw [← Valuation.map_neg, neg_sub]; exact hy1
      · rw [← Valuation.map_neg, neg_sub]; exact hy0
  · rw [dif_neg h, dif_neg h]

end ArtinGaloisProofs.AuxiliaryPlaceOperator
