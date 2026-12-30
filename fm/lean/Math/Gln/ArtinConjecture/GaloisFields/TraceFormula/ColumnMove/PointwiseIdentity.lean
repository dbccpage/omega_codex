import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.Stabiliser
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnMove
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF QS
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem argEq {m : Type} [Fintype m] [DecidableEq m] {R : Type} [Field R] (P M B s N M2 B2 : Matrix m m R)
    (hP : IsUnit P.det) (hs : s * N = P * s) :
    (P * M * B)⁻¹ * s * (N * M2 * B2) = (M * B)⁻¹ * s * (M2 * B2) := by
  have e : P * M * B = P * (M * B) := by rw [Matrix.mul_assoc]
  rw [e, Matrix.mul_inv_rev]
  calc (M * B)⁻¹ * P⁻¹ * s * (N * M2 * B2) = (M * B)⁻¹ * (P⁻¹ * (s * N)) * (M2 * B2) := by
        simp only [Matrix.mul_assoc]
    _ = (M * B)⁻¹ * ((P⁻¹ * P) * s) * (M2 * B2) := by rw [hs]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mul]

theorem movedUpperCoords_zero {n r j : ℕ} (v : Fin r → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    movedUpperCoords Q n r j v 0 0 yk = 0 := by
  funext p; simp [movedUpperCoords, xv]

def ColumnMoveMap (n r j a : ℕ) (c : Fin a → Q.x.K) (q : MixedParameterSpace Q n r j) : MixedParameterSpace Q n r j :=
  (newX Q c q.1, (movedUpperCoords Q n r j (cHat Q r c) q.2.1 (newX Q c q.1) q.2.2.1.1,
    ((q.2.2.1.1, fun p => columnRowProduct Q n r j (cHat Q r c) q.2.2.1.1 p + zC Q c q.2.2.1.2 p),
     (q.2.2.2.1, fun p => columnRowProduct Q n r j (cHat Q r c) q.2.2.2.1 p + q.2.2.2.2 p))))

section
variable {n r j a : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r) (ha : a + n = j + r)
include h1 h2 h3 h4 h5 ha

theorem key_mat {b : ℕ} (hab : a + 1 = b) (hb : b = j + r - n + 1) (U : QL.Tri a → Q.x.K) (c : Fin a → Q.x.K)
    (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (q : MixedParameterSpace Q n r j) :
    (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit b r (Q.uT (extendByColumn Q hab U c)) * a₁))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
      (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.2.2 * upperLeftBlockEmbed n a₂) =
    (Q.splitBlockSectionMatrix n r j (ColumnMoveMap Q n r j a c q).1 (ColumnMoveMap Q n r j a c q).2.1 (ColumnMoveMap Q n r j a c q).2.2.1.1 (fun _ => 0) *
        Q.nZS n r (j - 1) (ColumnMoveMap Q n r j a c q).2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit b r (Q.uT (extendByZeroColumn Q hab U)) * a₁))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
      (Q.splitBlockSectionMatrix n r j 0 0 (ColumnMoveMap Q n r j a c q).2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) (ColumnMoveMap Q n r j a c q).2.2.2.2 *
        upperLeftBlockEmbed n a₂) := by
  set C := upperLeftBlockEmbed n (cMat Q r c) with hC
  set w : Fin r → Q.x.K := fun i => -cHat Q r c i with hw
  set P := C * nv Q n r j w with hPdef
  have hinv1 : nv Q n r j w * nv Q n r j (cHat Q r c) = 1 :=
    nv_mul_nv_eq_one_of_add_eq_zero Q h1 h2 h3 h4 h5 ha _ _ (fun i => by simp [w])
  have hinv2 : nv Q n r j (cHat Q r c) * nv Q n r j w = 1 :=
    nv_mul_nv_eq_one_of_add_eq_zero Q h1 h2 h3 h4 h5 ha _ _ (fun i => by simp [w])
  have e1 : upperLeftBlockEmbed n (Q.upperLeftEmbedSplit b r (Q.uT (extendByColumn Q hab U c)) * a₁) = C * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit b r (Q.uT (extendByZeroColumn Q hab U)) * a₁) := by
    rw [M2 Q hab (by omega), Matrix.mul_assoc, upperLeftBlockEmbed_mul₃ Q (by omega)]
  have e2 : Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2 * C =
      P * (Q.splitBlockSectionMatrix n r j (ColumnMoveMap Q n r j a c q).1 (ColumnMoveMap Q n r j a c q).2.1 (ColumnMoveMap Q n r j a c q).2.2.1.1 (fun _ => 0) *
        Q.nZS n r (j - 1) (ColumnMoveMap Q n r j a c q).2.2.1.2) := by
    calc Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2 * C
        = Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * C * Q.nZS n r (j - 1) (zC Q c q.2.2.1.2) := by
          rw [Matrix.mul_assoc, M4 Q h1 h2 h3 h4 h5 ha, ← Matrix.mul_assoc]
      _ = C * Q.splitBlockSectionMatrix n r j (newX Q c q.1) q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) (zC Q c q.2.2.1.2) := by
          rw [M3 Q h1 h2 h3 h4 h5 ha]
      _ = C * nv Q n r j w * (nv Q n r j (cHat Q r c) * Q.splitBlockSectionMatrix n r j (newX Q c q.1) q.2.1 q.2.2.1.1 (fun _ => 0)) *
            Q.nZS n r (j - 1) (zC Q c q.2.2.1.2) := by
          rw [Matrix.mul_assoc C (nv Q n r j w), ← Matrix.mul_assoc (nv Q n r j w), hinv1, Matrix.one_mul]
      _ = P * (Q.splitBlockSectionMatrix n r j (newX Q c q.1) (movedUpperCoords Q n r j (cHat Q r c) q.2.1 (newX Q c q.1) q.2.2.1.1) q.2.2.1.1 (fun _ => 0) *
            (Q.nZS n r (j - 1) (columnRowProduct Q n r j (cHat Q r c) q.2.2.1.1) * Q.nZS n r (j - 1) (zC Q c q.2.2.1.2))) := by
          rw [M5 Q h1 h2 h3 h4 h5]; simp only [hPdef, Matrix.mul_assoc]
      _ = _ := by rw [upperRightUnipotent_mul Q h1 h2 h3 h4 h5 ha]; rfl
  have e3 : Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.2.2 =
      nv Q n r j w * (Q.splitBlockSectionMatrix n r j 0 0 (ColumnMoveMap Q n r j a c q).2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) (ColumnMoveMap Q n r j a c q).2.2.2.2) := by
    calc Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.2.2
        = nv Q n r j w * (nv Q n r j (cHat Q r c) * Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0)) * Q.nZS n r (j - 1) q.2.2.2.2 := by
          rw [← Matrix.mul_assoc (nv Q n r j w), hinv1, Matrix.one_mul]
      _ = nv Q n r j w * (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) *
            (Q.nZS n r (j - 1) (columnRowProduct Q n r j (cHat Q r c) q.2.2.2.1) * Q.nZS n r (j - 1) q.2.2.2.2)) := by
          rw [M5 Q h1 h2 h3 h4 h5, movedUpperCoords_zero Q]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [upperRightUnipotent_mul Q h1 h2 h3 h4 h5 ha]; rfl
  have hs : Q.sX n r (Q.shiftedIndicatorMatrix n r j) * nv Q n r j w = P * Q.sX n r (Q.shiftedIndicatorMatrix n r j) := (M7 Q h1 h2 h3 h4 h5 ha c).symm
  have hP : IsUnit P.det := by
    refine Matrix.isUnit_det_of_right_inverse (B := nv Q n r j (cHat Q r c) * upperLeftBlockEmbed n (cMat Q r (fun i => -c i))) ?_
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc (nv Q n r j w), hinv1, Matrix.one_mul]
    exact upperLeftBlockEmbed_columnMatrix_mul_neg Q (by omega) (by omega) c _ (fun i => by ring)
  rw [e1, ← Matrix.mul_assoc (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) q.2.2.1.2), e2, e3]
  exact argEq P _ _ _ _ _ _ hP hs
end

section
variable {n r j a : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r) (ha : a + n = j + r)
include h1 h2 h3 h4 h5 ha

theorem sd_pt (v : Fin r → Q.x.K) (X X' : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (i m : Fin n) (him : i.val + 1 = m.val) :
    Q.splitBlockSectionMatrix n r j X' (movedUpperCoords Q n r j v yd X' yk) yk (fun _ => 0) i m =
      Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i m - (if i.val + 1 = j then xv Q X' v ⟨j - r - 1, by omega⟩ else 0) := by
  have hrf : ∀ h : m.val - r < n - r, m.val ≤ j → sectionRowEntry Q n r j yk ⟨m.val - r, h⟩ = if m.val = j then 1 else 0 := by
    intro h hmj; simp only [sectionRowEntry]; split_ifs <;> first | rfl | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega)
  simp only [QS.splitBlockSectionMatrix, of_apply, movedUpperCoords]
  split_ifs <;> first | (simp; done) | (exfalso; (try simp only [Fin.ext_iff, Fin.val_mk, Fin.lt_def, Fin.le_def, Fin.val_castLE] at *) <;> omega) | skip
  all_goals first
    | (rw [hrf _ (by omega), if_pos (by omega), mul_one, show (⟨i.val - r, by omega⟩ : Fin (j - r)) = ⟨j - r - 1, by omega⟩ from
        Fin.ext (by show i.val - r = j - r - 1; omega)])
    | (rw [hrf _ (by omega), if_neg (by omega)]; simp only [mul_zero, sub_zero])

theorem sd_sum (v : Fin r → Q.x.K) (X X' : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) :
    (∑ i : Fin n, ∑ m : Fin n, if i.val + 1 = m.val then Q.splitBlockSectionMatrix n r j X' (movedUpperCoords Q n r j v yd X' yk) yk (fun _ => 0) i m else 0) =
      (∑ i : Fin n, ∑ m : Fin n, if i.val + 1 = m.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i m else 0) -
        xv Q X' v ⟨j - r - 1, by omega⟩ := by
  have e : ∀ i m : Fin n, (if i.val + 1 = m.val then Q.splitBlockSectionMatrix n r j X' (movedUpperCoords Q n r j v yd X' yk) yk (fun _ => 0) i m else 0) =
      (if i.val + 1 = m.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i m else 0) -
        (if i.val + 1 = m.val ∧ i.val + 1 = j then xv Q X' v ⟨j - r - 1, by omega⟩ else 0) := by
    intro i m
    by_cases him : i.val + 1 = m.val
    · rw [if_pos him, if_pos him, sd_pt Q h1 h2 h3 h4 h5 ha v X X' yd yk i m him]
      by_cases hij : i.val + 1 = j
      · rw [if_pos hij, if_pos ⟨him, hij⟩]
      · rw [if_neg hij, if_neg (fun h => hij h.2)]
    · rw [if_neg him, if_neg him, if_neg (fun h => him h.1), sub_zero]
  simp only [e, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single ⟨j - 1, by omega⟩, Finset.sum_eq_single ⟨j, h4⟩]
  · rw [if_pos ⟨by show j - 1 + 1 = j; omega, by show j - 1 + 1 = j; omega⟩]
  · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext (by have := h.1; simp only [Fin.val_mk] at this; show b.val = j; omega)))]
  · simp
  · intro b _ hb; refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (fun h => hb (Fin.ext (by have := h.2; show b.val = j - 1; omega)))]
  · simp

theorem psi_eq (v : Fin r → Q.x.K) (X X' : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) :
    Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j X' (movedUpperCoords Q n r j v yd X' yk) yk (fun _ => 0)) =
      Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)) * (Q.D.ψ (-(xv Q X' v ⟨j - r - 1, by omega⟩)) : ℂ) := by
  simp only [QS.splitOrbitalSuperdiagonalCharacter]
  rw [sd_sum Q h1 h2 h3 h4 h5 ha, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem sectionRowTail_zero (yk : QL.TYk n r j → Q.x.K) (h0 : 0 < n - (j - 1) - 1) : sectionRowTail Q n r j yk ⟨0, h0⟩ = 1 := by
  simp only [sectionRowTail]; rw [dif_pos (by show j - r + 0 < n - r; omega)]
  simp only [sectionRowEntry]; rw [if_pos (by show j - r + 0 = j - r; omega)]

theorem col2 (c : Fin a → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    firstColumn Q (n := n) (j := j) (fun p => columnRowProduct Q n r j (cHat Q r c) yk p + z p) - cHat Q r c = firstColumn Q z := by
  funext i
  have h0 : 0 < n - (j - 1) - 1 := by omega
  simp only [firstColumn, Pi.sub_apply, dif_pos h0, columnRowProduct, sectionRowTail_zero Q h1 h2 h3 h4 h5 ha yk h0]; ring

theorem col1 (c : Fin a → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) :
    cMat Q r c *ᵥ (firstColumn Q (n := n) (j := j) (fun p => columnRowProduct Q n r j (cHat Q r c) yk p + zC Q c z p) - cHat Q r c) =
      firstColumn Q z := by
  rw [col2 Q h1 h2 h3 h4 h5 ha c yk (zC Q c z)]
  set y := firstColumn Q (n := n) (j := j) (zC Q c z) with hy
  have h0 : 0 < n - (j - 1) - 1 := by omega
  have hy' : ∀ m : Fin r, y m = z (m, ⟨0, h0⟩) - (if h : m.val < a then c ⟨m.val, h⟩ * z (⟨a, by omega⟩, ⟨0, h0⟩) else 0) := by
    intro m; simp only [hy, firstColumn, dif_pos h0, zC]
    by_cases hm : m.val < a
    · rw [dif_pos ⟨hm, by omega⟩, dif_pos hm]
    · rw [dif_neg (fun h => hm h.1), dif_neg hm]
  funext i
  simp only [Matrix.mulVec, dotProduct, cMat, of_apply]
  by_cases hi : i.val < a
  · rw [Fintype.sum_eq_add i ⟨a, by omega⟩ (by intro e; rw [Fin.ext_iff] at e; simp only at e; omega)]
    · rw [if_pos rfl, if_neg (by intro e; rw [Fin.ext_iff] at e; simp only at e; omega), dif_pos ⟨hi, rfl⟩, hy', hy',
        dif_pos hi, dif_neg (lt_irrefl a)]
      simp only [firstColumn, dif_pos h0]; ring
    · intro x ⟨hx1, hx2⟩
      rw [if_neg (Ne.symm hx1), dif_neg (fun h => hx2 (Fin.ext h.2)), zero_mul]
  · rw [Fintype.sum_eq_single i]
    · rw [if_pos rfl, one_mul, hy', dif_neg hi, sub_zero]; simp only [firstColumn, dif_pos h0]
    · intro x hx; rw [if_neg (Ne.symm hx), dif_neg (fun h => hi h.1), zero_mul]
end

theorem circ_unit (z : Circle) : conj (z : ℂ) * (z : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

theorem pointwise {n r j : ℕ} (h1 : 2 * r < n) (h2 : 0 < r) (h3 : r < j) (h4 : j < n) (h5 : n < j + r)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h : j - 1 + r - n + 1 + 1 = j + r - n + 1) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K)
    (c : Fin (j - 1 + r - n + 1) → Q.x.K) (f : (Fin r → Q.x.K) → (Fin r → Q.x.K) → ℂ) (q : MixedParameterSpace Q n r j) :
    MixedIntegrand Q n r j Φ a₁ a₂ (extendByZeroColumn Q h U) (ColumnMoveMap Q n r j _ c q) *
        (Q.D.ψ (-(∑ i, lastRow Q (ColumnMoveMap Q n r j _ c q).1 i * cHat Q r c i)) : ℂ) *
        f (cMat Q r c *ᵥ (firstColumn Q (ColumnMoveMap Q n r j _ c q).2.2.1.2 - cHat Q r c)) (firstColumn Q (ColumnMoveMap Q n r j _ c q).2.2.2.2 - cHat Q r c) =
      MixedIntegrand Q n r j Φ a₁ a₂ (extendByColumn Q h U c) q * f (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) := by
  have ha : (j - 1 + r - n + 1) + n = j + r := by omega
  have hlast : (∑ i, lastRow Q (ColumnMoveMap Q n r j _ c q).1 i * cHat Q r c i) =
      xv Q (newX Q c q.1) (cHat Q r c) ⟨j - r - 1, by omega⟩ := by
    simp only [xv]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lastRow]; rw [dif_pos (by omega)]; rfl
  have hc1 : cMat Q r c *ᵥ (firstColumn Q (ColumnMoveMap Q n r j _ c q).2.2.1.2 - cHat Q r c) = firstColumn Q q.2.2.1.2 :=
    col1 Q h1 h2 h3 h4 h5 ha c q.2.2.1.1 q.2.2.1.2
  have hc2 : firstColumn Q (ColumnMoveMap Q n r j _ c q).2.2.2.2 - cHat Q r c = firstColumn Q q.2.2.2.2 :=
    col2 Q h1 h2 h3 h4 h5 ha c q.2.2.2.1 q.2.2.2.2
  have hpsi : Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j (ColumnMoveMap Q n r j _ c q).1 (ColumnMoveMap Q n r j _ c q).2.1 (ColumnMoveMap Q n r j _ c q).2.2.1.1 (fun _ => 0)) =
      Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0)) *
        (Q.D.ψ (-(xv Q (newX Q c q.1) (cHat Q r c) ⟨j - r - 1, by omega⟩)) : ℂ) :=
    psi_eq Q h1 h2 h3 h4 h5 ha (cHat Q r c) q.1 (newX Q c q.1) q.2.1 q.2.2.1.1
  have hq2 : (ColumnMoveMap Q n r j _ c q).2.2.2.1 = q.2.2.2.1 := rfl
  rw [hlast, hc1, hc2, MixedIntegrand, MixedIntegrand, key_mat Q h1 h2 h3 h4 h5 ha h rfl U c a₁ a₂ q, hpsi, hq2, map_mul]
  have hu := circ_unit (Q.D.ψ (-(xv Q (newX Q c q.1) (cHat Q r c) ⟨j - r - 1, by omega⟩)))
  linear_combination (Φ ((Q.splitBlockSectionMatrix n r j (ColumnMoveMap Q n r j _ c q).1 (ColumnMoveMap Q n r j _ c q).2.1 (ColumnMoveMap Q n r j _ c q).2.2.1.1 (fun _ => 0) *
        Q.nZS n r (j - 1) (ColumnMoveMap Q n r j _ c q).2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT (extendByZeroColumn Q h U)) * a₁))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
      (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) (ColumnMoveMap Q n r j _ c q).2.2.2.2 * upperLeftBlockEmbed n a₂)) *
    conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2.1.1 (fun _ => 0))) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j 0 0 q.2.2.2.1 (fun _ => 0)) *
    f (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2)) * hu
end ArtinGaloisProofs.ColumnMove
