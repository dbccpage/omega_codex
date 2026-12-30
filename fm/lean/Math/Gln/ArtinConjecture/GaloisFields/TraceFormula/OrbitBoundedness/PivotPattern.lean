import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.DiagonalBlockFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)
variable {n r j : ℕ}

theorem isUnit_det_sM (h2r : 2 * r < n) (hrj : r ≤ j) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (ha₁ : IsUnit a₁.det)
    (ha₂ : IsUnit a₂.det) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    IsUnit (sM Q n r j a₁ a₂ U p).det := by
  have hrn : r ≤ n := by omega
  rw [det_orbitPoint_eq_inverse_mul Q n r j hrn hrj, Ring.inverse_eq_inv]
  exact (IsUnit.mk0 _ (inv_ne_zero (det_upperLeftBlockEmbed_ne_zero hrn a₁ ha₁))).mul (IsUnit.mk0 _ (det_upperLeftBlockEmbed_ne_zero hrn a₂ ha₂))

theorem key_eq (h2r : 2 * r < n) (hrj : r ≤ j) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (ha₁ : IsUnit a₁.det)
    (ha₂ : IsUnit a₂.det) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U)) =
      (Lo Q n r j p.2.2.2.1 * Q.nZS n r j p.2.2.2.2 * (Lo Q n r j p.2.2.2.1)⁻¹) *
      (Lo Q n r j p.2.2.2.1 * upperLeftBlockEmbed n a₂ * (sM Q n r j a₁ a₂ U p)⁻¹ * upperLeftBlockEmbed n a₁⁻¹) := by
  have hrn : r ≤ n := by omega
  have hA : IsUnit (SectionLeftFactor Q n r j a₁ U p).det := by
    rw [det_sectionLeftFactor Q n r j hrn hrj]; exact IsUnit.mk0 _ (det_upperLeftBlockEmbed_ne_zero hrn a₁ ha₁)
  have hS := isUnit_det_sM Q h2r hrj a₁ a₂ ha₁ ha₂ U p
  have hL : IsUnit (Lo Q n r j p.2.2.2.1).det := by rw [Lo_det]; exact isUnit_one
  have e1 : SectionLeftFactor Q n r j a₁ U p * sM Q n r j a₁ a₂ U p = Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ p := by
    rw [sM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  have e2 : SectionLeftFactor Q n r j a₁ U p = Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ p * (sM Q n r j a₁ a₂ U p)⁻¹ := by
    rw [← e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]
  have e3 : U1 Q n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U)) =
      SectionLeftFactor Q n r j a₁ U p * upperLeftBlockEmbed n a₁⁻¹ := by
    rw [SectionLeftFactor, U1, QS.factoredUnipotentSection, Matrix.mul_assoc (Q.splitBlockSectionMatrix n r j _ _ _ _ * Q.nZS n r j _), ← upperLeftBlockEmbed_mul₄ hrn,
      Matrix.mul_assoc (Q.upperLeftEmbedSplit _ r _), Matrix.mul_nonsing_inv _ ha₁, Matrix.mul_one]
  have e4 : Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) = 1 := by
    rw [sX_mul_sX_eq_add, neg_add_cancel, sX_zero_eq_one]
  have e5 : SectionRightFactor Q n r j a₂ p = Lo Q n r j p.2.2.2.1 * Q.nZS n r j p.2.2.2.2 * upperLeftBlockEmbed n a₂ := by
    rw [SectionRightFactor, QS.factoredUnipotentSection]
  rw [e3, e2, e5]
  simp only [Matrix.mul_assoc]
  have hLL : (Lo Q n r j p.2.2.2.1)⁻¹ * Lo Q n r j p.2.2.2.1 = 1 := Matrix.nonsing_inv_mul _ hL
  rw [← Matrix.mul_assoc (Q.sX n r (-Q.shiftedIndicatorMatrix n r j)), e4, Matrix.one_mul, ← Matrix.mul_assoc (Lo Q n r j p.2.2.2.1)⁻¹, hLL,
    Matrix.one_mul]

theorem emb_q (hrn : r ≤ n) (hjn : j < n) (U : QL.Tri (j + r - n + 1) → Q.x.K) (c q : Fin r) (hq : j + 1 ≤ q.val + (n - r)) :
    Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) c q = if c = q then 1 else 0 :=
  emb_col Q U c q (by omega)

theorem G_top (hrj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (M : Matrix (Fin r) (Fin r) Q.x.K)
    (c i : Fin n) (hc : c.val < r) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j X yd yk z M) c i =
      if h : i.val < r then M ⟨c.val, hc⟩ ⟨i.val, h⟩ else Q.nZS n r j z c i := by
  rw [sXm_top Q _ c i hc, U1_top Q hrj X yd yk z M c i hc]

theorem pivot_column_entry (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (i m : Fin n) (hi : j < i.val) (hb : n - r + (j + r - n) ≤ i.val)
    (hm : j < m.val) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j X yd yk z (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U))) m
      ⟨i.val - (n - r), by omega⟩ = if m = i then -(2 * Q.dv) else 0 := by
  have hrn : r ≤ n := by omega
  rw [sXm_low Q hrn (by omega) _ m _ (by omega), U1_low Q hrj X yd yk z _ m _ (by omega), if_pos (by (first | omega | (simp only [Fin.val_mk] at *; omega)))]
  by_cases hb' : n - r + (j + r - n) ≤ m.val
  · rw [dif_pos hb', U1_top Q hrj X yd yk z _ _ _ (by (first | omega | (simp only [Fin.val_mk] at *; omega))), dif_pos (by (first | omega | (simp only [Fin.val_mk] at *; omega)))]
    rw [emb_q Q (by omega) hjn U _ _ (by (first | omega | (simp only [Fin.val_mk] at *; omega)))]
    by_cases e : m = i
    · subst e; rw [if_pos rfl, if_pos rfl]; ring
    · have e' : ¬ (⟨m.val - (n - r), by omega⟩ : Fin r) = ⟨i.val - (n - r), by omega⟩ := by
        intro h; apply e; ext; simp only [Fin.mk.injEq] at h; omega
      rw [if_neg e', if_neg e]; ring
  · have e : m ≠ i := fun e => hb' (e ▸ hb)
    rw [dif_neg hb', if_neg e]; ring

theorem pivot_column_top_entry (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (i c : Fin n) (hi : j < i.val) (hb : n - r + (j + r - n) ≤ i.val)
    (hc : c.val < r) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j X yd yk z (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U))) c
      ⟨i.val - (n - r), by omega⟩ = if c.val = i.val - (n - r) then 1 else 0 := by
  rw [G_top Q hrj X yd yk z _ c _ hc, dif_pos (by (first | omega | (simp only [Fin.val_mk] at *; omega))), emb_q Q (by omega) hjn U _ _ (by (first | omega | (simp only [Fin.val_mk] at *; omega)))]
  by_cases e : c.val = i.val - (n - r)
  · rw [if_pos (Fin.ext e), if_pos e]
  · rw [if_neg (fun h => e (by simpa using congrArg Fin.val h)), if_neg e]

theorem G_mid (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (M : Matrix (Fin r) (Fin r) Q.x.K) (m i : Fin n) (hm : j ≤ m.val) (hb : m.val < n - r + (j + r - n))
    (hir : r ≤ i.val) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j X yd yk z M) m i = Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) m i := by
  have hrn : r ≤ n := by omega
  rw [sXm_low Q hrn (by omega) _ m _ (by omega), dif_neg (by omega), sub_zero, U1_low Q hrj X yd yk z M m i hm,
    if_neg (by omega)]

theorem G_low (h2r : 2 * r < n) (hrj : r ≤ j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K)
    (M : Matrix (Fin r) (Fin r) Q.x.K) (c i : Fin n) (hc : c.val < r) (h0 : j + r ≤ n) (hir : r ≤ i.val)
    (hi : i.val < n - r) :
    (Q.sX n r (-Q.shiftedIndicatorMatrix n r j) * U1 Q n r j X yd yk z M) ⟨c.val + (n - r), by omega⟩ i =
      -(2 * Q.dv * Q.nZS n r j z c i) := by
  have hrn : r ≤ n := by omega
  rw [sXm_low Q hrn (by omega) _ _ _ (by (first | omega | (simp only [Fin.val_mk] at *; omega))), dif_pos (by (first | omega | (simp only [Fin.val_mk] at *; omega))),
    U1_low Q hrj X yd yk z M _ i (by (first | omega | (simp only [Fin.val_mk] at *; omega))), if_neg (by omega), splitBlockSectionMatrix_apply_eq_zero_of_col_lt_row Q X yd yk _ i (by (first | omega | (simp only [Fin.val_mk] at *; omega)))
    (by (first | omega | (simp only [Fin.val_mk] at *; omega))), U1_top Q hrj X yd yk z M _ i (by (first | omega | (simp only [Fin.val_mk] at *; omega))), dif_neg (by omega)]
  have : (⟨c.val + (n - r) - (n - r), by omega⟩ : Fin n) = c := by ext; simp
  rw [this]; ring

end ArtinGaloisProofs.OrbitBoundedCoordinates
