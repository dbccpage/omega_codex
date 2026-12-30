import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.TestFunctionBound
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.OrbitBound
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitMatrixBounds
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem inv_bdd (m : ℕ) (κ : Q.x.K) (R : ℝ) : ∃ R' : ℝ, ∀ A : Matrix (Fin m) (Fin m) Q.x.K, A.det = κ →
    (∀ i c, ‖A i c‖ ≤ R) → ∀ i c, ‖A⁻¹ i c‖ ≤ R' := by
  set S : Set (Matrix (Fin m) (Fin m) Q.x.K) := {s | s.det = κ} ∩
    Set.pi Set.univ (fun i => Set.pi Set.univ fun c => Metric.closedBall 0 R)
  have hS : IsCompact S := by
    refine IsCompact.inter_left ?_ (isClosed_eq (continuous_id.matrix_det) continuous_const)
    exact isCompact_univ_pi fun i => isCompact_univ_pi fun c => isCompact_closedBall 0 R
  have hc : Continuous fun A : Matrix (Fin m) (Fin m) Q.x.K => Ring.inverse κ • A.adjugate :=
    (continuous_const_smul _).comp continuous_id.matrix_adjugate
  obtain ⟨R', -, hR'⟩ := entry_bound Q (hS.image hc)
  refine ⟨R', fun A hd hb i c => ?_⟩
  have hA : A ∈ S := ⟨hd, fun i _ c _ => by simpa [Metric.mem_closedBall, dist_zero_right] using hb i c⟩
  have := hR' _ ⟨A, hA, rfl⟩ i c
  rwa [Matrix.inv_def, hd]

theorem mul_bdd {m : ℕ} {A B : Matrix (Fin m) (Fin m) Q.x.K} {R1 R2 : ℝ} (h1 : ∀ i c, ‖A i c‖ ≤ R1)
    (h2 : ∀ i c, ‖B i c‖ ≤ R2) : ∀ i c, ‖(A * B) i c‖ ≤ m * (R1 * R2) := by
  intro i c
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ t ∈ (Finset.univ : Finset (Fin m)), ‖A i t * B t c‖ ≤ R1 * R2 := fun t _ => by
    rw [norm_mul]; exact mul_le_mul (h1 i t) (h2 t c) (norm_nonneg _) ((norm_nonneg _).trans (h1 i t))
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fixed_bdd {m : ℕ} (A : Matrix (Fin m) (Fin m) Q.x.K) : ∃ R : ℝ, ∀ i c, ‖A i c‖ ≤ R := by
  refine ⟨∑ i, ∑ c, ‖A i c‖, fun i c => ?_⟩
  calc ‖A i c‖ ≤ ∑ c, ‖A i c‖ :=
        Finset.single_le_sum (f := fun c => ‖A i c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
    _ ≤ ∑ i, ∑ c, ‖A i c‖ := Finset.single_le_sum (f := fun i => ∑ c, ‖A i c‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem mul_apply_of_row_eq_single {K : Type} [CommRing K] {m : ℕ} {A B : Matrix (Fin m) (Fin m) K} {t : Fin m}
    (h : ∀ c, A t c = if t = c then 1 else 0) (c : Fin m) : (A * B) t c = B t c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [h, if_pos rfl, one_mul]
  · intro s _ hs; rw [h, if_neg (Ne.symm hs), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ t) hh

theorem mul_apply_of_col_eq_single {K : Type} [CommRing K] {m : ℕ} {A B : Matrix (Fin m) (Fin m) K} {t : Fin m}
    (h : ∀ s, B s t = if s = t then 1 else 0) (i : Fin m) : (A * B) i t = A i t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  · rw [h, if_pos rfl, mul_one]
  · intro s _ hs; rw [h, if_neg hs, mul_zero]
  · intro hh; exact absurd (Finset.mem_univ t) hh

theorem rowEq {K : Type} [CommRing K] {m : ℕ} {A A' B : Matrix (Fin m) (Fin m) K} {i : Fin m}
    (h : ∀ t, A i t = A' i t) (c : Fin m) : (A * B) i c = (A' * B) i c := by
  simp only [Matrix.mul_apply, h]

def Tm (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i c =>
  if i = c then 1 else if h : r ≤ i.val ∧ c.val < r then -(2 * Q.dv * Q.e.f (X ⟨i.val - r, by omega⟩ ⟨c.val, h.2⟩)) else 0

theorem sX_mul_Tm_eq_one (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Q.sX n r X * Tm Q n r X = 1 := by
  refine Matrix.ext fun i c => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : r ≤ i.val
  · by_cases hc : c.val < r
    · have hic : i ≠ c := fun e => by subst e; omega
      rw [Fintype.sum_eq_add i c hic (fun t ht => ?_), if_neg hic]
      · have hcc : ¬ (r ≤ c.val ∧ c.val < r) := by omega
        simp only [QS.sX, Tm, Matrix.of_apply, if_true, eq_self_iff_true, dif_pos (And.intro hi hc), if_neg hic, dif_neg hcc]
        ring
      · simp only [QS.sX, Tm, Matrix.of_apply, if_neg (Ne.symm ht.1), if_neg ht.2]
        split_ifs <;> first | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff] at *; omega) | simp
    · rw [Fintype.sum_eq_single c (fun t ht => ?_)]
      · have h1 : ¬ (r ≤ c.val ∧ c.val < r) := by omega
        have h2 : ¬ (r ≤ i.val ∧ c.val < r) := by omega
        simp only [QS.sX, Tm, Matrix.of_apply, if_true, eq_self_iff_true, dif_neg h1, dif_neg h2, mul_one]
      · have h1 : ¬ (r ≤ t.val ∧ c.val < r) := by omega
        simp only [Tm, Matrix.of_apply, if_neg ht, dif_neg h1, mul_zero]
  · rw [Fintype.sum_eq_single i (fun t ht => ?_)]
    · have h1 : ¬ (r ≤ i.val ∧ i.val < r) := by omega
      have h2 : ¬ (r ≤ i.val ∧ c.val < r) := by omega
      simp only [QS.sX, Tm, Matrix.of_apply, if_true, eq_self_iff_true, dif_neg h1, dif_neg h2, one_mul]
    · have h1 : ¬ (r ≤ i.val ∧ t.val < r) := by omega
      simp only [QS.sX, Matrix.of_apply, if_neg (Ne.symm ht), dif_neg h1, zero_mul]

theorem lowerLeftUnipotent_inv (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X)⁻¹ = Tm Q n r X :=
  Matrix.inv_eq_right_inv (sX_mul_Tm_eq_one Q n r X)


theorem two_mul_delta_ne_zero : (2 : Q.x.K) * Q.dv ≠ 0 := fun h => Q.Dy.ne <| AddChar.ext _ _ fun a => by
  show Q.Dy.ψ a = (1 : AddChar Q.y.K Circle) a
  rw [Q.psiF, show (2 : Q.x.K) * algebraMap k Q.x.K G.δ = 0 from h, zero_mul, AddChar.map_zero_eq_one,
    AddChar.one_apply]

section ent
variable (n r j : ℕ)

theorem splitBlockSectionMatrix_zero_apply_of_col_lt (hn : 2 * r < n) (hj : r ≤ j) (hjn : j < n) (yk : QL.TYk n r j → Q.x.K) (i c : Fin n)
    (hc : c.val < n - r + (j + r - n)) : Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) i c = if i = c then 1 else 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem Y_low_j (hn : 2 * r < n) (hj : r ≤ j) (hjn : j < n) (yk : QL.TYk n r j → Q.x.K) (i c : Fin n)
    (hi : i.val < j) : Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) i c = if i = c then 1 else 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem Y_zero_lt (hn : 2 * r < n) (hj : r ≤ j) (hjn : j < n) (yk : QL.TYk n r j → Q.x.K) (i t : Fin n)
    (hti : t.val < i.val) : Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) i t = 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem splitBlockSectionMatrix_zero_apply_baseCoord (hn : 2 * r < n) (yk : QL.TYk n r j → Q.x.K) (s : QL.TYk n r j) :
    Q.splitBlockSectionMatrix n r j 0 0 yk (fun _ => 0) ⟨s.1.1.val + r, by have := s.1.1.isLt; omega⟩
      ⟨s.1.2.val + r, by have := s.1.2.isLt; omega⟩ = yk s := by
  obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := s
  simp only [Fin.lt_def] at hab
  dsimp only at ha hb
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs with h0 h1 h2
  all_goals first | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | skip
  congr 1
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> simp

theorem upperRightUnipotent_apply_of_col_lt (hj : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) (t : Fin n) (ht : t.val < r) (s : Fin n) :
    Q.nZS n r j z s t = if s = t then 1 else 0 := by
  simp only [QS.nZS, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem factoredUnipotentSection_col (hj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (s t : Fin n) (ht : t.val < r) :
    Q.factoredUnipotentSection n r j X yd yk z s t = Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) s t := by
  rw [QS.factoredUnipotentSection]; exact mul_apply_of_col_eq_single (upperRightUnipotent_apply_of_col_lt Q n r j hj z t ht) s

theorem splitBlockSectionMatrix_top_row_apply (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (m t : Fin n) (hm : m.val < r) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) m t = if m = t then 1 else 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem splitBlockSectionMatrix_apply_eq_zero_of_le_of_lt (hj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (i t : Fin n) (hi : j ≤ i.val) (ht : t.val < r) : Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i t = 0 := by
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem upperLeftBlockEmbed_apply_eq_zero_of_le_of_lt {x : LocalCorrespondence.LF} (E : Matrix (Fin r) (Fin r) x.K) (t c : Fin n) (ht : r ≤ t.val) (hc : c.val < r) :
    upperLeftBlockEmbed n E t c = 0 := by
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem G_low (hj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (E : Matrix (Fin r) (Fin r) Q.x.K) (i c : Fin n) (hi : j ≤ i.val)
    (hc : c.val < r) : (Q.factoredUnipotentSection n r j X yd yk z * upperLeftBlockEmbed n E) i c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val < r
  · rw [factoredUnipotentSection_col Q n r j hj X yd yk z i t ht, splitBlockSectionMatrix_apply_eq_zero_of_le_of_lt Q n r j hj X yd yk i t hi ht, zero_mul]
  · rw [upperLeftBlockEmbed_apply_eq_zero_of_le_of_lt n r E t c (by omega) hc, mul_zero]

theorem G_top (hj : r ≤ j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (E : Matrix (Fin r) (Fin r) Q.x.K) (m c : Fin n) (hm : m.val < r)
    (hc : c.val < r) : (Q.factoredUnipotentSection n r j X yd yk z * upperLeftBlockEmbed n E) m c = E ⟨m.val, hm⟩ ⟨c.val, hc⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [factoredUnipotentSection_col Q n r j hj X yd yk z m m hm, splitBlockSectionMatrix_top_row_apply Q n r j X yd yk m m hm, if_pos rfl, one_mul]
    simp [upperLeftBlockEmbed, hm, hc]
  · intro t _ ht
    by_cases h : t.val < r
    · rw [factoredUnipotentSection_col Q n r j hj X yd yk z m t h, splitBlockSectionMatrix_top_row_apply Q n r j X yd yk m t hm, if_neg (Ne.symm ht), zero_mul]
    · rw [upperLeftBlockEmbed_apply_eq_zero_of_le_of_lt n r E t c (by omega) hc, mul_zero]
  · simp

theorem E_diag (L : ℕ) (U : QL.Tri L → Q.x.K) (m : Fin r) : Q.upperLeftEmbedSplit L r (Q.uT U) m m = 1 := by
  simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

theorem E_off (L : ℕ) (U : QL.Tri L → Q.x.K) (m c : Fin r) (hm : L ≤ m.val + 1) (hmc : m ≠ c) :
    Q.upperLeftEmbedSplit L r (Q.uT U) m c = 0 := by
  simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.val_mk] at *; omega) | simp_all

end ent
end ArtinGaloisProofs.OrbitMatrixBounds
