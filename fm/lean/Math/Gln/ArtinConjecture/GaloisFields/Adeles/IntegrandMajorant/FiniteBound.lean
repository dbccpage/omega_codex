import Gln.ArtinConjecture.GaloisFields.Statements.IntegrandMajorant.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SupportBox
import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.BlockDenominators
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MajorantFiniteBound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGaloisProofs.SliceMinorEstimates
variable {k : Fld} [NumberField k] [IsCMField k]

variable (k) in
def FiniteIntegralAdeles₂ : Subring (RamanujanSelberg.Ad k) where
  carrier := {x | ∀ w : RamanujanSelberg.Pl k, ‖sndW w x‖ ≤ 1}
  one_mem' w := by rw [map_one, norm_one]
  zero_mem' w := by rw [map_zero, norm_zero]; exact zero_le_one
  mul_mem' {x y} hx hy w := by rw [map_mul, norm_mul]; exact mul_le_one₀ (hx w) (norm_nonneg _) (hy w)
  add_mem' {x y} hx hy w := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx w) (hy w))
  neg_mem' {x} hx w := by rw [map_neg, norm_neg]; exact hx w

theorem bd_iff (D : ℕ) (x : RamanujanSelberg.Ad k) : Bd (FiniteIntegralAdeles₂ k) D x ↔ ∀ w : RamanujanSelberg.Pl k, ‖(D : w.adicCompletion k) * x.2 w‖ ≤ 1 :=
  forall_congr' fun w => by rw [map_mul, map_natCast]; rfl

theorem adelicDenominatorBound_of_finiteIntegral {D : ℕ} {x : RamanujanSelberg.Ad k} (h : Bd (FiniteIntegralAdeles₂ k) D x) : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.HasBoundedDenominator D x := fun w =>
  (Valued.toNormedField.norm_le_one_iff).mp ((bd_iff D x).mp h w)

theorem am_neg (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (x : AntiInvariantAdeles c) : c x.1 = -x.1 := by
  obtain ⟨x, hx⟩ := x
  show c x = -x
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact hy
  | zero => simp
  | add y y' _ _ h h' => rw [map_add, h, h', neg_add]
  | neg y _ h => rw [map_neg, h]

theorem coords (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0)
    (E : ℕ) (hE : ∀ i j, Bd (FiniteIntegralAdeles₂ k) E ((a⁻¹).val i j)) (i j : Fin (2 * n + 1)) (hij : i < j) :
    Bd (FiniteIntegralAdeles₂ k) ((2 * Lv * E) ^ (4 * (2 * n + 1) + 8)) (SliceUnipotent g.c b i j) := by
  have hr : 2 * r < 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  obtain ⟨z, hzc, hent⟩ := hsz.supp _ (act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))) hΦ
  set S := g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)) with hS
  have hxv : (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)).val = blk a.val * SliceUnipotent g.c b := by
    rw [Units.val_mul, unitOfMatrix_val₂ _ (isUnit_blk hrN _ a.isUnit), unitOfMatrix_val₂ _ (isUnit_unitri _ (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b))]
  refine core g.c hinv ?_ (m := 2 * n + 1 - 2 * r) (by omega) h1 (SliceUnipotent g.c b) S.val a.val (a⁻¹).val (Units.inv_mul a)
    (Units.mul_inv a) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (fun i j hi e => Umat_eq_zero_of_bottom_row g.c b i j (by omega) e)
    (fun i j hj e => Umat_eq_zero_of_left_column g.c b i j hj e) ?_ z.val hzc Lv E ?_ hE ?_ ?_ i j hij
  · intro x hx w
    show ‖(g.c x).2 w‖ ≤ 1
    rw [hC2]; exact hx (conjOf w)
  · intro i j hi hj hlt
    have e : SliceUnipotent g.c b i j = (b.1 ⟨(i, j), hlt, hi, by simp only; omega⟩).1 := by
      simp only [SliceUnipotent, of_apply]
      rw [if_neg hlt.ne, dif_pos ⟨hlt, by rw [Fin.lt_def] at hlt; omega, by rw [Fin.lt_def] at hlt; omega⟩,
        dif_pos ⟨hi, by omega⟩]
    rw [e]; exact am_neg g.c _
  · intro i j
    rw [bd_iff]
    intro w
    have h := (Valued.toNormedField.norm_le_one_iff).mpr (hent w i j)
    rw [localComponent_scalar_mul_apply] at h
    exact h
  · intro p q
    have e : (⟨r + (2 * n + 1 - 2 * r) + p.val, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * n + 1 - r + p.val, by omega⟩ :=
      Fin.ext (by show _ + _ = _ + _; omega)
    rw [e, hS, act_row g hr hrN a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (Umat_eq_zero_of_bottom_row g.c b) p q, blk_left hrN,
      dif_pos p.isLt]
    rfl
  · intro p q
    have hs0 : IsUnit (adelicSliceBasePoint (k := k) (2 * n + 1) r) := isUnit_of_sq (perm_sq (by omega) _ (adelicSliceBasePoint_apply (by omega)))
    have hxs : (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)).val * S.val =
        adelicSliceBasePoint (2 * n + 1) r * (g.bar (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))).val := by
      conv_rhs => rw [← unitOfMatrix_val₂ (adelicSliceBasePoint (2 * n + 1) r) hs0]
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      simp only [hS, GlobalChoices.act, mul_assoc, mul_inv_cancel_left]
    have h := congrFun (congrFun hxs ⟨r + p.val, by omega⟩) q
    rw [bar_val, hxv, Matrix.mul_apply, Matrix.mul_apply] at h
    have hsg : sg (2 * n + 1) r (r + p.val) = r + p.val := by
      unfold sg; rw [if_neg (by omega), if_neg (by omega)]
    simp only [adelicSliceBasePoint_apply (show 2 * r ≤ 2 * n + 1 by omega), hsg] at h
    simp only [Matrix.map_apply, blk_left hrN, dif_neg (show ¬ r + p.val < r by omega)] at h
    rw [h, Finset.sum_eq_single (⟨r + p.val, by omega⟩ : Fin (2 * n + 1))]
    · rw [if_pos rfl, one_mul, dif_neg (show ¬ r + p.val < r by omega)]
    · intro l _ hl
      rw [if_neg (fun e => hl (Fin.ext e)), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem kFin_holds₂ : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.MajorantFiniteFactor := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.MajorantFiniteFactor
  intro _ _ _ k _ _ g n hk
  obtain ⟨hinv, hC2⟩ := conjStd k g.c g.hc
  set d := Module.finrank ℚ k with hd
  set P := 4 * (2 * n + 1) + 8 with hP
  set Ke := 2 * n * (2 * n + 1 + 2 * n + 1) + (2 * n * d + 1) * (2 * n + 1) with hKe
  refine ⟨(((1 + Ke) * P + 2 * n * d : ℕ) : ℝ), (2 : ℝ) ^ P, fun Φf B Lv y _ _ hsz r hr t a => ⟨Set.univ, univ_mem,
    fun _ _ _ => Set.mem_univ _, ?_⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
  have hL : 0 < Lv := hsz.pos
  have hLv1 : (1 : ℝ) ≤ Lv := by exact_mod_cast hL
  have hX : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv1 (le_max_left _ _)
  have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ P := one_le_pow₀ one_le_two
  simp only [Real.rpow_natCast]
  by_cases hex : ∃ (a0 : RamanujanSelberg.G k r) (b0 : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a0 v = RamanujanSelberg.q v.1 ^ (-t v)) ∧
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a0.val) * GlobalChoices.un (SliceUnipotent g.c b0))) ≠ 0
  swap
  · refine ⟨1, one_pos, ?_, fun a' _ b hcn hΦ => absurd ⟨a', b, hcn, hΦ⟩ hex⟩
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hX)
  obtain ⟨a0, b0, hsl0, hΦ0⟩ := hex
  obtain ⟨z, hz, hb⟩ := loc_bound g hinv hC2 hr a0 b0 Φf B Lv y hsz hΦ0
  set e : ValuationSlice k := eS (k := k) r hL h1 with he
  have he0 : ∀ v, 0 ≤ e v := fun v => by rw [he, sliceExponent_apply]; positivity
  have hnn : ∀ v, 0 ≤ (t + e) v := fun v => by
    show 0 ≤ t v + e v
    exact lower r hL h1 t (fun v => by have := place_bound g a0 Lv z hz hb v; rw [hsl0 v] at this; exact this) v
  have hNtR : ((Ideal.absNorm (SliceIdeal (t + e)) : ℕ) : ℝ) = t.Q * e.Q := by rw [absNorm_Id _ hnn, Q_add]
  have hNt0 : 0 < Ideal.absNorm (SliceIdeal (t + e)) := by
    have := Q_pos (t + e)
    rw [← absNorm_Id _ hnn] at this
    exact_mod_cast this
  set Nt := Ideal.absNorm (SliceIdeal (t + e)) with hNtd
  set K := 2 * r * (2 * n + 1 + 2 * r + 1) with hKd
  set E := Lv ^ K * Nt ^ (2 * r + 1) with hEd
  have hE0 : 0 < E := Nat.mul_pos (pow_pos hL _) (pow_pos hNt0 _)
  have hQe := Q_eS_le_level_pow (k := k) r hL h1
  have hQe0 : 0 ≤ e.Q := (Q_pos e).le
  have hLX : (Lv : ℝ) ≤ Lv * max 1 t.Q := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hQX : max 1 t.Q ≤ Lv * max 1 t.Q := le_mul_of_one_le_left (by positivity) hLv1
  set X : ℝ := Lv * max 1 t.Q with hXd
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hrd : r * d ≤ n * d := Nat.mul_le_mul_right _ h2
  have hEX : (E : ℝ) ≤ X ^ Ke := by
    have hN1 : t.Q * e.Q ≤ X * X ^ (2 * r * d) :=
      (mul_le_mul (le_max_right _ _) hQe hQe0 (by positivity)).trans
        (mul_le_mul hQX (pow_le_pow_left₀ (by positivity) hLX _) (by positivity) (by positivity))
    have hN0 : 0 ≤ t.Q * e.Q := mul_nonneg (Q_pos t).le hQe0
    rw [hEd, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hNtR]
    calc (Lv : ℝ) ^ K * (t.Q * e.Q) ^ (2 * r + 1) ≤ X ^ K * (X * X ^ (2 * r * d)) ^ (2 * r + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hLX _) (pow_le_pow_left₀ hN0 hN1 _) (by positivity) (by positivity)
      _ = X ^ (K + (2 * r * d + 1) * (2 * r + 1)) := by ring
      _ ≤ X ^ Ke := by
          refine pow_le_pow_right₀ hX ?_
          rw [hKd, hKe]
          nlinarith
  refine ⟨(2 * Lv * E) ^ P, pow_pos (Nat.mul_pos (Nat.mul_pos two_pos hL) hE0) _, ?_, fun a' _ b hcn hΦ => ?_⟩
  · rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
    calc (2 * (Lv : ℝ) * E) ^ P ≤ (2 * X * X ^ Ke) ^ P :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hLX zero_le_two) hEX
            (by positivity) (by positivity)) _
      _ = 2 ^ P * X ^ ((1 + Ke) * P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) (by positivity)
  have hΦ' : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a'.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 := hΦ
  have hE : ∀ i j, Bd (FiniteIntegralAdeles₂ k) E ((a'⁻¹).val i j) := fun i j => by
    rw [bd_iff]
    intro w
    have hbox := (box_place g hinv hC2 h1 h2 a' b Φf B Lv y hsz hΦ' t hcn
      (fun w => ‖(Nt : w.adicCompletion k)‖) (fun w => norm_nonneg _) (fun w => norm_level_le_one Nt w)
      (fun w => norm_absNorm_sliceIdeal_mul_pow_le_one g hC2 t e hnn he0 w) (fun w => natConj g hC2 Nt w) w).2 i j
    rw [norm_mul, hEd, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, norm_mul, norm_pow, norm_pow, ← cpt_val]
    exact hbox
  have hU := coords g hinv hC2 h1 h2 a' b Φf B Lv y hsz hΦ' E hE
  refine ⟨hsz.sup _ (act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))), ?_, fun p => ?_, fun p => ?_⟩
  · have h0 : (1 : ℝ) ≤ t.Q * e.Q := by rw [← hNtR]; exact_mod_cast hNt0
    calc t.Q⁻¹ ≤ e.Q := by
          rw [inv_le_iff_one_le_mul₀' (Q_pos t)]; exact h0
      _ ≤ (Lv : ℝ) ^ (2 * r * d) := hQe
      _ ≤ X ^ (2 * r * d) := pow_le_pow_left₀ (by positivity) hLX _
      _ ≤ X ^ ((1 + Ke) * P + 2 * n * d) := pow_le_pow_right₀ hX (by nlinarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC1
  · obtain ⟨⟨i, j⟩, hlt, hi, hj⟩ := p
    have h := hU i j hlt
    have hlt' : i.val < j.val := hlt
    have hi' : r ≤ i.val := hi
    have hj' : j.val < 2 * n + 1 - r := hj
    have e : SliceUnipotent g.c b i j = (b.1 ⟨(i, j), hlt, hi, hj⟩).1 := by
      simp only [SliceUnipotent, of_apply]
      rw [if_neg (show i ≠ j from hlt.ne), dif_pos (⟨hlt, by omega, by omega⟩ : i < j ∧ ¬ j.val < r ∧ ¬ 2 * n + 1 - r ≤ i.val),
        dif_pos ⟨hi, hj⟩]
    rw [e] at h
    exact adelicDenominatorBound_of_finiteIntegral h
  · obtain ⟨⟨i, j⟩, hlt, hj, hi, hn⟩ := p
    have h := hU i j hlt
    have e : SliceUnipotent g.c b i j = b.2 ⟨(i, j), hlt, hj, hi, hn⟩ := by
      simp only [SliceUnipotent, of_apply]
      rw [if_neg (show i ≠ j from hlt.ne), dif_pos (⟨hlt, hj, hi⟩ : i < j ∧ ¬ j.val < r ∧ ¬ 2 * n + 1 - r ≤ i.val),
        dif_neg hn]
    rw [e] at h
    exact adelicDenominatorBound_of_finiteIntegral h

end ArtinGaloisProofs.MajorantFiniteBound

theorem ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.kFin_holds : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.MajorantFiniteFactor := ArtinGaloisProofs.MajorantFiniteBound.kFin_holds₂
