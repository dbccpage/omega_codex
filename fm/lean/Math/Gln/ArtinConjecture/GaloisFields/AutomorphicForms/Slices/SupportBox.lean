import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.AdditiveCharacterTrivial
import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceAssembly
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem det_blk {R : Type*} [CommRing R] {N r : ℕ} (h : r ≤ N) (a : Matrix (Fin r) (Fin r) R) :
    (blk a : Matrix (Fin N) (Fin N) R).det = a.det := by
  obtain ⟨m, rfl⟩ : ∃ m, N = r + m := ⟨N - r, by omega⟩
  have e : (blk a : Matrix (Fin (r + m)) (Fin (r + m)) R) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks a 0 0 1) := by
    ext i j
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;> refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · simp [blk, Matrix.reindex_apply]
    · simp [blk, Matrix.reindex_apply]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · simp [blk, Matrix.reindex_apply]
      intro e; have := congrArg Fin.val e; simp at this; omega
    · simp [blk, Matrix.reindex_apply, Matrix.one_apply]
  rw [e, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem det_act_norm (g : GlobalChoices k) (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {N r : ℕ}
    (hr : 2 * r < N) (h : r ≤ N) (a : RamanujanSelberg.G k r) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hUd : ∀ i, U i i = 1) (hUl : ∀ i j : Fin N, j < i → U i j = 0) (w : RamanujanSelberg.Pl k) :
    ‖(cpt w (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U))).val.det‖ * localAbsDet a w = localAbsDet a (conjOf w) := by
  have hXd : (GlobalChoices.un (blk a.val) * GlobalChoices.un U : RamanujanSelberg.G k N).val.det = a.val.det := by
    rw [Units.val_mul, unitOfMatrix_val₂ _ (isUnit_blk h _ a.isUnit), unitOfMatrix_val₂ _ (isUnit_unitri U hUd hUl), Matrix.det_mul,
      det_blk h, Matrix.det_of_upperTriangular (fun i j hij => hUl i j hij)]
    simp [hUd]
  have hs0 : ‖(cpt w (GlobalChoices.un (adelicSliceBasePoint (k := k) N r))).val.det‖ = 1 := by
    have e := congrArg (fun x : RamanujanSelberg.G k N => (cpt w x).val.det) (s0_sq (k := k) (by omega : 2 * r ≤ N))
    simp only [map_mul, Units.val_mul, Matrix.det_mul, map_one, Units.val_one, Matrix.det_one] at e
    have e2 := congrArg norm e
    rw [norm_mul, norm_one] at e2
    nlinarith [norm_nonneg (cpt w (GlobalChoices.un (adelicSliceBasePoint (k := k) N r))).val.det]
  set X : RamanujanSelberg.G k N := GlobalChoices.un (blk a.val) * GlobalChoices.un U
  have hinvX : ((cpt w X)⁻¹).val.det * (cpt w X).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  have hA : ‖(cpt w X).val.det‖ = localAbsDet a w := by rw [det_cpt, hXd, localAbsDet, det_cpt]
  have hA' : ‖(cpt w (g.bar X)).val.det‖ = localAbsDet a (conjOf w) := by rw [det_cpt, det_bar, hC2, hXd, localAbsDet, det_cpt]
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, hs0,
    mul_one, hA', mul_comm, ← mul_assoc]
  have h2 := congrArg norm hinvX
  rw [norm_mul, norm_one, hA] at h2
  rw [mul_comm (localAbsDet a w), h2, one_mul]

theorem norm_det_localComponent_scalar {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (w : RamanujanSelberg.Pl k) :
    ‖(cpt w (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N)).val.det‖ = ‖z.val.2 w‖ ^ N := by
  have e : (cpt w (RamanujanSelberg.blockScalarDiagonal N z : RamanujanSelberg.G k N)).val = diagonal fun _ : Fin N => z.val.2 w := by
    ext p q
    rw [cpt_val, show (RamanujanSelberg.blockScalarDiagonal N z).val = diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1 from rfl]
    by_cases e : p = q
    · subst e; rw [diagonal_apply_eq, diagonal_apply_eq, if_pos p.isLt]
    · rw [diagonal_apply_ne _ e, diagonal_apply_ne _ e]; rfl
  rw [e, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]

theorem slice_support_unitary_scalar_bound (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, (∀ w, ‖z.val.2 w‖ * ‖z.val.2 (conjOf w)‖ = 1) ∧
      (∀ w (i : Fin r) (j : Fin (2 * n + 1)), ‖(Lv : w.adicCompletion k)‖ * ‖z.val.2 w‖ *
        ‖(((blk a.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b) ⟨i.val, by omega⟩ j).2
          (conjOf w)‖ ≤ 1) ∧
      (∀ w, ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1) * ‖z.val.2 w‖ ^ (2 * n + 1) * localAbsDet a (conjOf w) ≤ localAbsDet a w) := by
  have hrN : 2 * r < 2 * n + 1 := by omega
  have hrN' : r ≤ 2 * n + 1 := by omega
  have hs : g.InAdelicSymmetricSpace (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) :=
    act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))
  obtain ⟨z, hzc, hent⟩ := hsz.supp _ hs hΦ
  refine ⟨z, fun w => ?_, fun w i j => ?_, fun w => ?_⟩
  · have h1 := congrArg (fun x : RamanujanSelberg.Ad k => x.2 w) hzc
    change z.val.2 w * (g.c z.val).2 w = 1 at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one, hC2] at h2
    exact h2
  · have h := (Valued.toNormedField.norm_le_one_iff).mpr (hent w ⟨2 * n + 1 - r + i.val, by omega⟩ j)
    rw [norm_mul, localComponent_scalar_mul_apply, norm_mul,
      act_row g hrN hrN' a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (Umat_eq_zero_of_bottom_row g.c b) i j, hC2] at h
    rw [mul_assoc]; exact h
  · have hL0 : 0 < ‖(Lv : w.adicCompletion k)‖ := localNormLevel_pos hsz.pos w
    have hb : ∀ p q, ‖(cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r))
        (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)))).val p q‖ ≤ 1 / ‖(Lv : w.adicCompletion k)‖ := fun p q => by
      have h := (Valued.toNormedField.norm_le_one_iff).mpr (hent w p q)
      rw [norm_mul] at h
      rw [le_div_iff₀' hL0]; exact h
    have hd := det_le_pow _ _ (by positivity) hb
    rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul, norm_det_localComponent_scalar] at hd
    have hdn := det_act_norm g hC2 hrN hrN' a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) w
    have hA0 : 0 ≤ localAbsDet a w := norm_nonneg _
    set D := ‖(cpt w (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)))).val.det‖
    rw [← hdn]
    have hd' : ‖z.val.2 w‖ ^ (2 * n + 1) * D * ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1) ≤ 1 := by
      calc _ ≤ (1 / ‖(Lv : w.adicCompletion k)‖) ^ (2 * n + 1) * ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = 1 := by rw [← mul_pow, one_div, inv_mul_cancel₀ hL0.ne', one_pow]
    calc ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1) * ‖z.val.2 w‖ ^ (2 * n + 1) * (D * localAbsDet a w) =
        (‖z.val.2 w‖ ^ (2 * n + 1) * D * ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1)) * localAbsDet a w := by ring
      _ ≤ 1 * localAbsDet a w := mul_le_mul_of_nonneg_right hd' hA0
      _ = localAbsDet a w := one_mul _

theorem zc (r m : ℕ) (hm : 1 ≤ m) (ζ ζ' ℓ A A' P ν : ℝ) (hζ : ζ * ζ' = 1) (hζ0 : 0 < ζ) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hνP : ν ≤ P) (hA0 : 0 ≤ A) (hAA : A * A' = P)
    (E2 : ℓ ^ r * ζ' ^ r * A ≤ 1) (E3 : ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * A' ≤ A) :
    ζ * (ℓ ^ (2 * r + m + 2 * r) * ν) ≤ 1 := by
  have hζ'0 : 0 < ζ' := by
    rcases lt_or_ge 0 ζ' with h | h
    · exact h
    · nlinarith
  have hsq : (ℓ ^ r * ζ' ^ r * A) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ℓ ^ r * ζ' ^ r * A := by positivity
    nlinarith
  have h1 : ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * P ≤ A ^ 2 := by
    rw [← hAA]
    calc ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * (A * A') = (ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * A') * A := by ring
      _ ≤ A * A := mul_le_mul_of_nonneg_right E3 hA0
      _ = A ^ 2 := by ring
  have hzz : ζ ^ (2 * r) * ζ' ^ (2 * r) = 1 := by rw [← mul_pow, hζ, one_pow]
  have key : ℓ ^ (2 * r + m + 2 * r) * ζ ^ m * P ≤ 1 := by
    have e1 : ℓ ^ (2 * r + m + 2 * r) * ζ ^ m * P =
        (ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * P) * (ℓ ^ (2 * r) * ζ' ^ (2 * r)) := by
      rw [pow_add ℓ (2 * r + m), pow_add ζ (2 * r) m]
      calc ℓ ^ (2 * r + m) * ℓ ^ (2 * r) * ζ ^ m * P =
          ℓ ^ (2 * r + m) * ℓ ^ (2 * r) * ζ ^ m * P * (ζ ^ (2 * r) * ζ' ^ (2 * r)) := by rw [hzz, mul_one]
        _ = _ := by ring
    rw [e1]
    calc (ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * P) * (ℓ ^ (2 * r) * ζ' ^ (2 * r)) ≤ A ^ 2 * (ℓ ^ (2 * r) * ζ' ^ (2 * r)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ℓ ^ r * ζ' ^ r * A) ^ 2 := by ring
      _ ≤ 1 := hsq
  have hc0 : 0 ≤ ℓ ^ (2 * r + m + 2 * r) * ν := by positivity
  have hc1 : ℓ ^ (2 * r + m + 2 * r) * ν ≤ 1 := mul_le_one₀ (pow_le_one₀ hℓ0.le hℓ1) hν0 hν1
  rcases le_or_gt ζ 1 with h | h
  · calc ζ * (ℓ ^ (2 * r + m + 2 * r) * ν) ≤ 1 * 1 := mul_le_mul h hc1 hc0 zero_le_one
      _ = 1 := one_mul 1
  · have hζm : ζ ≤ ζ ^ m := le_self_pow₀ h.le (by omega)
    have hP0 : 0 ≤ P := hν0.trans hνP
    calc ζ * (ℓ ^ (2 * r + m + 2 * r) * ν) ≤ ζ ^ m * (ℓ ^ (2 * r + m + 2 * r) * P) :=
          mul_le_mul hζm (mul_le_mul_of_nonneg_left hνP (by positivity)) hc0 (by positivity)
      _ = ℓ ^ (2 * r + m + 2 * r) * ζ ^ m * P := by ring
      _ ≤ 1 := key

theorem box_place (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0)
    (t : ValuationSlice k) (hsl : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) (ν : RamanujanSelberg.Pl k → ℝ) (hν0 : ∀ w, 0 ≤ ν w) (hν1 : ∀ w, ν w ≤ 1)
    (hνP : ∀ w, ν w * RamanujanSelberg.q (pi w).1 ^ t (pi w) ≤ 1) (hνc : ∀ w, ν (conjOf w) = ν w) (w : RamanujanSelberg.Pl k) :
    (∀ i j, ‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1 + 2 * r + 1) * ν w * ‖(cpt w a).val i j‖ ≤ 1) ∧
    (∀ i j, ‖(Lv : w.adicCompletion k)‖ ^ (2 * r * (2 * n + 1 + 2 * r + 1)) * ν w ^ (2 * r + 1) *
      ‖(cpt w a⁻¹).val i j‖ ≤ 1) := by
  obtain ⟨z, hzz, hE, hE3⟩ := slice_support_unitary_scalar_bound g hinv hC2 h1 h2 a b Φf B Lv y hsz hΦ
  obtain ⟨m, hm, hm1⟩ : ∃ m, 2 * n + 1 = 2 * r + m ∧ 1 ≤ m := ⟨2 * n + 1 - 2 * r, by omega, by omega⟩
  have hrN' : r ≤ 2 * n + 1 := by omega
  have hcw : conjOf (conjOf w) = w := ArtinGaloisProofs.g1true.conjOf_conjOf w
  have hLc : ‖(Lv : (conjOf w).adicCompletion k)‖ = ‖(Lv : w.adicCompletion k)‖ := natConj g hC2 Lv w
  have hℓ0 : 0 < ‖(Lv : w.adicCompletion k)‖ := localNormLevel_pos hsz.pos w
  have hℓ1 : ‖(Lv : w.adicCompletion k)‖ ≤ 1 := norm_level_le_one Lv w
  have hζ : ‖z.val.2 w‖ * ‖z.val.2 (conjOf w)‖ = 1 := hzz w
  have hζ0 : 0 < ‖z.val.2 w‖ := by
    rcases (norm_nonneg (z.val.2 w)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hζ; exact absurd hζ zero_ne_one
  have hζ'0 : 0 < ‖z.val.2 (conjOf w)‖ := by
    rcases (norm_nonneg (z.val.2 (conjOf w))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hζ; exact absurd hζ zero_ne_one
  set ℓ := ‖(Lv : w.adicCompletion k)‖ with hℓd
  set ζ := ‖z.val.2 w‖ with hζd
  set ζ' := ‖z.val.2 (conjOf w)‖ with hζ'd
  have hEw : ∀ i j, ℓ * ζ' * ‖(cpt w a).val i j‖ ≤ 1 := fun i j => by
    have := hE (conjOf w) i ⟨j.val, by omega⟩
    rw [blk_first hrN' a.val (SliceUnipotent g.c b) (Umat_left_column_eq_ite g.c b) i j, hcw, hLc] at this
    rw [cpt_val]; exact this
  have hEw' : ∀ i j, ℓ * ζ * ‖(cpt (conjOf w) a).val i j‖ ≤ 1 := fun i j => by
    have := hE w i ⟨j.val, by omega⟩
    rw [blk_first hrN' a.val (SliceUnipotent g.c b) (Umat_left_column_eq_ite g.c b) i j] at this
    rw [cpt_val]; exact this
  have E2w : ℓ ^ r * ζ' ^ r * localAbsDet a w ≤ 1 := by
    have hd := det_le_pow (cpt w a).val (1 / (ℓ * ζ')) (by positivity)
      (fun i j => by rw [le_div_iff₀' (by positivity)]; exact hEw i j)
    calc ℓ ^ r * ζ' ^ r * localAbsDet a w ≤ ℓ ^ r * ζ' ^ r * (1 / (ℓ * ζ')) ^ r :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1 := by rw [div_pow, one_pow, mul_pow]; field_simp
  have E2w' : ℓ ^ r * ζ ^ r * localAbsDet a (conjOf w) ≤ 1 := by
    have hd := det_le_pow (cpt (conjOf w) a).val (1 / (ℓ * ζ)) (by positivity)
      (fun i j => by rw [le_div_iff₀' (by positivity)]; exact hEw' i j)
    calc ℓ ^ r * ζ ^ r * localAbsDet a (conjOf w) ≤ ℓ ^ r * ζ ^ r * (1 / (ℓ * ζ)) ^ r :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 1 := by rw [div_pow, one_pow, mul_pow]; field_simp
  have E3w : ℓ ^ (2 * r + m) * ζ ^ (2 * r + m) * localAbsDet a (conjOf w) ≤ localAbsDet a w := by
    have := hE3 w; rwa [hm] at this
  have E3w' : ℓ ^ (2 * r + m) * ζ' ^ (2 * r + m) * localAbsDet a w ≤ localAbsDet a (conjOf w) := by
    have := hE3 (conjOf w); rw [hcw, hLc, hm] at this; exact this
  have hv := hsl (pi w)
  unfold avF at hv
  have hQ : 0 < RamanujanSelberg.q (pi w).1 ^ t (pi w) := zpow_pos (q_pos _) _
  rw [_root_.zpow_neg] at hv
  set Q := RamanujanSelberg.q (pi w).1 ^ t (pi w) with hQd
  have hνQ : ν w ≤ Q⁻¹ := by
    have := hνP w
    calc ν w = ν w * Q * Q⁻¹ := by field_simp
      _ ≤ 1 * Q⁻¹ := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hQ.le)
      _ = Q⁻¹ := one_mul _
  have hcase : localAbsDet a w * localAbsDet a (conjOf w) = Q⁻¹ ∨ (conjOf w = w ∧ localAbsDet a w = Q⁻¹) := by
    rcases (pi_eq w (pi w)).mp rfl with hu | hu
    · by_cases hsp : (places k).split (pi w)
      · rw [if_pos hsp] at hv; left; rw [← hu] at hv; exact hv
      · rw [if_neg hsp] at hv
        have hc : conjOf (pi w).1 = (pi w).1 := by by_contra hc; exact hsp hc
        right; rw [← hu] at hv hc; exact ⟨hc, hv⟩
    · by_cases hsp : (places k).split (pi w)
      · rw [if_pos hsp] at hv; left
        have e1 : conjOf w = (pi w).1 := by
          conv_lhs => rw [hu]
          exact ArtinGaloisProofs.g1true.conjOf_conjOf _
        rw [← e1, hcw, mul_comm] at hv; exact hv
      · rw [if_neg hsp] at hv
        have hc : conjOf (pi w).1 = (pi w).1 := by by_contra hc; exact hsp hc
        have e1 : w = (pi w).1 := hu.trans hc
        have e2 : conjOf w = w := (congrArg conjOf e1).trans (hc.trans e1.symm)
        right; rw [← e1] at hv; exact ⟨e2, hv⟩
  have hc1 : ℓ ^ (2 * r + m + 2 * r) * ν w ≤ 1 := mul_le_one₀ (pow_le_one₀ hℓ0.le hℓ1) (hν0 w) (hν1 w)
  have hZs : ζ * (ℓ ^ (2 * r + m + 2 * r) * ν w) ≤ 1 ∧ ζ' * (ℓ ^ (2 * r + m + 2 * r) * ν w) ≤ 1 ∧
      Q⁻¹ * ℓ ^ r * ζ ^ r ≤ localAbsDet a w := by
    rcases hcase with hsp | ⟨hcw1, hns⟩
    · refine ⟨zc r m hm1 ζ ζ' ℓ (localAbsDet a w) (localAbsDet a (conjOf w)) Q⁻¹ (ν w) hζ hζ0 hℓ0 hℓ1 (hν0 w) (hν1 w) hνQ
        (norm_nonneg _) hsp E2w E3w,
        zc r m hm1 ζ' ζ ℓ (localAbsDet a (conjOf w)) (localAbsDet a w) Q⁻¹ (ν w) (by rw [mul_comm]; exact hζ) hζ'0 hℓ0 hℓ1 (hν0 w)
          (hν1 w) hνQ (norm_nonneg _) (by rw [mul_comm]; exact hsp) E2w' E3w', ?_⟩
      rw [← hsp]
      calc localAbsDet a w * localAbsDet a (conjOf w) * ℓ ^ r * ζ ^ r = localAbsDet a w * (ℓ ^ r * ζ ^ r * localAbsDet a (conjOf w)) := by ring
        _ ≤ localAbsDet a w * 1 := mul_le_mul_of_nonneg_left E2w' (norm_nonneg _)
        _ = localAbsDet a w := mul_one _
    · have hζe : ζ' = ζ := by rw [hζ'd, hζd]; exact congrArg (fun u : RamanujanSelberg.Pl k => ‖z.val.2 u‖) hcw1
      rw [hζe] at hζ
      have hζ1 : ζ = 1 := by nlinarith
      refine ⟨by rw [hζ1, one_mul]; exact hc1, by rw [hζe, hζ1, one_mul]; exact hc1, ?_⟩
      rw [hζ1, one_pow, mul_one, hns]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hQ.le) (pow_le_one₀ hℓ0.le hℓ1)
  obtain ⟨hZ, hZ', hAlow⟩ := hZs
  have hℓe : ℓ ^ (2 * n + 1 + 2 * r + 1) = ℓ * ℓ ^ (2 * r + m + 2 * r) := by rw [hm]; ring
  have ha : ∀ i j, ℓ * (ℓ ^ (2 * r + m + 2 * r) * ν w) * ‖(cpt w a).val i j‖ ≤ 1 := fun i j => by
    calc ℓ * (ℓ ^ (2 * r + m + 2 * r) * ν w) * ‖(cpt w a).val i j‖ =
        (ℓ * ζ' * ‖(cpt w a).val i j‖) * (ζ * (ℓ ^ (2 * r + m + 2 * r) * ν w)) * (1 / (ζ * ζ')) := by
          field_simp
      _ = (ℓ * ζ' * ‖(cpt w a).val i j‖) * (ζ * (ℓ ^ (2 * r + m + 2 * r) * ν w)) := by rw [hζ, div_one, mul_one]
      _ ≤ 1 * 1 := mul_le_mul (hEw i j) hZ (mul_nonneg hζ0.le (mul_nonneg (by positivity) (hν0 w))) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hℓe]
    calc ℓ * ℓ ^ (2 * r + m + 2 * r) * ν w * ‖(cpt w a).val i j‖ =
        ℓ * (ℓ ^ (2 * r + m + 2 * r) * ν w) * ‖(cpt w a).val i j‖ := by ring
      _ ≤ 1 := ha i j
  · by_cases hν : ν w = 0
    · rw [hν, zero_pow (by omega), mul_zero, zero_mul]; exact zero_le_one
    have hνp : 0 < ν w := lt_of_le_of_ne (hν0 w) (Ne.symm hν)
    have hc0 : 0 < ℓ ^ (2 * r + m + 2 * r) * ν w := mul_pos (pow_pos hℓ0 _) hνp
    set c := ℓ ^ (2 * r + m + 2 * r) * ν w with hcd
    have hAB : (cpt w a).val * (cpt w a⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have hxy : (cpt w a).val *ᵥ (fun m' => (cpt w a⁻¹).val m' j) = Pi.single j 1 := by
      funext i'
      have := congrFun (congrFun hAB i') j
      rw [Matrix.mul_apply] at this
      show ∑ m', (cpt w a).val i' m' * (cpt w a⁻¹).val m' j = _
      rw [this, Matrix.one_apply, Pi.single_apply]
    have hlc : 0 < ℓ * c := mul_pos hℓ0 hc0
    have hA : ∀ i' j', ‖(cpt w a).val i' j'‖ ≤ 1 / (ℓ * c) := fun i' j' => by
      rw [le_div_iff₀' hlc]; exact ha i' j'
    have h1c : 1 ≤ 1 / (ℓ * c) := by
      rw [le_div_iff₀ hlc, one_mul]; exact mul_le_one₀ hℓ1 hc0.le hc1
    have hy : ∀ i', ‖(Pi.single j (1 : w.adicCompletion k) : Fin r → w.adicCompletion k) i'‖ ≤ 1 / (ℓ * c) := fun i' => by
      rw [Pi.single_apply]
      split_ifs
      · rw [norm_one]; exact h1c
      · rw [norm_zero]; exact zero_le_one.trans h1c
    have hcr := cramer_bound (cpt w a).val _ _ hxy (1 / (ℓ * c)) (by positivity) hA hy i
    change localAbsDet a w * _ ≤ _ at hcr
    set X := ‖(cpt w a⁻¹).val i j‖ with hXd
    have hX0 : 0 ≤ X := norm_nonneg _
    have h1' : Q⁻¹ * ℓ ^ r * ζ ^ r * X ≤ (1 / (ℓ * c)) ^ r := (mul_le_mul_of_nonneg_right hAlow hX0).trans hcr
    have hz' : (ζ' * c) ^ r ≤ 1 := pow_le_one₀ (by positivity) hZ'
    have e : (Q⁻¹ * ℓ ^ r * ζ ^ r * X) * (ℓ * c) ^ r * (ζ' * c) ^ r =
        Q⁻¹ * ℓ ^ (2 * r) * c ^ (2 * r) * X * (ζ * ζ') ^ r := by ring
    rw [hζ, one_pow, mul_one] at e
    have h2' : Q⁻¹ * ℓ ^ (2 * r) * c ^ (2 * r) * X ≤ 1 := by
      rw [← e]
      calc (Q⁻¹ * ℓ ^ r * ζ ^ r * X) * (ℓ * c) ^ r * (ζ' * c) ^ r ≤ (1 / (ℓ * c)) ^ r * (ℓ * c) ^ r * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1' (by positivity)) hz' (by positivity) (by positivity)
        _ = 1 := by rw [mul_one, ← mul_pow, one_div, inv_mul_cancel₀ hlc.ne', one_pow]
    have h3' : ν w * (ℓ ^ (2 * r) * c ^ (2 * r) * X) ≤ 1 := by
      calc ν w * (ℓ ^ (2 * r) * c ^ (2 * r) * X) ≤ Q⁻¹ * (ℓ ^ (2 * r) * c ^ (2 * r) * X) :=
            mul_le_mul_of_nonneg_right hνQ (by positivity)
        _ = Q⁻¹ * ℓ ^ (2 * r) * c ^ (2 * r) * X := by ring
        _ ≤ 1 := h2'
    have e2 : ℓ ^ (2 * r * (2 * n + 1 + 2 * r + 1)) * ν w ^ (2 * r + 1) * X = ν w * (ℓ ^ (2 * r) * c ^ (2 * r) * X) := by
      rw [hcd, hm]; ring
    rw [e2]; exact h3'

theorem point_at (g : GlobalChoices k) {n r : ℕ} (Φa Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (M : ℝ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r)
    (ha' : slice g _ r (Φa * Φf) M t a ≠ 0) : (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧
      ∃ b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k),
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 := by
  unfold slice at ha'
  split_ifs at ha' with hsl
  · have hH := left_ne_zero_of_mul ha'
    unfold GlobalChoices.H at hH
    obtain ⟨b, hb⟩ := ex_of_int (right_ne_zero_of_mul hH)
    dsimp only at hb
    have hb2 := left_ne_zero_of_mul hb
    rw [Pi.mul_apply] at hb2
    exact ⟨hsl, b, right_ne_zero_of_mul hb2⟩
  · exact absurd rfl ha'

theorem sllSup : ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceSupportBound := by
  intro k _ _ g n hk
  obtain ⟨hinv, hC2⟩ := conjStd k g.c g.hc
  set d := Module.finrank ℚ k
  refine ⟨((2 * n * (2 * n + 1 + 2 * n + 1) + (2 * n * d + 1) * (2 * n + 1) : ℕ) : ℝ), 0, fun M₀ _ => ⟨0,
    fun κ _ l Φa ha M _ _ => ⟨1, fun Φf B Lv y _ _ hsz r hr t ht => ?_⟩⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
  have hL : 0 < Lv := hsz.pos
  have hLv1 : (1 : ℝ) ≤ Lv := by exact_mod_cast hL
  obtain ⟨a0, b0, hsl0, hΦ0⟩ := slice_point g Φa Φf M t ht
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
  refine ⟨Lv ^ K * Nt ^ (2 * r + 1), Nat.mul_pos (pow_pos hL _) (pow_pos hNt0 _), ?_, fun a ha' => ?_⟩
  · have hQe := Q_eS_le_level_pow (k := k) r hL h1
    have hQe0 : 0 ≤ e.Q := (Q_pos e).le
    have hX : (1 : ℝ) ≤ Lv * max 1 t.Q := one_le_mul_of_one_le_of_one_le hLv1 (le_max_left _ _)
    have hLX : (Lv : ℝ) ≤ Lv * max 1 t.Q := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hQX : max 1 t.Q ≤ Lv * max 1 t.Q := le_mul_of_one_le_left (by positivity) hLv1
    rw [Real.rpow_natCast, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hNtR]
    have hN1 : t.Q * e.Q ≤ (Lv * max 1 t.Q) * (Lv * max 1 t.Q) ^ (2 * r * d) :=
      (mul_le_mul (le_max_right _ _) hQe hQe0 (by positivity)).trans
        (mul_le_mul hQX (pow_le_pow_left₀ (by positivity) hLX _) (by positivity) (by positivity))
    have hN0 : 0 ≤ t.Q * e.Q := mul_nonneg (Q_pos t).le hQe0
    calc (Lv : ℝ) ^ K * (t.Q * e.Q) ^ (2 * r + 1) ≤
        (Lv * max 1 t.Q) ^ K * ((Lv * max 1 t.Q) * (Lv * max 1 t.Q) ^ (2 * r * d)) ^ (2 * r + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hLX _) (pow_le_pow_left₀ hN0 hN1 _) (by positivity) (by positivity)
      _ = (Lv * max 1 t.Q) ^ (K + (2 * r * d + 1) * (2 * r + 1)) := by ring
      _ ≤ (Lv * max 1 t.Q) ^ (2 * n * (2 * n + 1 + 2 * n + 1) + (2 * n * d + 1) * (2 * n + 1)) := by
          refine pow_le_pow_right₀ hX ?_
          rw [hKd]
          have : r * d ≤ n * d := Nat.mul_le_mul_right _ h2
          nlinarith
  · obtain ⟨hsl, b, hΦ⟩ := point_at g Φa Φf M t a ha'
    have hbox := box_place g hinv hC2 h1 h2 a b Φf B Lv y hsz hΦ t hsl
      (fun w => ‖(Nt : w.adicCompletion k)‖) (fun w => norm_nonneg _) (fun w => norm_level_le_one Nt w)
      (fun w => norm_absNorm_sliceIdeal_mul_pow_le_one g hC2 t e hnn he0 w) (fun w => natConj g hC2 Nt w)
    intro w i j
    obtain ⟨hA, hB⟩ := hbox w
    have hR : ‖((Lv ^ K * Nt ^ (2 * r + 1) : ℕ) : w.adicCompletion k)‖ =
        ‖(Lv : w.adicCompletion k)‖ ^ K * ‖(Nt : w.adicCompletion k)‖ ^ (2 * r + 1) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, norm_mul, norm_pow, norm_pow]
    have hℓ0 : 0 ≤ ‖(Lv : w.adicCompletion k)‖ := norm_nonneg _
    have hℓ1 : ‖(Lv : w.adicCompletion k)‖ ≤ 1 := norm_level_le_one Lv w
    have hν0 : 0 ≤ ‖(Nt : w.adicCompletion k)‖ := norm_nonneg _
    have hν1 : ‖(Nt : w.adicCompletion k)‖ ≤ 1 := norm_level_le_one Nt w
    constructor
    · refine (Valued.toNormedField.norm_le_one_iff).mp ?_
      rw [norm_mul, hR]
      have hK : K = (2 * n + 1 + 2 * r + 1) + (2 * r - 1) * (2 * n + 1 + 2 * r + 1) := by
        rw [hKd]; obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega]; ring
      calc ‖(Lv : w.adicCompletion k)‖ ^ K * ‖(Nt : w.adicCompletion k)‖ ^ (2 * r + 1) * ‖(cpt w a).val i j‖ =
          (‖(Lv : w.adicCompletion k)‖ ^ (2 * n + 1 + 2 * r + 1) * ‖(Nt : w.adicCompletion k)‖ * ‖(cpt w a).val i j‖) *
            (‖(Lv : w.adicCompletion k)‖ ^ ((2 * r - 1) * (2 * n + 1 + 2 * r + 1)) *
              ‖(Nt : w.adicCompletion k)‖ ^ (2 * r)) := by rw [hK]; ring
        _ ≤ 1 * 1 := mul_le_mul (hA i j) (mul_le_one₀ (pow_le_one₀ hℓ0 hℓ1) (by positivity) (pow_le_one₀ hν0 hν1))
            (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · refine (Valued.toNormedField.norm_le_one_iff).mp ?_
      rw [norm_mul, hR]
      exact hB i j

end ArtinGaloisProofs.SliceMinorEstimates
