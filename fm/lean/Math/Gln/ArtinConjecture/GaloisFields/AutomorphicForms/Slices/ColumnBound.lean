import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.RightInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.ColumnAutomorphism
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.OpenKernel
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem act_row (g : GlobalChoices k) {N r : ℕ} (hr : 2 * r < N) (h : r ≤ N) (a : RamanujanSelberg.G k r) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hUd : ∀ i, U i i = 1) (hUl : ∀ i j : Fin N, j < i → U i j = 0)
    (hUr : ∀ i j : Fin N, N - r ≤ i.val → i ≠ j → U i j = 0) (i : Fin r) (j : Fin N) :
    (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val ⟨N - r + i.val, by omega⟩ j =
      g.c (((blk a.val : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * U) ⟨i.val, by omega⟩ j) := by
  have hs0 : IsUnit (adelicSliceBasePoint (k := k) N r) := isUnit_of_sq (perm_sq (by omega) _ (adelicSliceBasePoint_apply (by omega)))
  have hxv : (GlobalChoices.un (blk a.val) * GlobalChoices.un U).val = blk a.val * U := by
    rw [Units.val_mul, unitOfMatrix_val₂ _ (isUnit_blk h _ a.isUnit), unitOfMatrix_val₂ _ (isUnit_unitri U hUd hUl)]
  have hxs : (GlobalChoices.un (blk a.val) * GlobalChoices.un U).val * (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val =
      adelicSliceBasePoint N r * (g.bar (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val := by
    conv_rhs => rw [← unitOfMatrix_val₂ (adelicSliceBasePoint N r) hs0]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [GlobalChoices.act, mul_assoc, mul_inv_cancel_left]
  rw [low_rows' r _ (adelicSliceBasePoint N r) _ _ ?_ ?_ hxs i.val i.isLt h, bar_val, hxv]
  · rfl
  · intro i' j' hi'
    rw [hxv]; exact block_mul_apply_of_lower_row hr _ U hUd hUr i' j' hi'
  · intro i' j' hi'
    have hsg : sg N r i'.val = i'.val - (N - r) := by
      unfold sg; rw [if_neg (by omega), if_pos hi']
    rw [adelicSliceBasePoint_apply (by omega), hsg]
    by_cases e : i'.val = j'.val + (N - r)
    · rw [if_pos e, if_pos (by omega : j'.val = i'.val - (N - r))]
    · rw [if_neg e, if_neg (by omega : ¬ j'.val = i'.val - (N - r))]

section ultra
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem det_le_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i j, ‖M i j‖ ≤ R) :
    ‖M.det‖ ≤ R ^ m := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR _) fun σ _ => ?_
  have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [h1, norm_prod]
  calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin m, R := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
    _ = R ^ m := by simp

theorem cramer_bound {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (xv yv : Fin r → K) (hxy : A *ᵥ xv = yv) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ i j, ‖A i j‖ ≤ R) (hy : ∀ i, ‖yv i‖ ≤ R) (m : Fin r) : ‖A.det‖ * ‖xv m‖ ≤ R ^ r := by
  have e : A.det • xv = A.cramer yv := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hxy, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have := congrFun e m
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at this
  rw [← norm_mul, this]
  refine det_le_pow _ R hR fun i j => ?_
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact hy i
  · exact hA i j
end ultra

theorem blk_first {N r : ℕ} (h : r ≤ N) (a : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hU : ∀ p q : Fin N, q.val < r → U p q = if p = q then 1 else 0) (i j : Fin r) :
    ((blk a : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * U) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = a i j := by
  rw [first_block r _ U _ _ (by simp) ?_ (fun l hl => hU l _ (by simp))]
  · simp only [blk, of_apply, dif_pos (And.intro i.isLt j.isLt)]
  · intro l hl
    simp only [blk, of_apply]
    rw [dif_neg (fun h' => by omega), if_neg (fun e => by rw [← e] at hl; simp at hl; omega)]

theorem localComponent_scalar_mul_apply {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (s : RamanujanSelberg.G k N) (w : RamanujanSelberg.Pl k) (p q : Fin N) :
    (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val p q = z.val.2 w * (s.val p q).2 w := by
  rw [cpt_val, Units.val_mul,
    show (RamanujanSelberg.blockScalarDiagonal N z).val = diagonal fun a : Fin N => if a.val < N then (z : RamanujanSelberg.Ad k) else 1 from rfl,
    Matrix.diagonal_mul, if_pos p.isLt]
  rfl

theorem natC (w : RamanujanSelberg.Pl k) (L : ℕ) : ((L : RamanujanSelberg.Ad k).2 w) = (L : w.adicCompletion k) := map_natCast (sndW w) L

theorem col_bound (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0)
    (t : ValuationSlice k) (hsl : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) (u : RamanujanSelberg.Pl k) (m : Fin r) :
    ‖(Lv : u.adicCompletion k)‖ ^ (2 * r) * ‖(SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩).2 u‖ ≤
      RamanujanSelberg.q (pi u).1 ^ t (pi u) := by
  have hrN : 2 * r < 2 * n + 1 := by omega
  have hrN' : r ≤ 2 * n + 1 := by omega
  have hs : g.InAdelicSymmetricSpace (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) :=
    act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))
  obtain ⟨z, hzc, hent⟩ := hsz.supp _ hs hΦ
  have hzz : ∀ w, ‖z.val.2 w‖ * ‖z.val.2 (conjOf w)‖ = 1 := fun w => by
    have h1 := congrArg (fun x : RamanujanSelberg.Ad k => x.2 w) hzc
    change z.val.2 w * (g.c z.val).2 w = 1 at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one, hC2] at h2
    exact h2
  have hz0 : ∀ w, 0 < ‖z.val.2 w‖ := fun w => by
    rcases (norm_nonneg (z.val.2 w)).lt_or_eq with h | h
    · exact h
    · have := hzz w; rw [← h, zero_mul] at this; exact absurd this zero_ne_one
  have hL0 : ∀ w : RamanujanSelberg.Pl k, 0 < ‖(Lv : w.adicCompletion k)‖ := fun w => localNormLevel_pos hsz.pos w
  have hLc : ∀ w : RamanujanSelberg.Pl k, ‖(Lv : (conjOf w).adicCompletion k)‖ = ‖(Lv : w.adicCompletion k)‖ := fun w => by
    have := hC2 (Lv : RamanujanSelberg.Ad k) w
    rw [map_natCast, natC, natC] at this
    exact this.symm
  have hE : ∀ (w : RamanujanSelberg.Pl k) (i : Fin r) (j : Fin (2 * n + 1)), ‖(Lv : w.adicCompletion k)‖ * ‖z.val.2 w‖ *
      ‖(((blk a.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b) ⟨i.val, by omega⟩ j).2 (conjOf w)‖
        ≤ 1 := by
    intro w i j
    have h := (Valued.toNormedField.norm_le_one_iff).mpr (hent w ⟨2 * n + 1 - r + i.val, by omega⟩ j)
    rw [norm_mul, localComponent_scalar_mul_apply, norm_mul,
      act_row g hrN hrN' a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (Umat_eq_zero_of_bottom_row g.c b) i j, hC2] at h
    rw [mul_assoc]; exact h
  have hcw : conjOf (conjOf u) = u := ArtinGaloisProofs.g1true.conjOf_conjOf u
  have hρw : 0 < ‖(Lv : (conjOf u).adicCompletion k)‖ * ‖z.val.2 (conjOf u)‖ := mul_pos (hL0 _) (hz0 _)
  have hρu : 0 < ‖(Lv : u.adicCompletion k)‖ * ‖z.val.2 u‖ := mul_pos (hL0 _) (hz0 _)
  have hρ : (‖(Lv : (conjOf u).adicCompletion k)‖ * ‖z.val.2 (conjOf u)‖) *
      (‖(Lv : u.adicCompletion k)‖ * ‖z.val.2 u‖) = ‖(Lv : u.adicCompletion k)‖ ^ 2 := by
    rw [hLc u]
    have := hzz u
    calc _ = ‖(Lv : u.adicCompletion k)‖ ^ 2 * (‖z.val.2 u‖ * ‖z.val.2 (conjOf u)‖) := by ring
      _ = _ := by rw [this, mul_one]
  set ρw := ‖(Lv : (conjOf u).adicCompletion k)‖ * ‖z.val.2 (conjOf u)‖ with hρwd
  set ρu := ‖(Lv : u.adicCompletion k)‖ * ‖z.val.2 u‖ with hρud
  have hA : ∀ i j : Fin r, ‖(cpt u a).val i j‖ ≤ 1 / ρw := fun i j => by
    have := hE (conjOf u) i ⟨j.val, by omega⟩
    rw [blk_first hrN' a.val (SliceUnipotent g.c b) (Umat_left_column_eq_ite g.c b) i j, hcw] at this
    rw [le_div_iff₀' hρw, cpt_val]; exact this
  have hy : ∀ i : Fin r, ‖(((blk a.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b)
      ⟨i.val, by omega⟩ ⟨r, by omega⟩).2 u‖ ≤ 1 / ρw := fun i => by
    have := hE (conjOf u) i ⟨r, by omega⟩
    rw [hcw] at this
    rw [le_div_iff₀' hρw]; exact this
  have hxy : (cpt u a).val *ᵥ (fun m : Fin r => (SliceUnipotent g.c b (Fin.castLE hrN' m) ⟨r, by omega⟩).2 u) =
      fun i => (((blk a.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b)
        ⟨i.val, by omega⟩ ⟨r, by omega⟩).2 u := by
    funext i
    rw [blk_left hrN']
    split_ifs with hi
    · show ∑ p, (cpt u a).val i p * _ = sndW u (∑ p, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul]
      rfl
    · exact absurd i.isLt hi
  have hC1 := cramer_bound (cpt u a).val _ _ hxy (1 / ρw) (by positivity) hA hy m
  have hD2 : localAbsDet a (conjOf u) ≤ (1 / ρu) ^ r := by
    refine det_le_pow (cpt (conjOf u) a).val (1 / ρu) (by positivity) fun i j => ?_
    have := hE u i ⟨j.val, by omega⟩
    rw [blk_first hrN' a.val (SliceUnipotent g.c b) (Umat_left_column_eq_ite g.c b) i j] at this
    rw [le_div_iff₀' hρu, cpt_val]; exact this
  change localAbsDet a u * _ ≤ _ at hC1
  have hv := hsl (pi u)
  unfold avF at hv
  have hQ : 0 < RamanujanSelberg.q (pi u).1 ^ t (pi u) := zpow_pos (q_pos _) _
  rw [_root_.zpow_neg] at hv
  set Q := RamanujanSelberg.q (pi u).1 ^ t (pi u) with hQd
  set X := ‖(SliceUnipotent g.c b (Fin.castLE hrN' m) ⟨r, by omega⟩).2 u‖ with hXd
  have hX0 : 0 ≤ X := norm_nonneg _
  have hLu := hL0 u
  have hLu1 : ‖(Lv : u.adicCompletion k)‖ ≤ 1 := norm_level_le_one Lv u
  have hcase : localAbsDet a u * localAbsDet a (conjOf u) = Q⁻¹ ∨ (conjOf u = u ∧ localAbsDet a u = Q⁻¹) := by
    rcases (pi_eq u (pi u)).mp rfl with hu | hu
    · by_cases hsp : (places k).split (pi u)
      · rw [if_pos hsp] at hv; left; rw [← hu] at hv; exact hv
      · rw [if_neg hsp] at hv
        have hc : conjOf (pi u).1 = (pi u).1 := by by_contra hc; exact hsp hc
        right; rw [← hu] at hv hc; exact ⟨hc, hv⟩
    · by_cases hsp : (places k).split (pi u)
      · rw [if_pos hsp] at hv; left
        have e1 : conjOf u = (pi u).1 := by
          conv_lhs => rw [hu]
          exact ArtinGaloisProofs.g1true.conjOf_conjOf _
        rw [← e1, hcw, mul_comm] at hv; exact hv
      · rw [if_neg hsp] at hv
        have hc : conjOf (pi u).1 = (pi u).1 := by by_contra hc; exact hsp hc
        have e1 : u = (pi u).1 := hu.trans hc
        have e2 : conjOf u = u := (congrArg conjOf e1).trans (hc.trans e1.symm)
        right; rw [← e1] at hv; exact ⟨e2, hv⟩
  rcases hcase with hsp | ⟨hcu, hns⟩
  · have key : Q⁻¹ * X ≤ (1 / ρw) ^ r * (1 / ρu) ^ r := by
      rw [← hsp, mul_right_comm]
      exact mul_le_mul hC1 hD2 (norm_nonneg _ |>.trans (le_of_eq rfl) |> fun _ => (by unfold localAbsDet; positivity)) (by positivity)
    rw [← mul_pow, div_mul_div_comm, one_mul, hρ] at key
    rw [inv_mul_le_iff₀ hQ] at key
    calc ‖(Lv : u.adicCompletion k)‖ ^ (2 * r) * X ≤ ‖(Lv : u.adicCompletion k)‖ ^ (2 * r) *
          (Q * (1 / ‖(Lv : u.adicCompletion k)‖ ^ 2) ^ r) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = Q := by rw [div_pow, one_pow, ← pow_mul]; field_simp
  · have hρe : ρw = ρu := by
      rw [hρwd, hρud, congrArg (fun w : RamanujanSelberg.Pl k => ‖(Lv : w.adicCompletion k)‖) hcu,
        congrArg (fun w : RamanujanSelberg.Pl k => ‖z.val.2 w‖) hcu]
    rw [hρe] at hρ hC1
    have hρL : ρu = ‖(Lv : u.adicCompletion k)‖ := by
      have := hρ; nlinarith [sq_nonneg (ρu - ‖(Lv : u.adicCompletion k)‖), hρu, hLu]
    rw [hns, hρL] at hC1
    rw [inv_mul_le_iff₀ hQ] at hC1
    have hp : ‖(Lv : u.adicCompletion k)‖ ^ r ≤ 1 := pow_le_one₀ (le_of_lt hLu) hLu1
    calc ‖(Lv : u.adicCompletion k)‖ ^ (2 * r) * X = ‖(Lv : u.adicCompletion k)‖ ^ r * (‖(Lv : u.adicCompletion k)‖ ^ r * X) := by ring
      _ ≤ 1 * (‖(Lv : u.adicCompletion k)‖ ^ r * (Q * (1 / ‖(Lv : u.adicCompletion k)‖) ^ r)) := by
          refine mul_le_mul hp (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity) zero_le_one
      _ = Q := by rw [div_pow, one_pow]; field_simp

end ArtinGaloisProofs.SliceMinorEstimates
