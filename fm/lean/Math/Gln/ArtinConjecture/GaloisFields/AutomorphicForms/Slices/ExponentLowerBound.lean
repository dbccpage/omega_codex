import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.AdelicConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem slice_point (g : GlobalChoices k) {n r : ℕ} (Φa Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (M : ℝ) (t : ValuationSlice k)
    (ht : slice g _ r (Φa * Φf) M t ≠ 0) : ∃ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) ∧
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 := by
  obtain ⟨a, ha'⟩ := Function.ne_iff.mp ht
  simp only [Pi.zero_apply] at ha'
  unfold slice at ha'
  split_ifs at ha' with hsl
  · have hH := left_ne_zero_of_mul ha'
    unfold GlobalChoices.H at hH
    obtain ⟨b, hb⟩ := ex_of_int (right_ne_zero_of_mul hH)
    dsimp only at hb
    have hb2 := left_ne_zero_of_mul hb
    rw [Pi.mul_apply] at hb2
    exact ⟨a, b, hsl, right_ne_zero_of_mul hb2⟩
  · exact absurd rfl ha'

theorem act_entry (g : GlobalChoices k) {N r : ℕ} (hr : 2 * r < N) (h : r ≤ N) (a : RamanujanSelberg.G k r) (U : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hUd : ∀ i, U i i = 1) (hUl : ∀ i j : Fin N, j < i → U i j = 0)
    (hUr : ∀ i j : Fin N, N - r ≤ i.val → i ≠ j → U i j = 0)
    (hUc : ∀ i j : Fin N, j.val < r → i ≠ j → U i j = 0) (i j : Fin r) :
    (g.act (GlobalChoices.un (adelicSliceBasePoint N r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un U)).val ⟨N - r + i.val, by omega⟩ ⟨j.val, by omega⟩ =
      g.c (a.val i j) := by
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
  · exact bar_first g.c h a.val U hUd hUc i j
  · intro i' j' hi'
    rw [hxv]; exact block_mul_apply_of_lower_row hr _ U hUd hUr i' j' hi'
  · intro i' j' hi'
    have hsg : sg N r i'.val = i'.val - (N - r) := by
      unfold sg; rw [if_neg (by omega), if_pos hi']
    rw [adelicSliceBasePoint_apply (by omega), hsg]
    by_cases e : i'.val = j'.val + (N - r)
    · rw [if_pos e, if_pos (by omega : j'.val = i'.val - (N - r))]
    · rw [if_neg e, if_neg (by omega : ¬ j'.val = i'.val - (N - r))]

theorem det_le_one (w : RamanujanSelberg.Pl k) {m : ℕ} (M : Matrix (Fin m) (Fin m) (w.adicCompletion k)) (h : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ 1 := by
  have hmem : ∀ x : w.adicCompletion k, ‖x‖ ≤ 1 ↔ x ∈ (w.adicCompletionIntegers k).toSubring := by
    intro x
    rw [Valued.toNormedField.norm_le_one_iff]
    rfl
  rw [hmem, Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  refine Subring.zsmul_mem _ (Subring.prod_mem _ fun i _ => (hmem _).mp (h _ _)) _

theorem loc_bound (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (hr : r ∈ Finset.Icc 1 n)
    (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k))
    (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, (∀ w, ‖z.val.2 w‖ * ‖z.val.2 (conjOf w)‖ = 1) ∧
      ∀ w : RamanujanSelberg.Pl k, ‖(Lv : w.adicCompletion k)‖ ^ r * ‖z.val.2 w‖ ^ r * localAbsDet a (conjOf w) ≤ 1 := by
  obtain ⟨h1r, hrn⟩ := Finset.mem_Icc.mp hr
  have h2r : 2 * r < 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  obtain ⟨z, hz, hent⟩ := hsz.supp _ (act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))) hΦ
  refine ⟨z, fun w => ?_, fun w => ?_⟩
  · have h1 := congrArg (fun x : RamanujanSelberg.Ad k => x.2 w) hz
    change z.val.2 w * (g.c z.val).2 w = 1 at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one, hC2] at h2
    exact h2
  · let Mw : Matrix (Fin r) (Fin r) (w.adicCompletion k) := of fun i j => (Lv : w.adicCompletion k) *
      (cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b)))).val
        ⟨2 * n + 1 - r + i.val, by omega⟩ ⟨j.val, by omega⟩
    have hM : ∀ i j, ‖Mw i j‖ ≤ 1 := fun i j => (Valued.toNormedField.norm_le_one_iff).mpr (hent w _ _)
    have hMe : Mw = ((Lv : w.adicCompletion k) * z.val.2 w) • (cpt w (g.bar a)).val := by
      ext i j
      simp only [Mw, of_apply, Matrix.smul_apply, smul_eq_mul, cpt_val, Units.val_mul]
      rw [show (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z).val = diagonal fun a : Fin (2 * n + 1) => if a.val < 2 * n + 1 then (z : RamanujanSelberg.Ad k) else 1
        from rfl, Matrix.diagonal_mul, if_pos (by omega),
        act_entry g h2r hrN a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (Umat_eq_zero_of_bottom_row g.c b) (Umat_eq_zero_of_left_column g.c b) i j, bar_val,
        Matrix.map_apply, mul_assoc]
      rfl
    have := det_le_one w Mw hM
    rw [hMe, Matrix.det_smul, norm_mul, norm_pow, norm_mul, Fintype.card_fin, norm_minor g hC2 a w, mul_pow] at this
    exact this

theorem place_bound (g : GlobalChoices k) {r : ℕ} (a : RamanujanSelberg.G k r) (Lv : ℕ) (z : (RamanujanSelberg.Ad k)ˣ)
    (hz : ∀ w, ‖z.val.2 w‖ * ‖z.val.2 (conjOf w)‖ = 1)
    (hb : ∀ w : RamanujanSelberg.Pl k, ‖(Lv : w.adicCompletion k)‖ ^ r * ‖z.val.2 w‖ ^ r * localAbsDet a (conjOf w) ≤ 1)
    (v : (places k).V) :
    avF a v * (∏ w ∈ ({v.1, conjOf v.1} : Finset (RamanujanSelberg.Pl k)), ‖(Lv : w.adicCompletion k)‖) ^ r ≤ 1 := by
  have hn : ∀ w : RamanujanSelberg.Pl k, 0 ≤ localAbsDet a w := fun w => norm_nonneg _
  unfold avF
  by_cases hs : (places k).split v
  · rw [if_pos hs]
    have hne : v.1 ≠ conjOf v.1 := Ne.symm hs
    rw [Finset.prod_pair hne]
    have h1 := hb v.1
    have h2 := hb (conjOf v.1)
    rw [ArtinGaloisProofs.g1true.conjOf_conjOf] at h2
    have hzz := hz v.1
    have e : (‖(Lv : (v.1).adicCompletion k)‖ ^ r * ‖z.val.2 v.1‖ ^ r * localAbsDet a (conjOf v.1)) *
        (‖(Lv : (conjOf v.1).adicCompletion k)‖ ^ r * ‖z.val.2 (conjOf v.1)‖ ^ r * localAbsDet a v.1) =
        localAbsDet a v.1 * localAbsDet a (conjOf v.1) * (‖(Lv : (v.1).adicCompletion k)‖ * ‖(Lv : (conjOf v.1).adicCompletion k)‖) ^ r *
          (‖z.val.2 v.1‖ * ‖z.val.2 (conjOf v.1)‖) ^ r := by ring
    rw [hzz, one_pow, mul_one] at e
    rw [← e]
    exact mul_le_one₀ h1 (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) (hn _)) h2
  · rw [if_neg hs]
    have e : conjOf v.1 = v.1 := not_not.mp hs
    have h1 := hb v.1
    rw [e] at h1
    have hzz := hz v.1
    rw [e, ← sq] at hzz
    have hz1 : ‖z.val.2 v.1‖ = 1 := by
      have h0 : 0 ≤ ‖z.val.2 v.1‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖z.val.2 v.1‖ - 1)]
    rw [hz1, one_pow, mul_one] at h1
    rw [e, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.prod_singleton]
    linarith [h1]

end ArtinGaloisProofs.SliceMinorEstimates
