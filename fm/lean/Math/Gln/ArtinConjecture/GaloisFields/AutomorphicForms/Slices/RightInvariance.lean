import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates

section BlockMultiplication
variable {R : Type*} [CommRing R] {N r : ℕ}

theorem blk_left (hr : r ≤ N) (w : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    ((blk w : Matrix (Fin N) (Fin N) R) * M) i j =
      if hi : i.val < r then ∑ p : Fin r, w ⟨i, hi⟩ p * M (Fin.castLE hr p) j else M i j := by
  rw [Matrix.mul_apply]
  split_ifs with hi
  · rw [sum_low hr]
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [blk, of_apply, Fin.val_castLE, dif_pos (And.intro hi p.isLt)]
    · intro l hl
      simp only [blk, of_apply, dif_neg (fun h : i.val < r ∧ l.val < r => by omega)]
      rw [if_neg (fun e => by rw [e] at hi; omega), zero_mul]
  · have : ∀ p : Fin N, (blk w : Matrix (Fin N) (Fin N) R) i p = if i = p then 1 else 0 := fun p => by
      simp only [blk, of_apply, dif_neg (fun h : i.val < r ∧ p.val < r => hi h.1)]
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem blk_right (hr : r ≤ N) (u : Matrix (Fin r) (Fin r) R) (M : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (M * (blk u : Matrix (Fin N) (Fin N) R)) i j =
      if hj : j.val < r then ∑ q : Fin r, M i (Fin.castLE hr q) * u q ⟨j, hj⟩ else M i j := by
  rw [Matrix.mul_apply]
  split_ifs with hj
  · rw [sum_low hr]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp only [blk, of_apply, Fin.val_castLE, dif_pos (And.intro q.isLt hj)]
    · intro l hl
      simp only [blk, of_apply, dif_neg (fun h : l.val < r ∧ j.val < r => by omega)]
      rw [if_neg (fun e => by rw [e] at hl; omega), mul_zero]
  · have : ∀ p : Fin N, (blk u : Matrix (Fin N) (Fin N) R) p j = if p = j then 1 else 0 := fun p => by
      simp only [blk, of_apply, dif_neg (fun h : p.val < r ∧ j.val < r => hj h.2)]
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem conj_entry (hr : r ≤ N) (V : Matrix (Fin N) (Fin N) R)
    (hV : ∀ p q : Fin N, q.val < r → V p q = if p = q then 1 else 0) (w u' : Matrix (Fin r) (Fin r) R) (hw : w * u' = 1)
    (i j : Fin N) : ((blk w : Matrix (Fin N) (Fin N) R) * V * (blk u' : Matrix (Fin N) (Fin N) R)) i j =
      if j.val < r then (if i = j then 1 else 0) else
        if hi : i.val < r then ∑ p : Fin r, w ⟨i, hi⟩ p * V (Fin.castLE hr p) j else V i j := by
  rw [Matrix.mul_assoc, blk_left hr]
  by_cases hj : j.val < r
  · rw [if_pos hj]
    have hc : ∀ p : Fin N, (V * (blk u' : Matrix (Fin N) (Fin N) R)) p j =
        if hp : p.val < r then u' ⟨p, hp⟩ ⟨j, hj⟩ else 0 := by
      intro p
      rw [blk_right hr, dif_pos hj]
      have hV' : ∀ q : Fin r, V p (Fin.castLE hr q) = if p = Fin.castLE hr q then 1 else 0 :=
        fun q => hV p _ (by simp)
      simp only [hV', ite_mul, one_mul, zero_mul]
      split_ifs with hp
      · rw [Finset.sum_eq_single ⟨p, hp⟩ (fun q _ hq => if_neg (fun e => hq (Fin.ext (by have := congrArg Fin.val e; simp at this; simp [this]))))
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos (Fin.ext (by simp))]
      · exact Finset.sum_eq_zero fun q _ => if_neg (fun e => hp (by rw [e]; simp))
    split_ifs with hi e e
    · subst e
      simp only [hc, Fin.val_castLE, Fin.is_lt, dif_pos]
      have := congrFun (congrFun hw ⟨i, hi⟩) ⟨i, hj⟩
      rw [Matrix.mul_apply] at this
      rw [this]
      exact Matrix.one_apply_eq _
    · simp only [hc, Fin.val_castLE, Fin.is_lt, dif_pos]
      have := congrFun (congrFun hw ⟨i, hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply_ne (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e')))]
    · exact absurd (by rw [e]; exact hj) hi
    · rw [hc, dif_neg hi]
  · rw [if_neg hj]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [blk_right hr, dif_neg hj]
    · rw [blk_right hr, dif_neg hj]
end BlockMultiplication

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
variable {k : Fld} [NumberField k] [IsCMField k]

theorem Umat_left_column_eq_ite (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) (p q : Fin N)
    (hq : q.val < r) : SliceUnipotent c b p q = if p = q then 1 else 0 := by
  by_cases e : p = q
  · subst e; rw [Umat_apply_diag, if_pos rfl]
  · rw [Umat_eq_zero_of_left_column c b p q hq e, if_neg e]

theorem Umat_top_apply (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (h : 2 * r < N) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    (i j : Fin N) (hi : i.val < r) (hj : r ≤ j.val) :
    SliceUnipotent c b i j = b.2 ⟨(i, j), by dsimp only; rw [Fin.lt_def]; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩ := by
  simp only [SliceUnipotent, of_apply]
  rw [if_neg (fun e => by rw [e] at hi; omega), dif_pos (⟨by rw [Fin.lt_def]; omega, by omega, by omega⟩ :
    i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val), dif_neg (fun h' : r ≤ i.val ∧ j.val < N - r => by omega)]

theorem Umat_colMix_apply_of_le (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r)
    (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) (i j : Fin N) (hi : r ≤ i.val) :
    SliceUnipotent c (b.1, colMix h u b.2) i j = SliceUnipotent c b i j := by
  simp only [SliceUnipotent, of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · simp only [colMix, dif_neg (show ¬ i.val < r by omega)]
  · rfl

theorem Umat_colMix_eq_conj_blk (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r)
    (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    SliceUnipotent c (b.1, colMix h u b.2) = (blk u.val : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * SliceUnipotent c b * blk (u⁻¹).val := by
  refine Matrix.ext fun i j => ?_
  rw [conj_entry (by omega) (SliceUnipotent c b) (Umat_left_column_eq_ite c b) u.val (u⁻¹).val (Units.mul_inv u) i j]
  by_cases hj : j.val < r
  · rw [if_pos hj]; exact Umat_left_column_eq_ite c _ i j hj
  · rw [if_neg hj]
    by_cases hi : i.val < r
    · rw [dif_pos hi, Umat_top_apply c h _ i j hi (by omega)]
      simp only [colMix, dif_pos hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Umat_top_apply c h b _ j (by simp) (by omega)]
    · rw [dif_neg hi]; exact Umat_colMix_apply_of_le c h u b i j (by omega)

def adelicSuperdiagonalSum {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : RamanujanSelberg.Ad k := ∑ i, ∑ j, if i.val + 1 = j.val then M i j else 0

theorem adelicSuperdiagonalSum_conj {N r : ℕ} (h1 : 1 ≤ r) (h : r < N) (V : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    (hV : ∀ p q : Fin N, q.val < r → V p q = if p = q then 1 else 0) (w u' : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))
    (hw : w * u' = 1) :
    adelicSuperdiagonalSum ((blk w : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * V * (blk u' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) = adelicSuperdiagonalSum V +
      ∑ m : Fin r, (w ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0) * V (Fin.castLE h.le m) ⟨r, h⟩ := by
  set D := ∑ m : Fin r, (w ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0) * V (Fin.castLE h.le m) ⟨r, h⟩
  have hent : ∀ i j : Fin N, i.val + 1 = j.val →
      ((blk w : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * V * (blk u' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) i j = V i j + (if i.val + 1 = r then D else 0) := by
    intro i j hij
    rw [conj_entry h.le V hV w u' hw i j]
    have hne : i ≠ j := fun e => by rw [e] at hij; omega
    by_cases hj : j.val < r
    · rw [if_pos hj, if_neg hne, hV i j hj, if_neg hne, if_neg (show ¬ i.val + 1 = r by omega), add_zero]
    · rw [if_neg hj]
      by_cases hi : i.val < r
      · rw [dif_pos hi, if_pos (show i.val + 1 = r by omega)]
        have hi' : i.val = r - 1 := by omega
        have hj' : j = ⟨r, h⟩ := Fin.ext (by simp; omega)
        subst hj'
        have e1 : (⟨i.val, hi⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hi'
        have hs : ∑ m : Fin r, (if m.val = r - 1 then V (Fin.castLE h.le m) ⟨r, h⟩ else 0) = V i ⟨r, h⟩ := by
          rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
          · rw [if_pos rfl]; congr 1; exact Fin.ext (by simp; omega)
          · intro m _ hm; rw [if_neg (fun e => hm (Fin.ext e))]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        rw [e1]
        simp only [D, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
        rw [hs]
        ring
      · rw [dif_neg hi, if_neg (show ¬ i.val + 1 = r by omega), add_zero]
  unfold adelicSuperdiagonalSum
  have e : ∀ i j : Fin N, (if i.val + 1 = j.val then ((blk w : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) * V * (blk u' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) i j else 0) =
      (if i.val + 1 = j.val then V i j else 0) + (if i.val + 1 = j.val ∧ i.val + 1 = r then D else 0) := by
    intro i j
    by_cases hij : i.val + 1 = j.val
    · rw [if_pos hij, if_pos hij, hent i j hij]
      by_cases hr : i.val + 1 = r
      · rw [if_pos hr, if_pos ⟨hij, hr⟩]
      · rw [if_neg hr, if_neg (fun h' => hr h'.2)]
    · rw [if_neg hij, if_neg hij, if_neg (fun h' => hij h'.1), add_zero]
  simp only [e, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin N)]
  · rw [Finset.sum_eq_single (⟨r, h⟩ : Fin N)]
    · rw [if_pos ⟨by simp; omega, by simp; omega⟩]
    · intro j _ hj; rw [if_neg (fun h' => hj (Fin.ext (by simp; omega)))]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => if_neg (fun h' => hi (Fin.ext (by simp; omega)))
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem act_mul (g : GlobalChoices k) {N : ℕ} (s x y : RamanujanSelberg.G k N) : g.act s (x * y) = g.act (g.act s x) y := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, _root_.mul_inv_rev, mul_assoc]

theorem prod_map_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μa : Measure α) (ν : Measure β) [SFinite ν]
    (e : β ≃ᵐ β) (he : MeasurePreserving e ν ν) : MeasurePreserving (Prod.map id e) (μa.prod ν) (μa.prod ν) := by
  refine ⟨measurable_id.prodMap e.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (measurable_id.prodMap e.measurable) hs, Measure.prod_apply hs,
    Measure.prod_apply ((measurable_id.prodMap e.measurable) hs)]
  refine lintegral_congr fun x => ?_
  show ν (e ⁻¹' (Prod.mk x ⁻¹' s)) = ν (Prod.mk x ⁻¹' s)
  exact he.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

theorem isUnit_Umat (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) {N r : ℕ} (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    IsUnit (SliceUnipotent c b) := isUnit_unitri _ (Umat_apply_diag c b) (Umat_apply_of_gt c b)

theorem inv_of (hM : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.InvM) : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Inv := by
  intro k _ _ g n r h1 h2 Φ u hu1 hKO hinv a hψ
  have hN : 2 * r < 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  haveI : g.μ.IsAddHaarMeasure := g.hμ.1
  obtain ⟨e, he, hmp⟩ := hM k g.μ g.hμ.1 (2 * n + 1) r hN u hu1 hKO
  have hinv' : ∀ x, g.c (g.c x) = x := (conjStd k g.c g.hc).1
  unfold GlobalChoices.H
  rw [ab_mul a u hKO hu1]
  congr 1
  have hE := prod_map_right (Measure.pi fun _ : QL.InertMiddleCoordinates (2 * n + 1) r => g.μm) (Measure.pi fun _ => g.μ) e hmp
  let E := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c)) e
  have hE' : MeasurePreserving E ((Measure.pi fun _ : QL.InertMiddleCoordinates (2 * n + 1) r => g.μm).prod (Measure.pi fun _ => g.μ))
      ((Measure.pi fun _ : QL.InertMiddleCoordinates (2 * n + 1) r => g.μm).prod (Measure.pi fun _ => g.μ)) := hE
  conv_rhs => rw [← hE'.integral_comp']
  congr 1
  funext b
  have hEb : E b = (b.1, colMix hN u b.2) := Prod.ext rfl (congrFun he b.2)
  show Φ (g.act (GlobalChoices.un (adelicSliceBasePoint _ r)) (GlobalChoices.un (blk (a * u).val) * GlobalChoices.un (SliceUnipotent g.c b))) * ((g.Z _).χ (GlobalChoices.un (SliceUnipotent g.c b)))⁻¹ =
    Φ (g.act (GlobalChoices.un (adelicSliceBasePoint _ r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c (E b)))) * ((g.Z _).χ (GlobalChoices.un (SliceUnipotent g.c (E b))))⁻¹
  rw [hEb]
  set b' : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k) := (b.1, colMix hN u b.2)
  have hV : SliceUnipotent g.c b' = (blk u.val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b * blk (u⁻¹).val :=
    Umat_colMix_eq_conj_blk g.c hN u b
  have hU : SliceUnipotent g.c b = (blk (u⁻¹).val : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k)) * SliceUnipotent g.c b' * blk u.val := by
    rw [hV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, blk_mul hrN, ← Units.val_mul, inv_mul_cancel, Units.val_one, blk_one,
      Matrix.one_mul, Matrix.mul_assoc, blk_mul hrN, ← Units.val_mul, inv_mul_cancel, Units.val_one, blk_one, Matrix.mul_one]
  have hX : GlobalChoices.un (blk (a * u).val) * GlobalChoices.un (SliceUnipotent g.c b) =
      GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b') * (GlobalChoices.un (blk u.val) : RamanujanSelberg.G k (2 * n + 1)) := by
    apply Units.ext
    rw [Units.val_mul (GlobalChoices.un (blk (a * u).val)), Units.val_mul (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b')),
      Units.val_mul (GlobalChoices.un (blk a.val))]
    rw [unitOfMatrix_val₂ _ (isUnit_blk hrN _ (a * u).isUnit), unitOfMatrix_val₂ _ (isUnit_Umat g.c b), unitOfMatrix_val₂ _ (isUnit_blk hrN _ a.isUnit),
      unitOfMatrix_val₂ _ (isUnit_Umat g.c b'), unitOfMatrix_val₂ _ (isUnit_blk hrN _ u.isUnit), hV, Units.val_mul a u, ← blk_mul hrN]
    simp only [Matrix.mul_assoc]
    rw [blk_mul hrN (u⁻¹).val u.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, blk_one, Matrix.mul_one]
  have hs0 : g.InAdelicSymmetricSpace (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b'))) :=
    act_mem_symmetricSpace_of_involution g hinv' _ _ (s0_sq (by omega)) (s0_bar g (by omega))
  have hΦ : Φ (g.act (GlobalChoices.un (adelicSliceBasePoint _ r)) (GlobalChoices.un (blk (a * u).val) * GlobalChoices.un (SliceUnipotent g.c b))) =
      Φ (g.act (GlobalChoices.un (adelicSliceBasePoint _ r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b'))) := by
    rw [hX, act_mul, hinv _ hs0]
  rw [hΦ]
  by_cases hz : Φ (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b'))) = 0
  · rw [hz, zero_mul, zero_mul]
  · congr 2
    have hc := adelicSuperdiagonalSum_conj (by omega : 1 ≤ r) (by omega : r < 2 * n + 1) (SliceUnipotent g.c b') (Umat_left_column_eq_ite g.c b') (u⁻¹).val u.val
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [← hU] at hc
    unfold adelicSuperdiagonalSum at hc
    unfold Fix.χ
    rw [unitOfMatrix_val₂ _ (isUnit_Umat g.c b), unitOfMatrix_val₂ _ (isUnit_Umat g.c b'), hc, AddChar.map_add_eq_mul, (g.hψ.1 _), hψ b' hz, mul_one]

end ArtinGaloisProofs.SliceMinorEstimates
