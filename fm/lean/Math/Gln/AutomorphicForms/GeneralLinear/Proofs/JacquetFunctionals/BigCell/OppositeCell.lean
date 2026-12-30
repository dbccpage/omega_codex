import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCellBlocks

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellParametrisation
open GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

def LastColumnMatrix₂ (x : Fin m → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := of fun a b => if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0

lemma Cw_mul_Cw_eq_zero (x y : Fin m → 𝕜) : LastColumnMatrix₂ x * LastColumnMatrix₂ y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = Fin.last m
  · subst hc; simp [LastColumnMatrix₂]
  · simp [LastColumnMatrix₂, hc]

lemma columnUnipotent_val_eq_one_add_lastColumnMatrix (x : Fin m → 𝕜) : (uc x).val = 1 + LastColumnMatrix₂ x := by
  have hM : (of fun a b : Fin (m + 1) => (if a = b then (1 : 𝕜) else 0) + if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0) = 1 + LastColumnMatrix₂ x := by
    ext a b; simp [LastColumnMatrix₂, Matrix.one_apply]
  have hu : IsUnit (of fun a b : Fin (m + 1) => (if a = b then (1 : 𝕜) else 0) + if b = Fin.last m then Fin.lastCases (motive := fun _ => 𝕜) 0 x a else 0) := by
    rw [hM]
    refine ⟨⟨1 + LastColumnMatrix₂ x, 1 - LastColumnMatrix₂ x, ?_, ?_⟩, rfl⟩
    · rw [add_mul, mul_sub, mul_sub, Cw_mul_Cw_eq_zero]; simp
    · rw [sub_mul, mul_add, mul_add, Cw_mul_Cw_eq_zero]; simp
  unfold uc gm
  rw [dif_pos hu]
  exact hM

lemma mul_uc1 (N : GL (Fin (m + 1)) 𝕜) (x : Fin m → 𝕜) (a : Fin (m + 1)) (b : Fin m) : (N * uc x).val a b.castSucc = N.val a b.castSucc := by
  rw [Units.val_mul, columnUnipotent_val_eq_one_add_lastColumnMatrix, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  have : b.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last b).ne
  simp [LastColumnMatrix₂, this]

lemma mul_columnUnipotent_apply_last (N : GL (Fin (m + 1)) 𝕜) (x : Fin m → 𝕜) (a : Fin (m + 1)) : (N * uc x).val a (Fin.last m) = N.val a (Fin.last m) + ∑ c : Fin m, N.val a c.castSucc * x c := by
  rw [Units.val_mul, columnUnipotent_val_eq_one_add_lastColumnMatrix, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [LastColumnMatrix₂]

lemma mul_permMatrix_inv_apply₃ {k : ℕ} (π : Equiv.Perm (Fin k)) (g : GL (Fin k) 𝕜) (a b : Fin k) : (g * (pm π)⁻¹).val a b = g.val a (π b) := by
  have : ((pm π : GL (Fin k) 𝕜)⁻¹).val = (1 : Matrix _ _ 𝕜).submatrix (Equiv.refl _) π := rfl
  rw [Units.val_mul, this, Matrix.mul_apply]
  simp [Matrix.one_apply]

lemma coords (a : 𝕜ˣ) (h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (q : GL (Fin (m + 1)) 𝕜) (h1 : ∀ i j, q.val i.succ j.succ = h.val i j) (h2 : ∀ i : Fin m, q.val i.succ 0 = 0)
    (h3 : q.val 0 0 = a.val) : LowerLeftBlock₅ (q * (sg (m + 1))⁻¹ * uc x).val = h.val ∧ xk (q * (sg (m + 1))⁻¹ * uc x).val = x ∧ ak (q * (sg (m + 1))⁻¹ * uc x).val = a.val := by
  have s1 : ∀ (i : Fin (m + 1)) (b : Fin m), (q * (sg (m + 1))⁻¹).val i b.castSucc = q.val i b.succ := by
    intro i b; unfold sg; rw [mul_permMatrix_inv_apply₃, finRotate_succ_apply, Fin.coeSucc_eq_succ]
  have s2 : ∀ i : Fin (m + 1), (q * (sg (m + 1))⁻¹).val i (Fin.last m) = q.val i 0 := by
    intro i; unfold sg; rw [mul_permMatrix_inv_apply₃, finRotate_succ_apply, Fin.last_add_one]
  have hB : LowerLeftBlock₅ (q * (sg (m + 1))⁻¹ * uc x).val = h.val := by
    ext i j
    show (q * (sg (m + 1))⁻¹ * uc x).val i.succ j.castSucc = _
    rw [mul_uc1, s1, h1]
  have hc : ck (q * (sg (m + 1))⁻¹ * uc x).val = h.val.mulVec x := by
    funext i
    show (q * (sg (m + 1))⁻¹ * uc x).val i.succ (Fin.last m) = _
    rw [mul_columnUnipotent_apply_last, s2, h2, zero_add, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [s1, h1]
  have hx : xk (q * (sg (m + 1))⁻¹ * uc x).val = x := by
    unfold xk
    rw [hB, hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_val_ne_zero₂ h)), Matrix.one_mulVec]
  refine ⟨hB, hx, ?_⟩
  unfold ak
  rw [hx, mul_columnUnipotent_apply_last, s2, h3]
  simp only [mul_uc1]
  ring

lemma det_uni {k : ℕ} (y : GL (Fin k) 𝕜) (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]
  · intro i j hij
    have hij' : j < i := hij
    rw [hy i j hij'.le, if_neg (ne_of_gt hij')]

lemma det_diagonalUnits {k : ℕ} (t : Fin k → 𝕜ˣ) : (dg t).val.det = ∏ i, (t i).val := by
  show (diagonal fun i => (t i).val).det = _
  rw [Matrix.det_diagonal]

lemma mp_prod (s : ℂ) (h1 : mp (1 : 𝕜) s = 1) (hm : ∀ u v : 𝕜, u ≠ 0 → v ≠ 0 → mp (u * v) s = mp u s * mp v s) {ι : Type} (S : Finset ι) (t : ι → 𝕜ˣ) :
    mp (∏ i ∈ S, (t i).val) s = ∏ i ∈ S, mp (t i).val s := by
  induction S using Finset.induction_on with
  | empty => simpa using h1
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hm _ _ (t a).ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (t i).ne_zero), ih]

theorem main : CharacterSmoothMultiplicative → LastColumnCellSection := by
  intro hS 𝕜 _ m x₁ X φ hφ ρ hρ
  obtain ⟨hA1, hchm, hmpm1, -, -, -⟩ := hS 𝕜 x₁ ((m : ℂ) / 2)
  obtain ⟨hA2, -, hmpm2, -, hmp12, -⟩ := hS 𝕜 0 (-1 / 2)
  have hadd : ∀ (s s' : ℂ) (v : 𝕜), mp v (s + s') = mp v s * mp v s' := fun s s' v => (hS 𝕜 0 s).2.2.2.2.2 s' v
  set A₁ : 𝕜 → ℂ := fun v => if h : v = 0 then 0 else ArchimedeanWhittaker.ch x₁ (Units.mk0 v h) * mp v ((m : ℂ) / 2) with hA₁
  set A₂ : 𝕜 → ℂ := fun v => if h : v = 0 then 0 else ArchimedeanWhittaker.ch 0 (Units.mk0 v h) * mp v (-1 / 2) with hA₂
  have hA2v : ∀ v : 𝕜, v ≠ 0 → A₂ v = mp v (-1 / 2) := by
    intro v hv; simp [hA₂, hv, ArchimedeanWhittaker.ch]
  have hA1v : ∀ (v : 𝕜) (hv : v ≠ 0), A₁ v = ArchimedeanWhittaker.ch x₁ (Units.mk0 v hv) * mp v ((m : ℂ) / 2) := by
    intro v hv; simp only [hA₁, dif_neg hv]
  have hA1m : ∀ (t : 𝕜ˣ) (v : 𝕜), v ≠ 0 → A₁ (t.val * v) = ArchimedeanWhittaker.ch x₁ t * mp t.val ((m : ℂ) / 2) * A₁ v := by
    intro t v hv
    have htv : t.val * v ≠ 0 := mul_ne_zero t.ne_zero hv
    rw [hA1v _ hv, hA1v _ htv]
    have : Units.mk0 (t.val * v) htv = t * Units.mk0 v hv := Units.ext rfl
    rw [this, hchm, hmpm1 _ _ t.ne_zero hv]; ring
  have hTP : ∀ g : GL (Fin (m + 1)) 𝕜, LastColumnCellFunction x₁ φ ρ g = if (LowerLeftBlock₅ g.val).det = 0 then 0 else A₁ (ak g.val) * φ (lowerLeftBlock₆ g) * A₂ (LowerLeftBlock₅ g.val).det * ρ (xk g.val) := by
    intro g
    unfold LastColumnCellFunction
    by_cases hB : (LowerLeftBlock₅ g.val).det = 0
    · rw [if_pos hB, dif_neg (fun h => (cel_iff_det_Bk_ne_zero g).mp h.1 hB)]
    · have hc : cap g ≠ 0 := by rw [cap_eq g hB]; exact ak_ne_zero_of_det_ne_zero g.val (det_val_ne_zero₂ g) hB
      rw [if_neg hB, dif_pos ⟨(cel_iff_det_Bk_ne_zero g).mpr hB, hc⟩, ← hA1v _ hc, cap_eq g hB, cellLeviPart_val g hB, hA2v _ hB, cellUnipotentCoordinate_eq g hB]
  obtain ⟨Φ₀, hΦ₀, hΦ₀'⟩ := hφ.1 1
  have hφΦ : ∀ h : GL (Fin m) 𝕜, φ h = Φ₀ h.val := by
    intro h
    have := hΦ₀' h
    simpa only [one_mul, MonoidHom.id_apply] using this
  obtain ⟨R, hR⟩ := hρ.2.isBounded.exists_norm_le
  have hρ0 : ∀ x, R < ‖x‖ → ρ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => absurd (hR x h) (not_le.mpr hx))
  have hΘ := theta_p Φ₀ A₁ A₂ ρ hΦ₀ hA1 hA2 hρ.1 R hρ0
  have hTΘ : ∀ g : GL (Fin (m + 1)) 𝕜, LastColumnCellFunction x₁ φ ρ g = if (LowerLeftBlock₅ g.val).det = 0 then 0 else A₁ (ak g.val) * Φ₀ (LowerLeftBlock₅ g.val) * A₂ (LowerLeftBlock₅ g.val).det * ρ (xk g.val) := by
    intro g
    rw [hTP]
    by_cases hB : (LowerLeftBlock₅ g.val).det = 0
    · rw [if_pos hB, if_pos hB]
    · rw [if_neg hB, if_neg hB, hφΦ, cellLeviPart_val g hB]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g
    refine ⟨fun x => if (LowerLeftBlock₅ (g.val * of x)).det = 0 then 0 else A₁ (ak (g.val * of x)) * Φ₀ (LowerLeftBlock₅ (g.val * of x)) * A₂ (LowerLeftBlock₅ (g.val * of x)).det * ρ (xk (g.val * of x)), ?_, ?_⟩
    · have hmap : ContDiff ℝ ω' (fun x : Mx (m + 1) 𝕜 => ((fun a b => (g.val * of x) a b) : Mx (m + 1) 𝕜)) := by
        refine contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
        simp only [Matrix.mul_apply]
        refine ContDiff.sum fun c _ => contDiff_const.mul ?_
        exact contDiff_apply_apply ℝ 𝕜 c b
      refine hΘ.comp hmap.contDiffOn ?_
      intro x hx
      show (g.val * of x).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (det_val_ne_zero₂ g) hx
    · intro h
      exact hTΘ (g * h)
  · intro y t g hy
    obtain ⟨y', hy'u, hy'⟩ := low_blk y hy
    rw [hTP, hTP]
    have hBm := cellBlock_unipotent_mul_diagonal_mul y t g hy y' hy'
    by_cases hB : (LowerLeftBlock₅ g.val).det = 0
    · have : (LowerLeftBlock₅ (y * dg t * g).val).det = 0 := by rw [hBm, Matrix.det_mul, hB, mul_zero]
      rw [if_pos hB, if_pos this, mul_zero]
    · have hB' : (LowerLeftBlock₅ (y * dg t * g).val).det ≠ 0 := by rw [hBm, Matrix.det_mul]; exact mul_ne_zero (det_val_ne_zero₂ _) hB
      rw [if_neg hB, if_neg hB']
      have hcm : lowerLeftBlock₆ (y * dg t * g) = y' * dg (fun i => t i.succ) * lowerLeftBlock₆ g := by
        apply Units.ext
        rw [cellLeviPart_val _ hB', hBm, Units.val_mul (y' * dg fun i => t i.succ), cellLeviPart_val g hB]
      have hd : (LowerLeftBlock₅ (y * dg t * g).val).det = (∏ i : Fin m, (t i.succ).val) * (LowerLeftBlock₅ g.val).det := by
        rw [hBm, Matrix.det_mul, Units.val_mul, Matrix.det_mul, det_uni y' hy'u, det_diagonalUnits, one_mul]
      rw [cellScalar_unipotent_mul_diagonal_mul y t g hy y' hy' hB, xk_uni_mul_dg_mul y t g hy y' hy' hB, hA1m _ _ (ak_ne_zero_of_det_ne_zero g.val (det_val_ne_zero₂ g) hB), hcm, hφ.2 y' _ (lowerLeftBlock₆ g) hy'u, hA2v _ hB', hA2v _ hB, hd,
        hmpm2 _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => (t i.succ).ne_zero) hB, mp_prod _ hmp12 hmpm2, Fin.prod_univ_succ]
      have P : (∏ i : Fin m, ArchimedeanWhittaker.ch (X.getD i 0) (t i.succ) * mp (t i.succ).val (((m : ℂ) - 1) / 2 - i.val)) * ∏ i : Fin m, mp (t i.succ).val (-1 / 2) =
          ∏ i : Fin m, ArchimedeanWhittaker.ch ((x₁ :: X).getD (i.succ : Fin (m + 1)).val 0) (t i.succ) * mp (t i.succ).val ((((m + 1 : ℕ) : ℂ) - 1) / 2 - ((i.succ : Fin (m + 1)).val : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_assoc, ← hadd]
        simp only [Fin.val_succ, List.getD_cons_succ]
        congr 2
        push_cast; ring
      rw [← P]
      have Q : mp (t 0).val ((((m + 1 : ℕ) : ℂ) - 1) / 2 - ((0 : Fin (m + 1)).val : ℂ)) = mp (t 0).val ((m : ℂ) / 2) := by
        congr 1
        simp only [Fin.val_zero]
        push_cast; ring
      rw [Q]
      simp only [Fin.val_zero, List.getD_cons_zero]
      ring
  · intro g hg
    rw [hTP] at hg
    by_cases hB : (LowerLeftBlock₅ g.val).det = 0
    · rw [if_pos hB] at hg; exact absurd rfl hg
    · rw [if_neg hB] at hg
      refine ⟨(cel_iff_det_Bk_ne_zero g).mpr hB, ?_⟩
      rw [cellUnipotentCoordinate_eq g hB]
      exact subset_tsupport _ (fun h0 => hg (by rw [h0, mul_zero]))
  · intro a h x q h1 h2 h3
    obtain ⟨c1, c2, c3⟩ := coords a h x q h1 h2 h3
    have hB : (LowerLeftBlock₅ (q * (sg (m + 1))⁻¹ * uc x).val).det ≠ 0 := by rw [c1]; exact det_val_ne_zero₂ h
    refine ⟨(cel_iff_det_Bk_ne_zero _).mpr hB, ?_, ?_, ?_⟩
    · apply Units.ext; rw [cellLeviPart_val _ hB, c1]
    · rw [cellUnipotentCoordinate_eq _ hB, c2]
    · rw [cap_eq _ hB, c3]

end GeneralLinearForms.Proofs₂.CellParametrisation
