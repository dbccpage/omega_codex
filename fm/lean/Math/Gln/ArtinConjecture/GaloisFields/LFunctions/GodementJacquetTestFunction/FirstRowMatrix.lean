import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.BoxEvaluation
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

def firstRowMatrix₂ (n : ℕ) (q : Fin n → x.K) : Matrix (Fin n) (Fin n) x.K :=
  of fun i l => if i.val = 0 then q l else (1 : Matrix (Fin n) (Fin n) x.K) i l

theorem firstRowMatrix_mul_apply (n : ℕ) (q : Fin n → x.K) (G : Matrix (Fin n) (Fin n) x.K) (i s : Fin n) :
    (firstRowMatrix₂ n q * G) i s = if i.val = 0 then ∑ l, q l * G l s else G i s := by
  rw [mul_apply]
  by_cases hi : i.val = 0
  · simp only [firstRowMatrix₂, of_apply, if_pos hi]
  · simp only [firstRowMatrix₂, of_apply, if_neg hi]
    rw [← mul_apply, Matrix.one_mul]

theorem sum_split {n : ℕ} (i0 : Fin n) (hi0 : i0.val = 0) (f : Fin n → x.K) :
    ∑ l, f l = f i0 + ∑ l, (if l.val = 0 then 0 else f l) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos hi0, zero_add]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [if_neg (fun h => (Finset.mem_erase.1 hl).1 (Fin.ext (by omega)))]

theorem firstRowMatrix_blockTriangular (n : ℕ) (q : Fin n → x.K) : (firstRowMatrix₂ n q).BlockTriangular id := by
  intro i l h
  simp only [id] at h
  have hl := Fin.lt_def.1 h
  simp only [firstRowMatrix₂, of_apply]
  rw [if_neg (by omega), one_apply_ne (fun e => by subst e; exact lt_irrefl _ h)]

theorem det_firstRowMatrix {n : ℕ} (i0 : Fin n) (hi0 : i0.val = 0) (q : Fin n → x.K) : (firstRowMatrix₂ n q).det = q i0 := by
  rw [det_of_isUpperTriangular (firstRowMatrix_blockTriangular n q)]
  rw [Finset.prod_eq_single i0 (fun b _ hb => by
    simp only [firstRowMatrix₂, of_apply]; rw [if_neg (fun h => hb (Fin.ext (by omega)))]; simp) (by simp)]
  simp [firstRowMatrix₂, hi0]


theorem norm_uniformizer_spec (D : Ms x) : ‖(D.ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ ∧ 0 < ‖(D.ϖ : x.K)‖ ∧ ‖(D.ϖ : x.K)‖ < 1 := by
  have hr : ‖(D.ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := norm_ϖ D
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  refine ⟨hr, by rw [hr]; positivity, by rw [hr]; exact inv_lt_one_of_one_lt₀ hq⟩

theorem box_dec (D : Ms x) {n : ℕ} (m : ℕ) (d : ℤ) (hm1 : 1 ≤ m) (g : x.G n)
    (hg : g.val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m) (i0 : Fin n) (hi0 : i0.val = 0) :
    ∃ c : Fin n → x.K, (∀ l : Fin n, l.val ≠ 0 → ‖c l‖ ≤ ‖(D.ϖ : x.K)‖ ^ d) ∧ ‖c i0‖ = ‖g.val.det‖ ∧
      ∀ s, g.val i0 s = (if s.val = 0 then c i0 else 0) + ∑ l, (if l.val = 0 then 0 else c l * g.val l s) := by
  obtain ⟨hr, hr0, hr1'⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  set Pm : Matrix (Fin n) (Fin n) x.K := of fun i j => if i.val = 0 then (1 : Matrix (Fin n) (Fin n) x.K) i j else g.val i j
  have hPc : SymplecticTransfer.Cong x.v m Pm := fun i j => by
    rw [Matrix.sub_apply]
    simp only [Pm, of_apply]
    split_ifs with hi
    · rw [sub_self, norm_zero]; exact pow_nonneg (inv_nonneg.2 (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ x.v)).le) _
    · have := (hg i j).2.2 hi; rw [hr, zpow_natCast] at this; exact this
  obtain ⟨P, hP, hPv⟩ := SymplecticTransfer.Cong.exists_gl (by omega : 0 < m) hPc
  obtain ⟨-, hPi, -, hPi1, hPd⟩ := principalCongruenceSubgroup_entry_bounds D hP
  set c : Fin n → x.K := (fun t => g.val i0 t) ᵥ* (P⁻¹).val with hc
  have key : c ᵥ* P.val = fun t => g.val i0 t := by
    rw [hc, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
  have hgQ : g.val = firstRowMatrix₂ n c * P.val := by
    refine Matrix.ext fun i l => ?_
    rw [firstRowMatrix_mul_apply]
    by_cases hi : i.val = 0
    · have e : i = i0 := Fin.ext (by omega)
      subst e
      rw [if_pos hi]
      exact (congrFun key l).symm
    · rw [if_neg hi, hPv]; simp [Pm, hi]
  refine ⟨c, fun l hl => ?_, ?_, fun s => ?_⟩
  · rw [hc, vecMul]
    refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun t => ?_
    rw [norm_mul]
    by_cases ht : t.val = 0
    · have e : t = i0 := Fin.ext (by omega)
      subst e
      have h1 := (hg t t).1 ht ht
      have h3 := hPi t l
      rw [one_apply_ne (fun e => hl (by rw [← e]; exact ht)), sub_zero] at h3
      calc ‖g.val t t‖ * ‖(P⁻¹).val t l‖ ≤ r ^ (d - m) * r ^ (m : ℤ) :=
            mul_le_mul h1 h3 (norm_nonneg _) (zpow_pos hr0 _).le
        _ = r ^ d := by rw [← zpow_add₀ hr0.ne']; ring_nf
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hPi1 t l)).trans ((hg i0 t).2.1 hi0 ht)
  · rw [hgQ, det_mul, det_firstRowMatrix i0 hi0, norm_mul, hPd, mul_one]
  · have := congrFun key s
    rw [← this, vecMul, dotProduct, sum_split i0 hi0]
    congr 1
    · rw [hPv]; simp only [Pm, of_apply, if_pos hi0, one_apply]
      by_cases hs : s.val = 0
      · rw [if_pos (Fin.ext (by omega) : i0 = s), if_pos hs, mul_one]
      · rw [if_neg (fun e => hs (by rw [← e]; exact hi0)), if_neg hs, mul_zero]
    · refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rfl
      · rw [hPv]; simp [Pm, hl]


theorem box_entry_bounds (D : Ms x) {n : ℕ} (m : ℕ) (d : ℤ) (hm1 : 1 ≤ m) {M : Matrix (Fin n) (Fin n) x.K}
    (hM : M ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m) :
    (∀ l s : Fin n, l.val ≠ 0 → ‖M l s‖ ≤ 1) ∧
    (∀ l s : Fin n, l.val ≠ 0 → l ≠ s → ‖M l s‖ ≤ ‖(D.ϖ : x.K)‖ ^ (m : ℤ)) ∧
    (∀ l : Fin n, l.val ≠ 0 → ‖M l l‖ = 1) ∧
    (∀ l s : Fin n, l.val = 0 → ‖M l s‖ ≤ ‖(D.ϖ : x.K)‖ ^ (d - m)) ∧
    (∀ l s : Fin n, l.val = 0 → s.val ≠ 0 → ‖M l s‖ ≤ ‖(D.ϖ : x.K)‖ ^ d) := by
  obtain ⟨hr, hr0, hr1⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1.le h
  have hrm : r ^ (m : ℤ) < 1 := zpow_lt_one₀ hr0 hr1 (by omega)
  refine ⟨fun l s hl => ?_, fun l s hl hls => ?_, fun l hl => ?_, fun l s hl => ?_, fun l s hl hs => (hM l s).2.1 hl hs⟩
  · have h3 := (hM l s).2.2 hl
    have e : M l s = (M l s - (1 : Matrix (Fin n) (Fin n) x.K) l s) + (1 : Matrix (Fin n) (Fin n) x.K) l s := by ring
    rw [e]
    refine nonarchimedean_norm_add_le _ _ 1 (h3.trans hrm.le) ?_
    rw [one_apply]; split_ifs <;> simp
  · have := (hM l s).2.2 hl; rwa [one_apply_ne hls, sub_zero] at this
  · have h3 := (hM l l).2.2 hl
    rw [one_apply_eq] at h3
    have e : M l l = (M l l - 1) + 1 := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (h3.trans_lt hrm).ne)]
    rw [norm_one]; exact max_eq_right (h3.trans hrm.le)
  · by_cases hs : s.val = 0
    · exact (hM l s).1 hl hs
    · exact ((hM l s).2.1 hl hs).trans (mono _ _ (by omega))

def tq (D : Ms x) (n : ℕ) (j : ℕ) (ν : Fin n → x.K) : Fin n → x.K :=
  fun l => if l.val = 0 then ((D.ϖ : x.K)) ^ j else ν l

def tG (D : Ms x) {n : ℕ} (h : 0 < n) (j : ℕ) (ν : Fin n → x.K) : x.G n :=
  GeneralLinearGroup.mkOfDetNeZero (firstRowMatrix₂ n (tq D n j ν)) (by
    rw [det_firstRowMatrix ⟨0, h⟩ rfl]; simp [tq])

theorem tG_mul_val_apply (D : Ms x) {n : ℕ} (h : 0 < n) (j : ℕ) (ν : Fin n → x.K) (g : x.G n) (i s : Fin n) :
    (tG D h j ν * g).val i s = if i.val = 0 then
      (D.ϖ : x.K) ^ j * g.val ⟨0, h⟩ s + ∑ l, (if l.val = 0 then 0 else ν l * g.val l s) else g.val i s := by
  rw [Units.val_mul]
  show (firstRowMatrix₂ n (tq D n j ν) * g.val) i s = _
  rw [firstRowMatrix_mul_apply, sum_split ⟨0, h⟩ rfl]
  split_ifs
  · have e0 : tq D n j ν ⟨0, h⟩ = (D.ϖ : x.K) ^ j := by simp [tq]
    rw [e0]; congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.val = 0
    · simp [hl]
    · simp [tq, hl]
  · rfl

theorem norm_det_tG_mul (D : Ms x) {n : ℕ} (h : 0 < n) (j : ℕ) (ν : Fin n → x.K) (g : x.G n) :
    ‖(tG D h j ν * g).val.det‖ = ‖(D.ϖ : x.K)‖ ^ j * ‖g.val.det‖ := by
  rw [Units.val_mul, det_mul, norm_mul]
  show ‖(firstRowMatrix₂ n (tq D n j ν)).det‖ * _ = _
  rw [det_firstRowMatrix ⟨0, h⟩ rfl]; simp [tq, norm_pow]


theorem tG_mul_mem_of_mem_Xk (D : Ms x) {n : ℕ} (h : 0 < n) (m : ℕ) (d : ℤ) (hm1 : 1 ≤ m) (j : ℕ) (ν : Fin n → x.K)
    (hν : ∀ l : Fin n, l.val ≠ 0 → ‖ν l‖ ≤ ‖(D.ϖ : x.K)‖ ^ d) (g : x.G n)
    (hg : g ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m)) :
    tG D h j ν * g ∈ BoxDeterminantShell (x := x) n ‖(D.ϖ : x.K)‖ (d - m) d m (d - m + j) := by
  obtain ⟨hr, hr0, hr1⟩ := norm_uniformizer_spec D
  set r := ‖(D.ϖ : x.K)‖
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1.le h
  have hrj : ‖(D.ϖ : x.K) ^ j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ hr0.le hr1.le
  obtain ⟨hgB, hgd⟩ := hg
  obtain ⟨b1, b2, b3, b4, b5⟩ := box_entry_bounds D m d hm1 hgB
  refine ⟨fun i s => ⟨fun hi hs => ?_, fun hi hs => ?_, fun hi => ?_⟩, ?_⟩
  · rw [tG_mul_val_apply, if_pos hi]
    refine nonarchimedean_norm_add_le _ _ _ ?_ (nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun l => ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hrj).trans (b4 _ _ rfl)
    · split_ifs with hl
      · simp; exact (zpow_pos hr0 _).le
      · rw [norm_mul]
        calc ‖ν l‖ * ‖g.val l s‖ ≤ r ^ d * r ^ (m : ℤ) :=
              mul_le_mul (hν l hl) (b2 l s hl (fun e => hl (by rw [e]; exact hs))) (norm_nonneg _) (zpow_pos hr0 _).le
          _ ≤ r ^ (d - m) := by rw [← zpow_add₀ hr0.ne']; exact mono _ _ (by omega)
  · rw [tG_mul_val_apply, if_pos hi]
    refine nonarchimedean_norm_add_le _ _ _ ?_ (nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun l => ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hrj).trans (b5 _ _ rfl hs)
    · split_ifs with hl
      · simp; exact (zpow_pos hr0 _).le
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (b1 l s hl)).trans (hν l hl)
  · have := (hgB i s).2.2 hi
    rwa [tG_mul_val_apply, if_neg hi]
  · rw [norm_det_tG_mul, hgd, ← zpow_natCast, ← zpow_add₀ hr0.ne']; congr 1; ring

end ArtinGaloisProofs.GodementJacquetBox
