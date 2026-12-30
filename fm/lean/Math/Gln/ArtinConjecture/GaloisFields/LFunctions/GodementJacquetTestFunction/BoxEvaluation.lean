import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.BoxClopen
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

theorem nonarchimedean_norm_sum_le {ι : Type} [Fintype ι] (f : ι → x.K) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i

theorem nonarchimedean_norm_add_le (a b : x.K) (C : ℝ) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) : ‖a + b‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem principalCongruenceSubgroup_entry_bounds (D : Ms x) {n : ℕ} {M : ℕ} {j : x.G n} (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) M) :
    (∀ i t, ‖j.val i t - (1 : Matrix (Fin n) (Fin n) x.K) i t‖ ≤ ‖(D.ϖ : x.K)‖ ^ (M : ℤ)) ∧
    (∀ i t, ‖(j⁻¹).val i t - (1 : Matrix (Fin n) (Fin n) x.K) i t‖ ≤ ‖(D.ϖ : x.K)‖ ^ (M : ℤ)) ∧
    (∀ i t, ‖j.val i t‖ ≤ 1) ∧ (∀ i t, ‖(j⁻¹).val i t‖ ≤ 1) ∧ ‖j.val.det‖ = 1 := by
  have h1 := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hj)
  have h2 := SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ hj)
  have h3 := SymplecticTransfer.mem_integralGL_iff_norm_det.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ hj)
  rw [norm_ϖ D, zpow_natCast]
  refine ⟨fun i t => ?_, fun i t => ?_, h2.1, h2.2, h3.2⟩
  · have := h1.1 i t; rwa [Matrix.sub_apply] at this
  · have := h1.2 i t; rwa [Matrix.sub_apply] at this

theorem box_stable (D : Ms x) (n : ℕ) (m : ℕ) (d : ℤ) (g : x.G n)
    (hg : g.val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m) (j : x.G n) (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) (m + m + d.natAbs)) :
    (j * g).val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m ∧ ‖(j * g).val.det‖ = ‖g.val.det‖ := by
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have hr : r = (SymplecticTransfer.qv x.v)⁻¹ := norm_ϖ D
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact (inv_lt_one_of_one_lt₀ hq).le
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1 h
  obtain ⟨hjc, -, hji, -, hjd⟩ := principalCongruenceSubgroup_entry_bounds D hj
  set M : ℕ := m + m + d.natAbs
  have a1 := le_abs_self d
  have a2 := neg_abs_le d
  have hMd : (d : ℤ) ≤ M := by push_cast [M]; omega
  have hMA : d - (m : ℤ) ≤ M := by push_cast [M]; omega
  have hMm : (m : ℤ) ≤ M := by push_cast [M]; omega
  have hMAm : (m : ℤ) ≤ M + (d - m) := by push_cast [M]; omega
  have hgt : ∀ t l : Fin n, t.val ≠ 0 → ‖g.val t l‖ ≤ 1 := fun t l ht => by
    have h3 := (hg t l).2.2 ht
    have e : g.val t l = (g.val t l - (1 : Matrix (Fin n) (Fin n) x.K) t l) + (1 : Matrix (Fin n) (Fin n) x.K) t l := by
      ring
    rw [e]
    refine nonarchimedean_norm_add_le _ _ 1 (h3.trans ((mono 0 m (by omega)).trans_eq (zpow_zero r))) ?_
    rw [one_apply]; split_ifs <;> simp
  have hg0 : ∀ t l : Fin n, t.val = 0 → ‖g.val t l‖ ≤ r ^ (d - m) := fun t l ht => by
    by_cases hl : l.val = 0
    · exact (hg t l).1 ht hl
    · exact ((hg t l).2.1 ht hl).trans (mono _ _ (by omega))
  have hjo : ∀ i t : Fin n, i ≠ t → ‖j.val i t‖ ≤ r ^ (M : ℤ) := fun i t h => by
    have := hjc i t; rwa [one_apply_ne h, sub_zero] at this
  refine ⟨fun i l => ⟨fun hi hl => ?_, fun hi hl => ?_, fun hi => ?_⟩, ?_⟩
  · rw [Units.val_mul, mul_apply]
    refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun t => ?_
    rw [norm_mul]
    by_cases ht : t.val = 0
    · have e : i = t := Fin.ext (by omega)
      subst e
      exact (mul_le_of_le_one_left (norm_nonneg _) (hji _ _)).trans (hg0 _ _ ht)
    · have e : i ≠ t := fun e => ht (e ▸ hi)
      calc ‖j.val i t‖ * ‖g.val t l‖ ≤ r ^ (M : ℤ) * 1 :=
            mul_le_mul (hjo i t e) (hgt t l ht) (norm_nonneg _) (zpow_pos hr0 _).le
        _ ≤ r ^ (d - m) := by rw [mul_one]; exact mono _ _ hMA
  · rw [Units.val_mul, mul_apply]
    refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun t => ?_
    rw [norm_mul]
    by_cases ht : t.val = 0
    · have e : i = t := Fin.ext (by omega)
      subst e
      exact (mul_le_of_le_one_left (norm_nonneg _) (hji _ _)).trans ((hg i l).2.1 ht hl)
    · have e : i ≠ t := fun e => ht (e ▸ hi)
      calc ‖j.val i t‖ * ‖g.val t l‖ ≤ r ^ (M : ℤ) * 1 :=
            mul_le_mul (hjo i t e) (hgt t l ht) (norm_nonneg _) (zpow_pos hr0 _).le
        _ ≤ r ^ d := by rw [mul_one]; exact mono _ _ hMd
  · have e : (j * g).val i l - (1 : Matrix (Fin n) (Fin n) x.K) i l =
        ((j.val - 1) * g.val) i l + (g.val i l - (1 : Matrix (Fin n) (Fin n) x.K) i l) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Units.val_mul]; ring
    rw [e]
    refine nonarchimedean_norm_add_le _ _ _ ?_ ((hg i l).2.2 hi)
    rw [mul_apply]
    refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun t => ?_
    rw [norm_mul, Matrix.sub_apply]
    by_cases ht : t.val = 0
    · calc ‖j.val i t - (1 : Matrix (Fin n) (Fin n) x.K) i t‖ * ‖g.val t l‖ ≤ r ^ (M : ℤ) * r ^ (d - m) :=
            mul_le_mul (hjc i t) (hg0 t l ht) (norm_nonneg _) (zpow_pos hr0 _).le
        _ ≤ r ^ (m : ℤ) := by rw [← zpow_add₀ hr0.ne']; exact mono _ _ hMAm
    · calc ‖j.val i t - (1 : Matrix (Fin n) (Fin n) x.K) i t‖ * ‖g.val t l‖ ≤ r ^ (M : ℤ) * 1 :=
            mul_le_mul (hjc i t) (hgt t l ht) (norm_nonneg _) (zpow_pos hr0 _).le
        _ ≤ r ^ (m : ℤ) := by rw [mul_one]; exact mono _ _ hMm
  · rw [Units.val_mul, det_mul, norm_mul, hjd, one_mul]


def uR (n : ℕ) (c : Fin n → x.K) : Matrix (Fin n) (Fin n) x.K :=
  of fun i l => if i = l then 1 else if i.val = 0 then c l else 0

theorem blockTriangular_uR (n : ℕ) (c : Fin n → x.K) : (uR n c).BlockTriangular id := by
  intro i l h
  simp only [id] at h
  have hl := Fin.lt_def.1 h
  simp only [uR, of_apply]
  rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), if_neg (by omega)]

theorem det_uR_ne_zero (n : ℕ) (c : Fin n → x.K) : (uR n c).det ≠ 0 := by
  rw [det_of_isUpperTriangular (blockTriangular_uR n c)]; simp [uR]

theorem box_eval (D : Ms x) {n : ℕ} (σ : Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (m : ℕ) (d : ℤ)
    (h2 : 2 ≤ n) (hm1 : 1 ≤ m) (hΛ : IsWhittakerFunctional₄ σ D.ψ Λ) (ha : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → σ.π (dgG n u) a = a)
    (hJ : ∀ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m, σ.π g a = a) (htriv : ∀ y : x.K, ‖y‖ ≤ ‖(D.ϖ : x.K)‖ ^ d → D.ψ y = 1)
    (g : x.G n) (hg : g.val ∈ Box n ‖(D.ϖ : x.K)‖ (d - m) d m) :
    (∃ k : ℤ, ‖g.val.det‖ = ‖(D.ϖ : x.K)‖ ^ k) ∧
    ∀ k : ℤ, ‖g.val.det‖ = ‖(D.ϖ : x.K)‖ ^ k → Λ (σ.π g a) = Λ (σ.π (dgG n (D.ϖ ^ k)) a) := by
  set r := ‖(D.ϖ : x.K)‖ with hrdef
  have hr : r = (SymplecticTransfer.qv x.v)⁻¹ := norm_ϖ D
  have hq : 1 < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact (inv_lt_one_of_one_lt₀ hq).le
  have mono : ∀ a b : ℤ, a ≤ b → r ^ b ≤ r ^ a := fun a b h => zpow_le_zpow_right_of_le_one₀ hr0 hr1 h
  have hdet0 : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hdet0
    exact ⟨-k, by rw [hk, hr, _root_.inv_zpow', neg_neg]⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set Pm : Matrix (Fin n) (Fin n) x.K := of fun i j => if i.val = 0 then (1 : Matrix (Fin n) (Fin n) x.K) i j else g.val i j
  have hPc : SymplecticTransfer.Cong x.v m Pm := fun i j => by
    rw [Matrix.sub_apply]
    simp only [Pm, of_apply]
    split_ifs with hi
    · simp <;> positivity
    · have := (hg i j).2.2 hi; rw [hr, zpow_natCast] at this; exact this
  obtain ⟨P, hP, hPv⟩ := SymplecticTransfer.Cong.exists_gl (by omega : 0 < m) hPc
  obtain ⟨-, hPi, -, hPi1, hPd⟩ := principalCongruenceSubgroup_entry_bounds D hP
  set c : Fin n → x.K := (fun t => g.val i0 t) ᵥ* (P⁻¹).val with hc
  set Qm : Matrix (Fin n) (Fin n) x.K := of fun i l => if i.val = 0 then c l else (1 : Matrix (Fin n) (Fin n) x.K) i l
  have hgQ : g.val = Qm * P.val := by
    refine Matrix.ext fun i l => ?_
    rw [mul_apply]
    by_cases hi : i.val = 0
    · have e : i = i0 := Fin.ext hi
      subst e
      simp only [Qm, of_apply, if_pos hi]
      have key : c ᵥ* P.val = fun t => g.val i0 t := by
        rw [hc, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
      exact (congrFun key l).symm
    · simp only [Qm, of_apply, if_neg hi]
      rw [← mul_apply, Matrix.one_mul, hPv]
      simp [Pm, hi]
  set Dm : Matrix (Fin n) (Fin n) x.K := diagonal fun i => if i.val = 0 then c i0 else 1
  have hQ : Qm = uR n c * Dm := by
    ext i l
    simp only [Qm, Dm, uR, of_apply, mul_diagonal]
    by_cases e : i = l
    · subst e
      by_cases hi : i.val = 0
      · have : i = i0 := Fin.ext hi
        subst this; simp [hi]
      · simp [hi]
    · by_cases hi : i.val = 0
      · have hl : l.val ≠ 0 := fun h => e (Fin.ext (by omega))
        simp [e, hi, hl]
      · simp [e, hi, one_apply_ne e]
  have hdetQ : g.val.det = c i0 * P.val.det := by
    rw [hgQ, det_mul, hQ, det_mul, det_of_isUpperTriangular (blockTriangular_uR n c), det_diagonal]
    simp only [uR, of_apply, if_true, Finset.prod_const_one, one_mul]
    rw [Finset.prod_eq_single i0 (fun b _ hb => if_neg (fun h => hb (Fin.ext h))) (by simp)]
    simp [i0]
  have hc0 : c i0 ≠ 0 := fun h => hdet0 (by rw [hdetQ, h, zero_mul])
  set c0 : x.Kˣ := Units.mk0 (c i0) hc0
  have hgd : g = GeneralLinearGroup.mkOfDetNeZero (uR n c) (det_uR_ne_zero n c) * dgG n c0 * P := by
    ext : 1
    rw [Units.val_mul, Units.val_mul, hgQ, hQ]
    rfl
  have hsd : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then uR n c i j else 0) = c i1 := by
    have e : ∀ i j : Fin n, (if i.val + 1 = j.val then uR n c i j else 0) =
        if i = i0 then (if j = i1 then c i1 else 0) else 0 := by
      intro i j
      by_cases h1 : i.val = 0 <;> by_cases h2 : j.val = 1
      · have hi : i = i0 := Fin.ext h1
        have hj : j = i1 := Fin.ext h2
        subst hi hj
        simp [uR, i0, i1]
      · have hi : i = i0 := Fin.ext h1
        rw [if_neg (by omega), if_pos hi, if_neg (fun e => h2 (by rw [e]))]
      · have hi : i ≠ i0 := fun e => h1 (by rw [e])
        rw [if_neg hi]
        by_cases h : i.val + 1 = j.val
        · rw [if_pos h]; simp only [uR, of_apply]
          rw [if_neg (fun e : i = j => by rw [e] at h; omega), if_neg h1]
        · rw [if_neg h]
      · have hi : i ≠ i0 := fun e => h1 (by rw [e])
        rw [if_neg hi]
        by_cases h : i.val + 1 = j.val
        · rw [if_pos h]; simp only [uR, of_apply]
          rw [if_neg (fun e : i = j => by rw [e] at h; omega), if_neg h1]
        · rw [if_neg h]
    simp [e]
  have hsd2 : (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then
      (GeneralLinearGroup.mkOfDetNeZero (uR n c) (det_uR_ne_zero n c)).val i j else 0) = c i1 := by
    simp only [GeneralLinearGroup.val_mkOfDetNeZero]; exact hsd
  have hc1 : ‖c i1‖ ≤ r ^ d := by
    rw [hc, vecMul]
    refine nonarchimedean_norm_sum_le _ _ (zpow_pos hr0 _).le fun t => ?_
    rw [norm_mul]
    by_cases ht : t.val = 0
    · have e : t = i0 := Fin.ext ht
      subst e
      have h1 := (hg i0 i0).1 rfl rfl
      have h3 := hPi i0 i1
      rw [one_apply_ne (by simp [Fin.ext_iff, i0, i1]), sub_zero] at h3
      calc ‖g.val i0 i0‖ * ‖(P⁻¹).val i0 i1‖ ≤ r ^ (d - m) * r ^ (m : ℤ) :=
            mul_le_mul h1 h3 (norm_nonneg _) (zpow_pos hr0 _).le
        _ = r ^ d := by rw [← zpow_add₀ hr0.ne']; ring_nf
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hPi1 t i1)).trans ((hg i0 t).2.1 rfl ht)
  have hpsi := htriv _ hc1
  set u : x.Kˣ := c0 * (D.ϖ ^ k)⁻¹ with hu
  have hun : ‖(u : x.K)‖ = 1 := by
    have h1 : ‖(c0 : x.K)‖ = r ^ k := by
      rw [← hk, hdetQ, norm_mul, hPd, mul_one]; rfl
    rw [hu, Units.val_mul, norm_mul, h1, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow,
      mul_inv_cancel₀ (zpow_pos hr0 _).ne']
  have hc0u : c0 = D.ϖ ^ k * u := by rw [hu, mul_left_comm, mul_inv_cancel, mul_one]
  rw [hgd, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hJ P hP,
    hΛ _ (blockTriangular_uR n c) (fun i => by simp [uR]), hsd2, hpsi, Circle.coe_one, one_mul, hc0u, ← firstDiagonalHom_apply, map_mul,
    map_mul, Module.End.mul_apply]
  simp only [firstDiagonalHom_apply]
  rw [ha u hun]

theorem boxEvaluation_holds : BoxDecomposition := by
  intro x n σ D Λ a m d h2 hm1 hΛ ha hJ htriv g hg
  obtain ⟨h1, h2'⟩ := box_eval D σ Λ a m d h2 hm1 hΛ ha hJ htriv g hg
  exact ⟨h1, h2', fun j hj => box_stable D n m d g hg j hj⟩

end ArtinGaloisProofs.GodementJacquetBox
