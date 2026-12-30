import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.BorelCongruence
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ}

def Flag (M : ℕ) (a0 : ℕ) (j : Fin n → Fin n) (k : GL (Fin n) x.K) : Prop :=
  Set.InjOn j {a | a0 ≤ a.val} ∧
    ∀ a : Fin n, a0 ≤ a.val → ∀ c, Valued.v (k.val a c - if c = j a then 1 else 0) ≤ ee M

theorem flag_step {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} (hm : Function.Injective m) {e : Fin n → x.Kˣ}
    (he : ∀ i, Valued.v (e i : x.K) = ee (m i)) {k u1 u β : GL (Fin n) x.K} (hk : k ∈ PrincipalCongruenceSubgroup₈ 0) (hu1 : u1 ∈ PrincipalCongruenceSubgroup₈ M)
    (hu : u ∈ PrincipalCongruenceSubgroup₈ M) (hβ : β ∈ BorelSubgroup₂) (heq : k * u1 * dg e = β * k * u) {a0 : Fin n} {j : Fin n → Fin n}
    (hj : Flag M (a0.val + 1) j k) :
    ∃ E ∈ BorelSubgroup₂, E ∈ PrincipalCongruenceSubgroup₈ 0 ∧ ∃ j', Flag M a0.val j' (E * k) := by
  have hMi : ee (M : ℤ) < 1 := ee_lt_one_of_pos (by omega)
  have hint : ∀ a b, Valued.v (k.val a b) ≤ 1 := fun a b => ((mem_K0.1 hk).1 a b).trans valuationPower_zero.le
  have hlt : ∀ {a : Fin n}, a0 < a → a0.val + 1 ≤ a.val := fun {a} h => by
    have : a0.val < a.val := h; omega
  have hinj : ∀ {a a' : Fin n}, a0 < a → a0 < a' → j a = j a' → a = a' := fun h h' => hj.1 (hlt h) (hlt h')
  let A : Matrix (Fin n) (Fin n) x.K := fun a b =>
    if a = b then 1 else if a = a0 ∧ a0 < b then -k.val a0 (j b) else 0
  have hAu : A.BlockTriangular id := fun a b (h : b < a) => by
    simp only [A]; rw [if_neg (ne_of_gt h), if_neg]
    rintro ⟨rfl, h'⟩; exact lt_asymm h h'
  have hAd : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hAu]; simp [A]
  let E1 : GL (Fin n) x.K := Matrix.GeneralLinearGroup.mkOfDetNeZero A (by rw [hAd]; exact one_ne_zero)
  have hE1v : E1.val = A := rfl
  have hE1B : E1 ∈ BorelSubgroup₂ := by rw [mem_Bor, hE1v]; exact hAu
  have hE1K : E1 ∈ PrincipalCongruenceSubgroup₈ 0 := by
    refine K0_of (fun a b => ?_) (by rw [hE1v, hAd, map_one])
    rw [hE1v]; simp only [A]; split_ifs
    · simp
    · rw [Valuation.map_neg]; exact hint _ _
    · simp
  set k1 := E1 * k with hk1
  have hk1K : k1 ∈ PrincipalCongruenceSubgroup₈ 0 := mul_mem hE1K hk
  have hint1 : ∀ a b, Valued.v (k1.val a b) ≤ 1 := fun a b => ((mem_K0.1 hk1K).1 a b).trans valuationPower_zero.le
  have hrow : ∀ a c, a ≠ a0 → k1.val a c = k.val a c := fun a c ha => by
    rw [hk1, Units.val_mul, hE1v, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [A]
    · intro b _ hb; simp [A, hb.symm, ha]
    · simp
  have h0 : ∀ c, k1.val a0 c = k.val a0 c - ∑ a ∈ Finset.Ioi a0, k.val a0 (j a) * k.val a c := fun c => by
    rw [hk1, Units.val_mul, hE1v, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have h1 : A a0 a0 = 1 := by simp [A]
    rw [h1, one_mul, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset (s₁ := Finset.Ioi a0)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_Ioi.1 hb
      simp [A, ne_of_lt hb', hb']
    · intro b hb; exact Finset.mem_erase.2 ⟨ne_of_gt (Finset.mem_Ioi.1 hb), Finset.mem_univ _⟩
    · intro b hb hb'
      simp only [Finset.mem_Ioi] at hb'
      simp [A, (Finset.mem_erase.1 hb).1.symm, hb']
  have hJ : ∀ a, a0 < a → Valued.v (k1.val a0 (j a)) ≤ ee M := fun a ha => by
    rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.2 ha), ← sub_sub]
    refine Valuation.map_sub_le _ ?_ (Valuation.map_sum_le _ fun b hb => ?_)
    · have := hj.2 a (hlt ha) (j a)
      rw [if_pos rfl] at this
      rw [show k.val a0 (j a) - k.val a0 (j a) * k.val a (j a) = -(k.val a0 (j a) * (k.val a (j a) - 1)) by ring,
        Valuation.map_neg, map_mul]
      exact (mul_le_mul' (hint _ _) this).trans (one_mul _).le
    · obtain ⟨hba, hb'⟩ := Finset.mem_erase.1 hb
      have := hj.2 b (hlt (Finset.mem_Ioi.1 hb')) (j a)
      rw [if_neg (fun h => hba (hinj (Finset.mem_Ioi.1 hb') ha h.symm)), sub_zero] at this
      rw [map_mul]; exact (mul_le_mul' (hint _ _) this).trans (one_mul _).le
  have hj1 : ∀ a, a0 < a → ∀ c, Valued.v (k1.val a c - if c = j a then 1 else 0) ≤ ee M := fun a ha c => by
    rw [hrow a c (ne_of_gt ha)]; exact hj.2 a (hlt ha) c
  have heq1 : k1 * u1 * dg e = (E1 * β * E1⁻¹) * k1 * u := by
    rw [hk1, show E1 * k * u1 * dg e = E1 * (k * u1 * dg e) by group, heq]; group
  set γ := E1 * β * E1⁻¹
  have hγ : γ ∈ BorelSubgroup₂ := mul_mem (mul_mem hE1B hβ) (inv_mem hE1B)
  obtain ⟨c0, hc0⟩ : ∃ c, Valued.v (k1.val a0 c) = 1 := by
    by_contra hne
    push Not at hne
    have h1 : ∀ c, Valued.v (k1.val a0 c) ≤ ee 1 := fun c => by
      have h2 : Valued.v (k1.val a0 c) < 1 := lt_of_le_of_ne (hint1 a0 c) (hne c)
      by_cases hz : Valued.v (k1.val a0 c) = 0
      · rw [hz]; exact zero_le'
      · rw [← WithZero.exp_log hz] at h2 ⊢
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
        rw [WithZero.exp_le_exp]; omega
    have h3 : Valued.v k1.val.det ≤ ee 1 := by
      rw [Matrix.det_apply]
      refine Valuation.map_sum_le _ fun s _ => ?_
      have h4 : Valued.v (∏ i, k1.val (s i) i) ≤ ee 1 := by
        rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (s.symm a0)), Equiv.apply_symm_apply]
        exact (mul_le_mul' (h1 _) (Finset.prod_le_one' fun i _ => hint1 _ _)).trans (mul_one _).le
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs <;>
        simpa only [hs, one_smul, Units.neg_smul, Valuation.map_neg] using h4
    rw [v_det_K0 hk1K] at h3
    exact absurd h3 (not_le.2 (ee_lt_one_of_pos one_pos))
  let S := {a : Fin n // a0 ≤ a}
  let z : S := ⟨a0, le_rfl⟩
  let φ : Fin n → S → Fin n := fun c a => if a.1 = a0 then c else j a.1
  let D : Fin n → Matrix (Fin n) (Fin n) x.K → x.K := fun c X => (X.submatrix (fun a : S => a.1) (φ c)).det
  have hDdg : ∀ c (X : GL (Fin n) x.K), D c (X * dg e).val = D c X.val * ∏ a : S, (e (φ c a) : x.K) := fun c X => by
    simp only [D]
    rw [show (X * dg e).val.submatrix (fun a : S => a.1) (φ c) =
      X.val.submatrix (fun a : S => a.1) (φ c) * Matrix.diagonal fun a : S => (e (φ c a) : x.K) from ?_,
      Matrix.det_mul, Matrix.det_diagonal]
    ext a b
    simp [diagonalGL_val₆, Matrix.mul_diagonal]
  have hDγ : ∀ c (X : GL (Fin n) x.K), D c (γ * X).val = (γ.val.submatrix (fun a : S => a.1) (fun a : S => a.1)).det *
      D c X.val := fun c X => by
    simp only [D]
    rw [← Matrix.det_mul]
    congr 1
    refine Matrix.ext fun a b => ?_
    rw [Matrix.submatrix_apply, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun l => a0 ≤ l))]
    · exact Finset.sum_subtype (p := fun l => a0 ≤ l) (Finset.univ.filter fun l => a0 ≤ l) (by simp)
        (fun l => γ.val a.1 l * X.val l (φ c b))
    · intro l _ hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
      rw [BorelSubgroup₂.zero hγ (lt_of_lt_of_le hl a.2), zero_mul]
  have hDk : ∀ c, (∀ a, a0 < a → c ≠ j a) → ∀ X : GL (Fin n) x.K, X ∈ PrincipalCongruenceSubgroup₈ M →
      Valued.v (D c (k1 * X).val - k1.val a0 c) ≤ ee M := fun c hc X hX => by
    let T : Matrix S S x.K := fun a b => if a.1 = a0 then k1.val a0 (φ c b) else if a = b then 1 else 0
    have hT : T.det = k1.val a0 c := by
      rw [Matrix.det_of_isUpperTriangular (fun a b (h : b < a) => ?_), Finset.prod_eq_single z]
      · simp [T, φ, z]
      · intro b _ hb
        have : b.1 ≠ a0 := fun h => hb (Subtype.ext h)
        simp [T, this]
      · simp
      · have h' : b.1 < a.1 := h
        have : a.1 ≠ a0 := ne_of_gt (lt_of_le_of_lt b.2 h')
        simp [T, this, ne_of_gt h]
    rw [← hT]
    refine v_det_congr (fun a b => ?_) (fun a b => ?_) (fun a b => ?_)
    · exact ((mem_K0.1 (mul_mem hk1K (principalCongruenceSubgroup_le_zero M hX))).1 _ _).trans valuationPower_zero.le
    · simp only [T]; split_ifs
      · exact hint1 _ _
      · simp
      · simp
    · have e1 : (k1 * X).val a.1 (φ c b) = k1.val a.1 (φ c b) + (k1.val * (X.val - 1)) a.1 (φ c b) := by
        rw [mul_sub, mul_one, Units.val_mul, Matrix.sub_apply, add_sub_cancel]
      have e2 := (mem_K0.1 hk1K).1.int_mul hX.2.2 a.1 (φ c b)
      rw [Matrix.submatrix_apply, e1, add_sub_right_comm]
      refine Valuation.map_add_le _ ?_ e2
      by_cases ha : a.1 = a0
      · simp [T, ha]
      · have ha' : a0 < a.1 := lt_of_le_of_ne a.2 (Ne.symm ha)
        have := hj1 a.1 ha' (φ c b)
        simp only [T, if_neg ha]
        convert this using 4
        refine ⟨fun h => by subst h; simp [φ, ha], fun h => ?_⟩
        by_cases hb : b.1 = a0
        · simp only [φ, if_pos hb] at h; exact absurd h (hc _ ha')
        · simp only [φ, if_neg hb] at h
          exact Subtype.ext (hinj (lt_of_le_of_ne b.2 (Ne.symm hb)) ha' h).symm
  have huniq : ∀ c, c ≠ c0 → Valued.v (k1.val a0 c) ≤ ee M := by
    have hcJ : ∀ c, ¬ Valued.v (k1.val a0 c) ≤ ee M → ∀ a, a0 < a → c ≠ j a := fun c hc a ha h => hc (h ▸ hJ a ha)
    have hval : ∀ c, ¬ Valued.v (k1.val a0 c) ≤ ee M →
        Valued.v (e c : x.K) * (∏ a ∈ Finset.univ.erase z, Valued.v (e (j a.1) : x.K)) =
          Valued.v (γ.val.submatrix (fun a : S => a.1) (fun a : S => a.1)).det := by
      intro c hc
      have h1 : D c (k1 * u1 * dg e).val = D c (γ * (k1 * u)).val := by rw [heq1, mul_assoc γ]
      rw [hDdg, hDγ] at h1
      have hv : ∀ X : GL (Fin n) x.K, X ∈ PrincipalCongruenceSubgroup₈ M → Valued.v (D c (k1 * X).val) = Valued.v (k1.val a0 c) := fun X hX =>
        Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt (hDk c (hcJ c hc) X hX) (not_le.1 hc))
      have h2 := congrArg Valued.v h1
      rw [map_mul, map_mul, hv u1 hu1, hv u hu, mul_comm (Valued.v (γ.val.submatrix _ _).det)] at h2
      have h3 := mul_left_cancel₀ (fun h => hc (by rw [h]; exact zero_le')) h2
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z)] at h3
      rw [← h3]
      congr 1
      · simp [φ, z]
      · refine Finset.prod_congr rfl fun a ha => ?_
        have : a.1 ≠ a0 := fun h => (Finset.mem_erase.1 ha).1 (Subtype.ext h)
        simp [φ, this]
    intro c hc
    by_contra h
    have h1 := (hval c h).trans (hval c0 (by rw [hc0]; exact not_le.2 hMi)).symm
    rw [he, he] at h1
    have h2 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun a _ => by rw [he]; exact WithZero.exp_ne_zero) h1
    exact hc (hm (by simpa [ee] using h2))
  have hne : k1.val a0 c0 ≠ 0 := fun h => by rw [h, map_zero] at hc0; exact zero_ne_one hc0
  let d : Fin n → x.Kˣ := Function.update 1 a0 (Units.mk0 _ hne)⁻¹
  have hdv : ∀ a, Valued.v (d a : x.K) = 1 := fun a => by
    by_cases h : a = a0
    · subst h; simp [d, hc0]
    · simp [d, h]
  have hdK : dg d ∈ PrincipalCongruenceSubgroup₈ 0 := by
    refine K0_of (fun a b => ?_) (by rw [diagonalGL_val₆, Matrix.det_diagonal, map_prod]; simp [hdv])
    rw [diagonalGL_val₆, Matrix.diagonal_apply]; split_ifs <;> simp [hdv]
  refine ⟨dg d * E1, mul_mem (dg_mem_Bor d) hE1B, mul_mem hdK hE1K, Function.update j a0 c0, ?_, ?_⟩
  · have hnJ : ∀ a, a0 < a → j a ≠ c0 := fun a ha h => by
      have := hJ a ha; rw [h, hc0] at this; exact absurd this (not_le.2 hMi)
    intro a (ha : a0 ≤ a) b (hb : a0 ≤ b) h
    rcases eq_or_lt_of_le ha with ha' | ha' <;> rcases eq_or_lt_of_le hb with hb' | hb'
    · exact ha'.symm.trans hb'
    · subst ha'; simp [ne_of_gt hb'] at h; exact absurd h.symm (hnJ b hb')
    · subst hb'; simp [ne_of_gt ha'] at h; exact absurd h (hnJ a ha')
    · simp [ne_of_gt ha', ne_of_gt hb'] at h; exact hinj ha' hb' h
  · intro a (ha : a0 ≤ a) c
    rw [mul_assoc, Units.val_mul, diagonalGL_val₆, Matrix.diagonal_mul, ← hk1]
    rcases eq_or_lt_of_le ha with ha' | ha'
    · subst ha'
      by_cases hc : c = c0
      · subst hc; simp [d, hne]
      · simp only [d, Function.update_self, if_neg hc, sub_zero, map_mul]
        rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_mk0, hc0, inv_one, one_mul]
        exact huniq c hc
    · simpa [d, ne_of_gt ha'] using hj1 a ha' c

theorem flag {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} (hm : Function.Injective m) {e : Fin n → x.Kˣ}
    (he : ∀ i, Valued.v (e i : x.K) = ee (m i)) {k u1 u β : GL (Fin n) x.K} (hk : k ∈ PrincipalCongruenceSubgroup₈ 0) (hu1 : u1 ∈ PrincipalCongruenceSubgroup₈ M)
    (hu : u ∈ PrincipalCongruenceSubgroup₈ M) (hβ : β ∈ BorelSubgroup₂) (heq : k * u1 * dg e = β * k * u) :
    ∃ w : Equiv.Perm (Fin n), ∃ b ∈ BorelSubgroup₂, ∃ v ∈ PrincipalCongruenceSubgroup₈ M, k = b * PermutationMatrix₃ w * v := by
  have main : ∀ i : ℕ, i ≤ n → ∃ E ∈ BorelSubgroup₂, E ∈ PrincipalCongruenceSubgroup₈ 0 ∧ ∃ j, Flag M (n - i) j (E * k) := by
    intro i
    induction i with
    | zero =>
      exact fun _ => ⟨1, one_mem _, one_mem _, id, Function.injective_id.injOn, fun a ha => absurd a.2 (by omega)⟩
    | succ i ih =>
      intro hi
      obtain ⟨E, hEB, hEK, j, hj⟩ := ih (by omega)
      have hj' : Flag M ((⟨n - (i + 1), by omega⟩ : Fin n).val + 1) j (E * k) := by
        rwa [show n - (i + 1) + 1 = n - i by omega]
      obtain ⟨E', hB', hK', j', hf⟩ := flag_step hM hm he (mul_mem hEK hk) hu1 hu
        (mul_mem (mul_mem hEB hβ) (inv_mem hEB))
        (show E * k * u1 * dg e = E * β * E⁻¹ * (E * k) * u by
          rw [show E * k * u1 * dg e = E * (k * u1 * dg e) by group, heq]; group) hj'
      exact ⟨E' * E, mul_mem hB' hEB, mul_mem hK' hEK, j', by rwa [mul_assoc]⟩
  obtain ⟨E, hEB, hEK, j, hj1, hj2⟩ := main n le_rfl
  have hjb : Function.Bijective j := Finite.injective_iff_bijective.1 fun a b h =>
    hj1 (show n - n ≤ a.val by omega) (show n - n ≤ b.val by omega) h
  let w : Equiv.Perm (Fin n) := (Equiv.ofBijective j hjb).symm
  refine ⟨w, E⁻¹, inv_mem hEB, (PermutationMatrix₃ w)⁻¹ * (E * k), ?_, by group⟩
  have hK : (PermutationMatrix₃ w)⁻¹ * (E * k) ∈ PrincipalCongruenceSubgroup₈ 0 := mul_mem (inv_mem (Pm_mem_Kc_zero w)) (mul_mem hEK hk)
  refine ⟨(mem_K0.1 hK).1, (mem_K0.1 hK).2, fun a c => ?_⟩
  rw [Matrix.sub_apply, Pm_inv_mul_apply₂, Matrix.one_apply]
  have := hj2 (w a) (by omega) c
  rw [show j (w a) = a from (Equiv.ofBijective j hjb).apply_symm_apply a] at this
  simpa only [eq_comm (a := a) (b := c)] using this

end ArtinGaloisProofs.loctrin
