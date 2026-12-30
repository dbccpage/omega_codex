import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Triangularization
noncomputable section
open Classical Matrix Finset
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
private def ex {R : Type} [CommRing R] {h : ℕ} (P : Matrix (Fin h) (Fin h) R) (a : R) (u w : ℕ) : R :=
  if hh : u < h ∧ w < h then P ⟨u, hh.1⟩ ⟨w, hh.2⟩ else if u = w then a else 0
private def lop {R : Type} [CommRing R] {h : ℕ} (P : Matrix (Fin h) (Fin h) R) (a : R) (Φ : ℕ → ℕ → R) (u w : ℕ) : R :=
  if hu : u < h then ∑ k : Fin h, P ⟨u, hu⟩ k * Φ k w else a * Φ u w
private theorem ex_mul {R : Type} [CommRing R] {h h' : ℕ} (P : Matrix (Fin h) (Fin h) R) (a : R) (Φ : ℕ → ℕ → R) (hh : h ≤ h') :
    cut (ex P a) h' * cut Φ h' = cut (lop P a Φ) h' := by
  ext u w
  simp only [cut, Matrix.mul_apply, Matrix.of_apply, lop]
  split_ifs with hu
  · symm
    refine Finset.sum_of_injOn (Fin.castLE hh) (Fin.castLE_injective hh).injOn (by simp) (fun k _ hk => ?_) (fun k _ => ?_)
    · have : ¬ (k : ℕ) < h := fun h0 => hk ⟨⟨k, h0⟩, by simp, rfl⟩
      rw [ex, dif_neg (by omega), if_neg (by omega), zero_mul]
    · rw [ex, dif_pos ⟨hu, k.2⟩]; rfl
  · rw [Finset.sum_eq_single u (fun k _ hk => ?_) (by simp)]
    · rw [ex, dif_neg (by omega), if_pos rfl]
    · rw [ex, dif_neg (by omega), if_neg (fun e => hk (Fin.ext e.symm)), zero_mul]
private theorem mul_ex {R : Type} [CommRing R] {h h' : ℕ} (P : Matrix (Fin h) (Fin h) R) (a : R) (Φ : ℕ → ℕ → R) (hh : h ≤ h') :
    cut Φ h' * cut (ex P a) h' = cut (fun u w => lop Pᵀ a (fun i j => Φ j i) w u) h' := by
  have := congrArg Matrix.transpose (ex_mul Pᵀ a (fun i j => Φ j i) hh)
  rw [Matrix.transpose_mul] at this
  refine Eq.trans (congrArg (cut Φ h' * ·) ?_) this
  ext u w
  simp only [cut, Matrix.transpose_apply, Matrix.of_apply, ex]
  by_cases h1 : (u : ℕ) < h ∧ (w : ℕ) < h
  · rw [dif_pos h1, dif_pos h1.symm]
  · rw [dif_neg h1, dif_neg (fun e => h1 e.symm)]; simp [eq_comm]
private theorem ex_self {R : Type} [CommRing R] {h : ℕ} (P : Matrix (Fin h) (Fin h) R) (a : R) : cut (ex P a) h = P := by
  ext u w; simp [cut, ex]
private theorem dvd_leftBlockMul_of_dvd_column {R : Type} [CommRing R] {h : ℕ} (P : Matrix (Fin h) (Fin h) R) (a b : R) (Φ : ℕ → ℕ → R) (u w : ℕ)
    (H : ∀ k, b ∣ Φ k w) : b ∣ lop P a Φ u w := by
  unfold lop
  split_ifs
  · exact Finset.dvd_sum fun k _ => (H k).mul_left _
  · exact (H u).mul_left _
private theorem dvd_leftBlockMul_of_le_row {R : Type} [CommRing R] {h : ℕ} (P : Matrix (Fin h) (Fin h) R) (a b : R) (Φ : ℕ → ℕ → R) (u w : ℕ)
    (hu : h ≤ u) (H : b ∣ Φ u w) : b ∣ lop P a Φ u w := by
  rw [lop, dif_neg (by omega)]; exact H.mul_left _
private theorem ex_ex {R : Type} [CommRing R] {h h' : ℕ} (P Q : Matrix (Fin h) (Fin h) R) (a : R) (hh : h ≤ h') (H : P * Q = a • 1) :
    cut (ex P 1) h' * cut (ex Q a) h' = a • 1 := by
  rw [ex_mul _ _ _ hh]
  ext u w
  simp only [cut, Matrix.of_apply, lop, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff]
  by_cases hu : (u : ℕ) < h
  · rw [dif_pos hu]
    by_cases hw : (w : ℕ) < h
    · have := congrFun (congrFun H ⟨u, hu⟩) ⟨w, hw⟩
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => by rw [ex, dif_pos ⟨k.2, hw⟩]
    · rw [if_neg (by omega), mul_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [ex, dif_neg (by omega), if_neg (by omega), mul_zero]
  · rw [dif_neg hu, ex, dif_neg (by omega)]; simp
theorem pow_dvd_norm_sub_sum_slope_norms (hB : Blk) {R : Type} [CommRing R] [IsDomain R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (si : R ≃+* R)
    (Φ : ℕ → ℕ → R) (hπ : si π = π) (h0 : π ≠ 0) (hΦ : Dec π Φ) (h c D B : ℕ) (hD : D ≤ h) (P Q U : Matrix (Fin h) (Fin h) R) (sl : Fin h → ℕ)
    (hPQ : P * Q = π ^ c • 1) (ht : ∀ u, h ≤ u → ∀ w, π ^ (c + B + 1) ∣ Φ u w ∧ π ^ (c + B + 1) ∣ Φ w u)
    (hE : ∀ u w, (Q * cut Φ h * P.map si) u w = π ^ (c + sl u) * U u w)
    (hs : ∀ i : Fin h, (D ≤ i → sl i = B) ∧ ((i : ℕ) < D → sl i < B)) (h1 : ∀ i j, sl i ≠ sl j → π ∣ U i j)
    (hU : IsUnit (U.submatrix (Fin.castLE hD) (Fin.castLE hD))) :
    ∃ (N : ℕ) (d s : Fin N → ℕ) (W : (i : Fin N) → GL (Fin (d i)) R), ∀ n, 1 ≤ n → ∃ h₀, ∀ h', h₀ ≤ h' → ∀ (R' : Type) [CommRing R'] [IsDomain R'] (F : R →+* R'),
      F π ≠ 0 → (∀ x, F (si^[n] x) = F x) → F π ^ (B * n) ∣ nrm si F n (cut Φ h') - ∑ i, F π ^ (s i * n) * nrm si F n (W i).val := by
  let G : ℕ → ℕ → R := lop Q (π ^ c) fun u w => lop (P.map si)ᵀ 1 (fun i j => Φ j i) w u
  have hG : ∀ h', h ≤ h' → cut (ex Q (π ^ c)) h' * (cut Φ h' * cut (ex (P.map si) 1) h') = cut G h' := fun h' hh => by
    rw [mul_ex _ _ _ hh, ex_mul _ _ _ hh]
  have hGd : ∀ b u, h ≤ u → (∀ w, b ∣ Φ u w ∧ b ∣ Φ w u) → ∀ w, b ∣ G u w ∧ b ∣ G w u := fun b u hu H w =>
    ⟨dvd_leftBlockMul_of_le_row _ _ _ _ _ _ hu (dvd_leftBlockMul_of_dvd_column _ _ _ _ _ _ fun k => (H k).1), dvd_leftBlockMul_of_dvd_column _ _ _ _ _ _ fun k => dvd_leftBlockMul_of_le_row _ _ _ _ _ _ hu (H k).2⟩
  let sl' : ℕ → ℕ := fun u => if hu : u < h then sl ⟨u, hu⟩ else B
  have hsl : ∀ u : Fin h, sl' u = sl u := fun u => dif_pos u.2
  have hs' : ∀ u, (D ≤ u → sl' u = B) ∧ (u < D → sl' u < B) := fun u => by
    by_cases hu : u < h
    · rw [hsl ⟨u, hu⟩]; exact hs ⟨u, hu⟩
    · exact ⟨fun _ => dif_neg hu, by omega⟩
  have hle : ∀ u, sl' u ≤ B := fun u => by have := hs' u; omega
  have hGU : ∀ u w : Fin h, G u w = π ^ (c + sl' u) * U u w := fun u w => by
    have := hG h le_rfl
    rw [ex_self, ex_self, ← Matrix.mul_assoc] at this
    rw [hsl, ← hE, this]; rfl
  have hGt : ∀ u w, ¬ (u < h ∧ w < h) → π ^ (c + B + 1) ∣ G u w := fun u w H => by
    by_cases hu : h ≤ u
    · exact (hGd _ u hu (ht u hu) w).1
    · exact (hGd _ w (by omega) (ht w (by omega)) u).2
  have hdv : ∀ u w, ∃ y, G u w = π ^ (c + sl' u) * y := fun u w => by
    by_cases H : u < h ∧ w < h
    · exact ⟨_, hGU ⟨u, H.1⟩ ⟨w, H.2⟩⟩
    · exact (pow_dvd_pow π (by have := hle u; omega)).trans (hGt u w H)
  choose Ψ hΨ using hdv
  have hΨU : ∀ u w : Fin h, Ψ u w = U u w := fun u w => mul_left_cancel₀ (pow_ne_zero _ h0) ((hΨ u w).symm.trans (hGU u w))
  have hcan : ∀ k u w, π ^ (c + B + k) ∣ G u w → π ^ k ∣ Ψ u w := fun k u w H => by
    have := (pow_dvd_pow π (show c + sl' u + k ≤ c + B + k by have := hle u; omega)).trans H
    rwa [hΨ, pow_add _ _ k, mul_dvd_mul_iff_left (pow_ne_zero _ h0)] at this
  obtain ⟨N, d, s, W, hW⟩ := hB R π si Ψ sl' D B hπ (fun k => by
      obtain ⟨H, hH⟩ := hΦ (c + B + k)
      refine ⟨max H h, fun u hu w => ?_⟩
      have := hGd _ u ((le_max_right _ _).trans hu) (hH u ((le_max_left _ _).trans hu)) w
      exact ⟨hcan _ _ _ this.1, hcan _ _ _ this.2⟩) hs' (fun u w H => by
      by_cases H' : u < h ∧ w < h
      · rw [hΨU ⟨u, H'.1⟩ ⟨w, H'.2⟩]
        exact h1 _ _ (by rwa [← hsl, ← hsl])
      · simpa using hcan 1 u w (hGt u w H')) (by
      convert hU
      ext i j
      exact hΨU (Fin.castLE hD i) (Fin.castLE hD j))
  refine ⟨N, d, s, W, fun n hn => ?_⟩
  obtain ⟨H, hH⟩ := hW (B * n)
  refine ⟨max H h, fun h' hh R' _ _ F hF hFn => ?_⟩
  have hh' : h ≤ h' := (le_max_right _ _).trans hh
  have := hH h' ((le_max_left _ _).trans hh) R' F n hn hFn
  rw [Set.pair_eq_singleton, Ideal.mem_span_singleton] at this
  have hx := ex_ex P Q _ hh' hPQ
  rwa [twistedNormTrace_eq_of_twisted_conj si F n (cut Φ h') (cut (fun u w => π ^ sl' u * Ψ u w) h') (cut (ex P 1) h') hFn]
  · intro i u w
    have e1 : (cut (ex P 1) h').map si = cut (ex (P.map si) 1) h' := by
      ext u w
      simp only [cut, ex, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
    have e2 : cut G h' = π ^ c • cut (fun u w => π ^ sl' u * Ψ u w) h' := by
      ext u w
      simp only [cut, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hΨ, pow_add, mul_assoc]
    have e3 := congrArg (cut (ex P 1) h' * ·) (hG h' hh')
    rw [← Matrix.mul_assoc, hx, e2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← sub_eq_zero, ← smul_sub] at e3
    have e4 := congrFun (congrFun e3 u) w
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at e4
    rw [e1, e4.resolve_left (pow_ne_zero _ h0), ← iteratedTwistRingHom_apply, map_zero]
  · have e := congrArg (fun M => F (Matrix.det M)) hx
    simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, map_mul, map_pow, mul_one] at e
    have : F (cut (ex P 1) h').det ≠ 0 := fun e0 => by
      rw [e0, zero_mul] at e
      exact pow_ne_zero _ (pow_ne_zero _ hF) e.symm
    refine (IsRegular.of_ne_zero ?_).left
    convert this
end PadicSections.G.FunctionFieldLanglands.DworkTheory
