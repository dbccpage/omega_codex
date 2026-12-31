import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Series

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {W : GLv v n → ℂ} {t : kv v}

theorem root (hW : Left L.ψ W) (ht : ‖t‖ < 1) (hs : IsCongruenceRightInvariant v t W) {g : GLv v n} {i p k : Fin n} {a : (kv v)ˣ} (hi : i.val + 1 = p.val) (hk : ∀ r, p ≤ r → g.val r k = 0)
    (hp : ∀ j, g.val p j = if j = p then a.val else 0) (h0 : W g ≠ 0) : ‖t‖ * ‖g.val i k‖ ≤ ‖L.δ.val‖ * ‖a.val‖ := by
  rw [← div_le_iff₀ (norm_pos_iff.2 a.ne_zero), ← norm_mul, ← norm_div, ← L.self.ker]
  intro x hx
  obtain ⟨κ, hκ, e⟩ := exists_Kl ht (x := 1 + single k p (x * t)) fun i j => by
    rw [add_sub_cancel_left, single_apply]
    split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hx
    · simp
  have eu : (g * κ * g⁻¹).val = 1 + of fun r j => if j = p then x * t / a * g.val r k else 0 := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, Units.val_mul, e, mul_add, add_mul, mul_one, one_mul]
    congr 1
    refine Matrix.ext fun r j => ?_
    by_cases hj : j = p
    · subst hj; simp [mul_apply, hp, single_apply]; field_simp
    · simp [mul_apply, hp, hj, Ne.symm hj]
  have hu : Uni (g * κ * g⁻¹) := fun r j h => by
    rw [eu]
    by_cases hj : j = p
    · simp [one_apply, hk r (hj ▸ h)]
    · simp [one_apply, hj]
  have ha : sup 0 (g * κ * g⁻¹) = x * (t * g.val i k / a) := by
    unfold sup
    rw [eu, Finset.sum_eq_single i, Finset.sum_eq_single p]
    · have : i ≠ p := by rintro rfl; omega
      simp [hi, this]; ring
    · intro j _ hj
      rw [ite_eq_right fun h => hj (Fin.ext (by omega))]
    · simp
    · refine fun r _ hr => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · have h1 : r ≠ j := by rintro rfl; omega
        have h2 : j ≠ p := by rintro rfl; exact hr (Fin.ext (by omega))
        simp [h1, h2]
      · rfl
    · simp
  have := hW _ g hu
  rw [inv_mul_cancel_right, smoothOfLevel_iff.1 hs κ hκ, ha] at this
  exact mul_right_cancel₀ h0 (by rw [← this, one_mul])

theorem block_val (le : m ≤ n) (h : GLv v m) (x) : (up le h * rows le x).val = of (block n h x) := by
  rw [Units.val_mul, ← block_zero]
  refine (block_mul le h 1 0 x).trans ?_
  simp

theorem level_rows (le : m ≤ n) (ht : t ≠ 0) (B : ℝ) : ∃ t' ≠ 0, ∀ d, ‖d‖ ≤ B → ∀ W : GLv v n → ℂ, IsCongruenceRightInvariant v t W → IsCongruenceRightInvariant v t' fun g => W (g * rows le d) := by
  obtain ⟨s, s0, s1, -⟩ := exists_small ht ht
  have sp := norm_pos_iff.2 s0
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ‖s‖ / (|B| + 1) by positivity) s1
  set a : GLv v m := dg fun _ => Units.mk0 (s ^ j) (pow_ne_zero j s0)
  obtain ⟨t₁, h₁, H₁⟩ := Kl_small (up le a)⁻¹ ht
  obtain ⟨t₂, h₂, H₂⟩ := Kl_small (up le a) h₁
  refine ⟨t₂, h₂, fun d hd W hW => smoothOfLevel_iff.2 fun k hk g => ?_⟩
  have hr : rows le (of.symm (of d * a.val)) ∈ PrincipalCongruenceSubgroup₉ v n s := rows_Kl le s1 (by
    have : of.symm (of d * a.val) = s ^ j • d := by ext i k; simp [a, dg, mul_comm]
    rw [this, norm_smul, norm_pow]
    rw [lt_div_iff₀ (by positivity)] at hj
    exact (mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) (by positivity)).trans hj.le)
  have := smoothOfLevel_iff.1 hW _ (H₁ _ (Kl_conj (inv_mem hr.1) (H₂ k hk))) (g * rows le d)
  rw [← this, eq_mul_inv_of_mul_eq (rows_up le d a)]
  congr 1; group

theorem support' (le : m ≤ n) (j : ℕ) : ∀ t ≠ (0 : kv v), ∃ B : ℝ, ∀ (W : GLv v n → ℂ) (h : GLv v m) x, Left L.ψ W → IsCongruenceRightInvariant v t W → (∀ r, j ≤ r.val → x r = 0) → W (up le h * rows le x) ≠ 0 → ‖x‖ ≤ B := by
  induction j with
  | zero => exact fun t _ => ⟨0, fun W h x _ _ hx _ => (norm_eq_zero.2 (funext fun r => hx r r.val.zero_le)).le⟩
  | succ j ih =>
    intro t ht
    by_cases hj : j < n - m - 1; swap
    · obtain ⟨B, H⟩ := ih t ht
      exact ⟨B, fun W h x h1 h2 _ => H W h x h1 h2 fun r hr => by omega⟩
    obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
    have sp := norm_pos_iff.2 s0
    obtain ⟨t', ht', H'⟩ := level_rows le ht (‖L.δ.val‖ / ‖s‖)
    obtain ⟨B, H⟩ := ih t' ht'
    refine ⟨‖L.δ.val‖ / ‖s‖ + B, fun W h x h1 h2 hx h0 => ?_⟩
    have hd : ‖(Pi.single ⟨j, hj⟩ (x ⟨j, hj⟩) : Fin (n - m - 1) → Fin m → kv v)‖ ≤ ‖L.δ.val‖ / ‖s‖ := by
      rw [Pi.norm_single, pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      have z : ∀ (r : Fin n) (k : Fin n), m + j + 1 ≤ r.val → k.val < m → block n h x r k = 0 := fun r k hr hk => by
        rw [block, dite_eq_left hk, dite_eq_right (by omega)]
        split_ifs with h'
        · rw [hx _ (by simp; omega)]; rfl
        · rfl
      have := root L h1 s1 (smoothOfLevel_mono h2 s2) (i := ⟨m + j, by omega⟩) (p := ⟨m + j + 1, by omega⟩) (k := k.castLE le) (a := 1) rfl
        (fun r hr => by rw [block_val]; exact z r _ hr k.2) (fun k => by
          rw [block_val, of_apply]
          by_cases hk : k.val < m
          · rw [z _ k le_rfl hk, ite_eq_right (by rintro rfl; simp at hk; omega)]
          · simp [block, hk, eq_comm]) h0
      rw [le_div_iff₀' sp]
      rw [block_val] at this
      simpa [block, hj] using this
    have := H _ h (x - Pi.single ⟨j, hj⟩ (x ⟨j, hj⟩)) (fun u g hu => by simp only [mul_assoc, h1 u _ hu]) (H' _ hd W h2) (fun r hr => ?_) (by rwa [mul_assoc, ← rows_add, sub_add_cancel])
    · exact (norm_le_norm_add_norm_sub' x _).trans (add_le_add hd this)
    · by_cases e : r = ⟨j, hj⟩
      · simp [e]
      · have : r.val ≠ j := fun h => e (Fin.ext h)
        simp [e, hx r (by omega)]

theorem support (le : m ≤ n) (ht : t ≠ 0) : ∃ B : ℝ, ∀ (W : GLv v n → ℂ) (h : GLv v m) x, Left L.ψ W → IsCongruenceRightInvariant v t W → W (up le h * rows le x) ≠ 0 → ‖x‖ ≤ B :=
  (support' L le (n - m - 1) t ht).imp fun _ H W h x h1 h2 => H W h x h1 h2 fun r hr => by omega

theorem rowIntegral_act (le : m ≤ n) (ht : t ≠ 0) : ∃ ν, ∀ W : GLv v n → ℂ, Left L.ψ W → IsCongruenceRightInvariant v t W → ∀ h, rowIntegral L.μ W h = act ν W (up le h) := by
  obtain ⟨B, H⟩ := support L le ht
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  obtain ⟨ν, -, hν⟩ := integral_ball (m := m) L (n - m - 1) B s s0
  refine ⟨ν.mapDomain (rows le), fun W h1 h2 h => ?_⟩
  rw [act_mapDomain, rowIntegral_eq _ le, ← hν (fun x => W (up le h * rows le x)) fun x y _ _ hxy => ?_, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · by_contra h0; exact hx (H W h x h1 h2 h0)
  · rw [← smoothOfLevel_iff.1 (smoothOfLevel_mono h2 s2) _ (rows_Kl le s1 hxy) (_ * rows le y), mul_assoc, ← rows_add, add_sub_cancel]

theorem chain {b : Fin n → ℝ} {C : ℝ} (hC : 1 ≤ C) (h : ∀ i p, i.val + 1 = p.val → b i ≤ C * b p) (h' : ∀ i, i.val + 1 = n → b i ≤ C) (i : Fin n) : b i ≤ C ^ n := by
  have : ∀ j (i : Fin n), i.val + j + 1 = n → b i ≤ C ^ (j + 1) := fun j => by
    induction j with
    | zero => simpa using h'
    | succ j ih => exact fun i hi => (h i ⟨i + 1, by omega⟩ rfl).trans (by rw [pow_succ' C]; exact mul_le_mul_of_nonneg_left (ih _ (by simp; omega)) (by linarith))
  exact (this (n - 1 - i) i (by omega)).trans (pow_le_pow_right₀ hC (by omega))

theorem roots (hW : IsWhittaker L.ψ W) : ∃ C, ∀ (a : Fin n → (kv v)ˣ), ∀ o ∈ KO v n, W (dg a * o) ≠ 0 → ∀ i p, i.val + 1 = p.val → ‖(a i).val‖ ≤ C * ‖(a p).val‖ := by
  obtain ⟨h1, t, ht, h2⟩ := hW
  obtain ⟨s, s0, s1, s2, -⟩ := exists_small ht ht
  refine ⟨‖L.δ.val‖ / ‖s‖, fun a o ho h0 i p hi => ?_⟩
  have := root L (W := fun g => W (g * o)) (fun u g hu => by simp only [mul_assoc, h1 u _ hu]) s1 (smoothOfLevel_iff.2 fun k hk g => by
    rw [← smoothOfLevel_iff.1 (smoothOfLevel_mono h2 s2) _ (Kl_conj (inv_mem ho) hk) (g * o)]; congr 1; group) (g := dg a) (k := i) (a := a p) hi
    (fun r hr => diagonal_apply_ne _ (by rintro rfl; rw [Fin.le_def] at hr; omega)) (fun j => by simp [dg, diagonal_apply, eq_comm]) h0
  rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 s0)]
  simpa [dg] using this

theorem lower (le : m ≤ n) (hm : 0 < m) (d : Datum v n m) (hW : IsWhittaker L.ψ d.W) (hΦ : HasCompactSupport d.Φ) :
    ∃ C : ℕ, ∀ l : Fin m → ℤ, ∀ o ∈ KO v m, d.left le (dg (fun i => L.ϖ ^ l i) * o) ≠ 0 → ∀ i, -C ≤ l i := by
  obtain ⟨C, H⟩ := roots L hW
  obtain ⟨R, hR⟩ := hΦ.isCompact.isBounded.exists_norm_le
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (max 1 (max C (m * R)) ^ n) (one_lt_q (v := v))
  refine ⟨D, fun l o ho h0 i => ?_⟩
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  rw [map_mul, embed_diagonal_eq_diagonal_dite] at h1
  have := (chain (le_max_left 1 (max C (m * R))) (fun i p hi => (H _ _ (up_mem_KO le ho) h1 i p hi).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))) (fun i hi => ?_) (i.castLE le)).trans_lt hD
  · simp only [Fin.val_castLE, Fin.is_lt, dite_true, Units.val_zpow_eq_zpow_val, _root_.norm_zpow, norm_unif L.unif, _root_.inv_zpow', ← zpow_natCast] at this
    have := (zpow_lt_zpow_iff_right₀ one_lt_q).1 this
    simp at this; omega
  split_ifs with h
  · have h2 := right_ne_zero_of_mul h0
    rw [ite_eq_left (by omega)] at h2
    have h3 := hR _ (subset_tsupport _ h2)
    have e := Proofs₂.TestFunctionGauge.s_last hm 1 o (fun i => L.ϖ ^ l i) uni_one
    rw [show (⟨i, h⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by simp; omega), e, one_mul]
    refine ((norm_sum_le _ _).trans ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine (Finset.sum_le_card_nsmul _ _ R fun j _ => ?_).trans_eq (by simp)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGL_iff_norm_det_eq_one.1 (inv_mem ho)).1 _ _)).trans ((norm_le_pi_norm _ j).trans h3)
  · simp

end Series
end GeneralLinearForms.Pairs
