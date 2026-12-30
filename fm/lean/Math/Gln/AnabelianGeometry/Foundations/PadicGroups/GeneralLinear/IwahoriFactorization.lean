import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.HoweMirabolicSupport
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem n1 (F : Fr O π ψ) : ¬ IsDivisibleByUniformizerPow O π 1 1 := by
  rw [← zpow_zero (π : K), zpow_divisible_iff_le F]; omega
private theorem nmul (F : Fr O π ψ) {x y : K} (h : ¬ IsDivisibleByUniformizerPow O π x 1) (h' : ¬ IsDivisibleByUniformizerPow O π y 1) : ¬ IsDivisibleByUniformizerPow O π (x * y) 1 := fun q => by
  obtain ⟨a, b⟩ := isDivisibleByUniformizerPow_inv_of_not F h
  apply h'
  simpa [a] using isDivisibleByUniformizerPow_mul b q (l := 1) (by ring)
private theorem not_dvd_sum_of_single_not_dvd {ι : Type} [Fintype ι] (f : ι → K) (a : ι) {n : ℤ} (h : ¬ IsDivisibleByUniformizerPow O π (f a) n) (h' : ∀ b, b ≠ a → IsDivisibleByUniformizerPow O π (f b) n) :
    ¬ IsDivisibleByUniformizerPow O π (∑ i, f i) n := fun q => by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at q
  apply h
  simpa using isDivisibleByUniformizerPow_add q (isDivisibleByUniformizerPow_neg (isDivisibleByUniformizerPow_sum (Finset.univ.erase a) f fun b hb => h' b (Finset.ne_of_mem_erase hb)))
private theorem lead (F : Fr O π ψ) (v : Fin k → K) (h : v ≠ 0) : ∃ s : K, (∀ c, IsDivisibleByUniformizerPow O π ((s • v) c) 0) ∧
    (∃ a, ¬ IsDivisibleByUniformizerPow O π ((s • v) a) 1 ∧ ∀ c, a < c → IsDivisibleByUniformizerPow O π ((s • v) c) 1) ∧
    ∃ a, ¬ IsDivisibleByUniformizerPow O π ((s • v) a) 1 ∧ ∀ c, c < a → IsDivisibleByUniformizerPow O π ((s • v) c) 1 := by
  obtain ⟨c0, h0⟩ := Function.ne_iff.1 h
  obtain ⟨c, -, hm⟩ := Finset.exists_max_image Finset.univ (fun c => O.valuation (v c)) ⟨c0, by simp⟩
  have hc : v c ≠ 0 := fun q => h0 (by simpa [q] using hm c0)
  have ne : (Finset.univ.filter fun a => ¬ IsDivisibleByUniformizerPow O π (((v c)⁻¹ • v) a) 1).Nonempty := ⟨c, by simpa [hc] using n1 F⟩
  refine ⟨(v c)⁻¹, fun d => ?_, ?_, ?_⟩
  · rw [isDivisibleByUniformizerPow_zero_iff_mem, ← O.valuation_le_one_iff, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, map_div₀]
    exact div_le_one_of_le₀ (hm d (by simp)) zero_le
  · obtain ⟨a, ha, hb⟩ := Finset.exists_max_image _ id ne
    exact ⟨a, (Finset.mem_filter.1 ha).2, fun d l => by_contra fun q => l.not_ge (hb d (Finset.mem_filter.2 ⟨by simp, q⟩))⟩
  · obtain ⟨a, ha, hb⟩ := Finset.exists_min_image _ id ne
    exact ⟨a, (Finset.mem_filter.1 ha).2, fun d l => by_contra fun q => l.not_ge (hb d (Finset.mem_filter.2 ⟨by simp, q⟩))⟩
private theorem dot {j : ℕ} {x y : Fin k → K} (hx : ∀ a : Fin k, j ≤ a → x a = 0) (hy : ∀ a : Fin k, a < j → y a = 0) : y ⬝ᵥ x = 0 :=
  Finset.sum_eq_zero fun a _ => by rcases le_or_gt j a with l | l <;> simp [*]
private theorem fin (F : Fr O π ψ) (g : GL (Fin (k + 1)) K) (j : ℕ) {x y : Fin (k + 1) → K}
    (hx : ∀ a : Fin (k + 1), j ≤ a → x a = 0) (hy : ∀ a : Fin (k + 1), a < j → y a = 0) (t : ℤ)
    (h1 : ∀ a b, IsDivisibleByUniformizerPow O π ((g⁻¹.val *ᵥ x) a * (y ᵥ* g.val) b) ((if a < b then 0 else 1) + t))
    (h2 : ¬ IsDivisibleByUniformizerPow O π ((∑ i : Fin k, (g⁻¹.val *ᵥ x) i.castSucc * (y ᵥ* g.val) i.succ) * π ^ (-1 : ℤ) +
      (g⁻¹.val *ᵥ x) (Fin.last k) * (y ᵥ* g.val) 0 * π ^ (-2 : ℤ)) t) :
    ∃ u, Up u ∧ (∀ a b : Fin (k + 1), a ≠ b → u.val a b ≠ 0 → (a : ℕ) < j ∧ j ≤ b) ∧ InProUnipotentIwahori O π (g⁻¹ * u * g) ∧ psI π ψ (g⁻¹ * u * g) ≠ 1 := by
  have := mt (isDivisibleByUniformizerPow_of_character_eq_one F) h2
  push Not at this
  obtain ⟨c, hc, hc'⟩ := this
  let u := oneAddSqZeroUnit (vecMulVec (c • x) y) (vecMulVec_mul_self_eq_zero (by simp [dot hx hy]))
  have e : ∀ a b, ((g⁻¹ * u * g).val - 1) a b = (g⁻¹.val *ᵥ x) a * (y ᵥ* g.val) b * c := fun a b => by
    rw [Units.val_mul, Units.val_mul, oneAddSqZeroUnit_val, mul_add, add_mul, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      add_sub_cancel_left, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have z : ∀ a b : Fin (k + 1), ¬ ((a : ℕ) < j ∧ j ≤ b) → vecMulVec (c • x) y a b = 0 := fun a b q => by
    rcases (show j ≤ a ∨ (b : ℕ) < j by omega) with l | l <;> simp [vecMulVec_apply, *]
  refine ⟨u, unipotentUpper_oneAddSqZeroUnit _ _ fun a b l => z a b (by omega), fun a b l q => by_contra fun q' => q ?_, fun a b => ?_, ?_⟩
  · rw [oneAddSqZeroUnit_val, Matrix.add_apply, z a b q', one_apply_ne l, add_zero]
  · rw [e]; exact isDivisibleByUniformizerPow_mul (h1 a b) hc (by ring)
  · have s : sd (g⁻¹ * u * g) = ∑ i : Fin k, ((g⁻¹ * u * g).val - 1) i.castSucc i.succ := by
      simp [sd, Fin.castSucc_lt_succ.ne]
    rw [psI, s]
    simp only [e, ← Finset.sum_mul]
    convert hc' using 2
    simp only [_root_.zpow_neg, zpow_ofNat]
    field_simp
theorem iwahori_factorization_holds : IwL := by
  intro K _ O π Om _ ψ k F
  refine ⟨fun W L R => ?_, fun g j j0 jk => ?_⟩
  · refine exists_Up_mul_of_Mir_of_ne_zero (ψ.mulShift (π : K)⁻¹) (fun a b x => IsDivisibleByUniformizerPow O π x (if a < b then 0 else 1)) (InProUnipotentIwahori O π) (fun _ => Iff.rfl)
      (fun _ _ => isDivisibleByUniformizerPow_zero_left _) (fun h h' a b i j => ?_) (fun i b x l h => isDivisibleByUniformizerPow_of_character_eq_one F fun c hc => ?_)
      (fun a x h => (inv_mem_of_isDivisibleByUniformizerPow_sub_one F (by simpa using h)).1) W (by simpa [div_eq_inv_mul] using L) (by simpa [div_eq_inv_mul] using R)
    · rw [Units.val_mul, show h.val * h'.val - 1 = (h.val - 1) + (h'.val - 1) + (h.val - 1) * (h'.val - 1) by noncomm_ring]
      refine isDivisibleByUniformizerPow_add (isDivisibleByUniformizerPow_add (a i j) (b i j)) ?_
      rw [mul_apply]
      refine isDivisibleByUniformizerPow_sum _ _ fun l _ => isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_mul (a i l) (b l j) rfl) ?_
      split_ifs <;> omega
    · have := h (c * π ^ (1 : ℤ)) (isDivisibleByUniformizerPow_mul hc (isDivisibleByUniformizerPow_zpow_self 1) (by
        rw [if_pos (l.trans_lt Fin.castSucc_lt_succ), if_neg l.not_gt]; rfl))
      rw [AddChar.mulShift_apply] at this
      convert this using 2
      field_simp
  let A := fun a => ∃ x : Fin (k + 1) → K, (∀ a : Fin (k + 1), j ≤ a → x a = 0) ∧ (∀ c, IsDivisibleByUniformizerPow O π ((g⁻¹.val *ᵥ x) c) 0) ∧
    ¬ IsDivisibleByUniformizerPow O π ((g⁻¹.val *ᵥ x) a) 1 ∧ ∀ c, a < c → IsDivisibleByUniformizerPow O π ((g⁻¹.val *ᵥ x) c) 1
  let B := fun a => ∃ y : Fin (k + 1) → K, (∀ a : Fin (k + 1), a < j → y a = 0) ∧ (∀ c, IsDivisibleByUniformizerPow O π ((y ᵥ* g.val) c) 0) ∧
    ¬ IsDivisibleByUniformizerPow O π ((y ᵥ* g.val) a) 1 ∧ ∀ c, c < a → IsDivisibleByUniformizerPow O π ((y ᵥ* g.val) c) 1
  have hA : ∀ x : Fin (k + 1) → K, (∀ a : Fin (k + 1), j ≤ a → x a = 0) → x ≠ 0 → ∃ a, A a ∧ (g⁻¹.val *ᵥ x) a ≠ 0 := fun x hx h => by
    obtain ⟨s, a1, ⟨a, a2, a3⟩, -⟩ := lead F (g⁻¹.val *ᵥ x) fun q => h (eq_zero_of_mulVec_eq_zero g⁻¹.det_ne_zero q)
    refine ⟨a, ⟨s • x, fun b l => by simp [hx b l], ?_⟩, fun q => a2 (by rw [Pi.smul_apply, q, smul_zero]; exact isDivisibleByUniformizerPow_zero_left _)⟩
    rw [mulVec_smul]; exact ⟨a1, a2, a3⟩
  have hB : ∀ y : Fin (k + 1) → K, (∀ a : Fin (k + 1), a < j → y a = 0) → y ≠ 0 → ∃ a, B a ∧ (y ᵥ* g.val) a ≠ 0 := fun x hx h => by
    obtain ⟨s, a1, -, a, a2, a3⟩ := lead F (x ᵥ* g.val) fun q => h (eq_zero_of_vecMul_eq_zero g.det_ne_zero q)
    refine ⟨a, ⟨s • x, fun b l => by simp [hx b l], ?_⟩, fun q => a2 (by rw [Pi.smul_apply, q, smul_zero]; exact isDivisibleByUniformizerPow_zero_left _)⟩
    rw [smul_vecMul]; exact ⟨a1, a2, a3⟩
  have dj : ∀ a, A a → ¬ B a := by
    rintro a ⟨x, x0, x1, x2, x3⟩ ⟨y, y0, y1, y2, y3⟩
    refine not_dvd_sum_of_single_not_dvd (fun c => (y ᵥ* g.val) c * (g⁻¹.val *ᵥ x) c) a (nmul F y2 x2) (fun c l => ?_) ?_
    · rcases lt_or_gt_of_ne l with l | l
      exacts [isDivisibleByUniformizerPow_mul (y3 c l) (x1 c) rfl, isDivisibleByUniformizerPow_mul (y1 c) (x3 c l) rfl]
    · change IsDivisibleByUniformizerPow O π (_ ⬝ᵥ _) 1
      rw [← dotProduct_mulVec, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, dot x0 y0]
      exact isDivisibleByUniformizerPow_zero_left _
  have cov : ∀ a, ¬ A a → B a := fun a na => by_contra fun nb => by
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := of fun c d =>
      if A c then (if j ≤ d then 0 else g⁻¹.val c d) else if B c then (if (d : ℕ) < j then 0 else g.val d c) else 0
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_of_row_eq_zero (A := M) a fun d => by
      simp only [M, of_apply, if_neg na, if_neg nb])
    obtain ⟨d, hd⟩ := Function.ne_iff.1 z0
    rcases le_or_gt j d with l | l
    · obtain ⟨c, c1, c2⟩ := hB (fun e => if (e : ℕ) < j then 0 else z e) (fun e q => if_pos q)
        (Function.ne_iff.2 ⟨d, by simpa [l.not_gt] using hd⟩)
      refine c2 (Eq.trans ?_ (congrFun hz c))
      simp only [mulVec, vecMul, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [M, of_apply, if_neg (fun q => dj c q c1), if_pos c1]
      split_ifs <;> ring
    · obtain ⟨c, c1, c2⟩ := hA (fun e => if j ≤ e then 0 else z e) (fun e q => if_pos q)
        (Function.ne_iff.2 ⟨d, by simpa [l.not_ge] using hd⟩)
      refine c2 (Eq.trans ?_ (congrFun hz c))
      simp only [mulVec, vecMul, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [M, of_apply, if_pos c1]
      split_ifs <;> ring
  by_cases h : ∃ i : Fin k, A i.castSucc ∧ B i.succ
  · obtain ⟨i, ⟨x, x0, x1, x2, x3⟩, y, y0, y1, y2, y3⟩ := h
    refine fin F g j x0 y0 0 (fun a b => ?_) fun q => ?_
    · split_ifs with l
      · exact isDivisibleByUniformizerPow_mul (x1 a) (y1 b) rfl
      · rcases lt_or_ge i.castSucc a with t | t
        exacts [isDivisibleByUniformizerPow_mul (x3 a t) (y1 b) rfl,
          isDivisibleByUniformizerPow_mul (x1 a) (y3 b (((not_lt.1 l).trans t).trans_lt Fin.castSucc_lt_succ)) rfl]
    · have := isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_add q (isDivisibleByUniformizerPow_neg (isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_mul (x3 _ (Fin.castSucc_lt_last i)) (y3 _ (Fin.succ_pos i)) rfl)
        (isDivisibleByUniformizerPow_zpow_self (-2)) rfl))) (isDivisibleByUniformizerPow_zpow_self 1) (l := 1) rfl
      refine not_dvd_sum_of_single_not_dvd (fun c : Fin k => (g⁻¹.val *ᵥ x) c.castSucc * (y ᵥ* g.val) c.succ) i (nmul F x2 y2) (fun c l => ?_)
        (by simpa using this)
      rcases lt_or_gt_of_ne l with l | l
      exacts [isDivisibleByUniformizerPow_mul (x1 _) (y3 _ (Fin.succ_lt_succ_iff.2 l)) rfl, isDivisibleByUniformizerPow_mul (x3 _ (Fin.castSucc_lt_castSucc_iff.2 l)) (y1 _) rfl]
  · have mo : Monotone A := Fin.monotone_iff_le_succ.2 fun i q => by_contra fun q' => h ⟨i, q, cov _ q'⟩
    obtain ⟨a, ha, -⟩ := hA (Pi.single 0 1) (fun a l => Pi.single_eq_of_ne (by rintro rfl; simp at l; omega) _) (by simp)
    obtain ⟨b, hb, -⟩ := hB (Pi.single (Fin.last k) 1) (fun a l => Pi.single_eq_of_ne (by rintro rfl; simp at l; omega) _) (by simp)
    obtain ⟨x, x0, x1, x2, -⟩ := mo (Fin.le_last a) ha
    obtain ⟨y, y0, y1, y2, -⟩ := cov 0 fun q => dj b (mo (Fin.zero_le b) q) hb
    refine fin F g j x0 y0 (-1) (fun a b => isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_mul (x1 a) (y1 b) rfl) (by split_ifs <;> omega)) fun q => ?_
    have := isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_add (isDivisibleByUniformizerPow_neg (isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_sum Finset.univ _ fun (i : Fin k) _ =>
      isDivisibleByUniformizerPow_mul (x1 i.castSucc) (y1 i.succ) rfl) (isDivisibleByUniformizerPow_zpow_self (-1)) rfl)) q) (isDivisibleByUniformizerPow_zpow_self 2) (l := 1) rfl
    rw [neg_add_cancel_left, mul_assoc, ← zpow_add₀ π.ne_zero] at this
    exact nmul F x2 y2 (by simpa using this)
end PadicSections.G.FunctionFieldLanglands.Lo
