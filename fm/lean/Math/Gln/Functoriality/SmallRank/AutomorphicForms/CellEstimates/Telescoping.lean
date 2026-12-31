import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem prod_range_ite_div_succ_telescope (w : ℕ → ℝ) (k n : ℕ) (hw : ∀ j ≤ n, 0 < w j) :
    ∏ i ∈ Finset.range n, (if k ≤ i then w i / w (i + 1) else 1) =
      if k ≤ n then w k / w n else 1 := by
  induction n with
  | zero => by_cases h : k = 0 <;> simp [h, (hw 0 le_rfl).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih fun j hj => hw j (by omega)]
    have h1 := (hw n (by omega)).ne'
    have h2 := (hw (n + 1) le_rfl).ne'
    by_cases h : k ≤ n
    · rw [if_pos h, if_pos h, if_pos (by omega)]; field_simp
    · by_cases h' : k = n + 1
      · subst h'; simp [h2]
      · rw [if_neg h, if_neg h, if_neg (by omega)]; simp

theorem eq_prod_ite_div_succ (w : ℕ → ℝ) {k n : ℕ} (hw : ∀ j ≤ n, 0 < w j) (hn : w n = 1) (hk : k ≤ n) :
    w k = ∏ i : Fin n, if k ≤ i.1 then w i / w (i + 1) else 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if k ≤ i then w i / w (i + 1) else 1),
    prod_range_ite_div_succ_telescope w k n hw, if_pos hk, hn, div_one]

theorem d_one_le_max {t : ℝ} (ht : 0 < t) : 1 ≤ max t t⁻¹ := by
  rcases le_total 1 t with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (one_le_inv_iff₀.2 ⟨ht, h⟩)

theorem div_succ_pos_of_forall_pos (w : ℕ → ℝ) {n : ℕ} (hw : ∀ j ≤ n, 0 < w j) (i : Fin n) :
    0 < w i / w (i + 1) := div_pos (hw _ i.2.le) (hw _ i.2)

theorem le_prod_of_div_succ_le (w : ℕ → ℝ) {k n : ℕ} (hw : ∀ j ≤ n, 0 < w j) (hn : w n = 1) (hk : k ≤ n)
    (r : Fin n → ℝ) (hr : ∀ i, 1 ≤ r i) (h : ∀ i : Fin n, w i / w (i + 1) ≤ r i) :
    w k ≤ ∏ i, r i := by
  rw [eq_prod_ite_div_succ w hw hn hk]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_ <;> split_ifs
  exacts [(div_succ_pos_of_forall_pos w hw i).le, zero_le_one, h i, hr i]

theorem zero_term_eq_prod_div_succ (w : ℕ → ℝ) {n : ℕ} (hw : ∀ j ≤ n, 0 < w j) (hn : w n = 1) :
    w 0 = ∏ i : Fin n, w i / w (i + 1) := by
  rw [eq_prod_ite_div_succ w hw hn (Nat.zero_le _)]; simp

theorem d_chain {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 < t i) {c r : ℝ} (hc : 1 ≤ c)
    (h : ∀ i j : Fin n, j.1 = i.1 + 1 → t i / t j ≤ c) (hr : ∀ i : Fin n, i.1 + 1 = n → t i ≤ r)
    (i : Fin n) : t i ≤ c ^ n * r := by
  have key : ∀ m, ∀ i : Fin n, i.1 + m + 1 = n → t i ≤ c ^ m * r := by
    intro m
    induction m with
    | zero => intro i hi; simpa using hr i hi
    | succ m ih =>
      intro i hi
      have h1 := h i ⟨i.1 + 1, by omega⟩ rfl
      rw [div_le_iff₀ (ht _)] at h1
      have h2 := ih ⟨i.1 + 1, by omega⟩ (by simp; omega)
      calc t i ≤ c * (c ^ m * r) := h1.trans (by gcongr)
        _ = _ := by ring
  have h1 := key (n - 1 - i.1) i (by omega)
  have hi := i.2
  have hr0 : 0 ≤ r := (ht _).le.trans (hr ⟨n - 1, by omega⟩ (by simp; omega))
  exact h1.trans (by gcongr; omega)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem d_le_wedgeF (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (k : ℕ)
    (s : {i : Fin n // k ≤ i.1} → Fin n) :
    finitePlaceAbs₂ v ((rowsFrom a k).submatrix id s).det ≤ wedgeF v a k :=
  le_ciSup (f := fun s : {i : Fin n // k ≤ i.1} → Fin n =>
    finitePlaceAbs₂ v ((rowsFrom a k).submatrix id s).det) (Set.finite_range _).bddAbove s

theorem d_wedgeF_le (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (k : ℕ) {r : ℝ}
    (h : ∀ s : {i : Fin n // k ≤ i.1} → Fin n, finitePlaceAbs₂ v ((rowsFrom a k).submatrix id s).det ≤ r) :
    wedgeF v a k ≤ r :=
  haveI : Nonempty ({i : Fin n // k ≤ i.1} → Fin n) := ⟨fun i => i.1⟩
  ciSup_le h

theorem d_wedgeF_pos (v : FinitePrime F) {a : Matrix (Fin n) (Fin n) F} (ha : a.det ≠ 0) (k : ℕ) :
    0 < wedgeF v a k := by
  obtain ⟨s, hs⟩ := d_exists_minor a ha k
  exact (finitePlaceAbs₂_pos v hs).trans_le (d_le_wedgeF v a k s)

instance d_isEmpty : IsEmpty {i : Fin n // n ≤ i.1} := ⟨fun i => by have := i.1.2; have := i.2; omega⟩

theorem subsingleton_fin_last {k : ℕ} (hk : k + 1 = n) : Subsingleton {i : Fin n // k ≤ i.1} :=
  ⟨fun i j => Subtype.ext (Fin.ext (by have := i.1.2; have := i.2; have := j.1.2; have := j.2; omega))⟩

theorem d_wedgeF_n (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) : wedgeF v a n = 1 := by
  refine le_antisymm (d_wedgeF_le v a n fun s => ?_) ?_
  · rw [det_isEmpty, finitePlaceAbs₂_one]
  · have := d_le_wedgeF v a n fun i => i.1
    rwa [det_isEmpty, finitePlaceAbs₂_one] at this

def dEquiv (n : ℕ) : {i : Fin n // 0 ≤ i.1} ≃ Fin n := Equiv.subtypeUnivEquiv fun _ => Nat.zero_le _

theorem d_wedgeF_zero (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) :
    wedgeF v a 0 = finitePlaceAbs₂ v a.det := by
  have e : ∀ s : {i : Fin n // 0 ≤ i.1} → Fin n, ((rowsFrom a 0).submatrix id s).det =
      (a.submatrix id (s ∘ (dEquiv n).symm)).det := by
    intro s
    rw [← det_submatrix_equiv_self (dEquiv n)]
    congr 1
  refine le_antisymm (d_wedgeF_le v a 0 fun s => ?_) ?_
  · rw [e]
    by_cases h : Function.Injective (s ∘ (dEquiv n).symm)
    · have := det_permute' (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h)) a
      erw [this]
      rcases Int.units_eq_one_or (Equiv.Perm.sign
        (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h))) with h' | h' <;>
        simp [h', finitePlaceAbs₂_neg]
    · obtain ⟨i, j, h1, h2⟩ := Function.not_injective_iff.1 h
      rw [det_zero_of_column_eq h2 fun k => by simp only [submatrix_apply, h1], finitePlaceAbs₂_zero]
      exact finitePlaceAbs₂_nonneg _ _
  · have := d_le_wedgeF v a 0 fun i => i.1
    rw [e] at this
    exact this

theorem d_wedgeF_last_ge (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (i j : Fin n)
    (hi : i.1 + 1 = n) : finitePlaceAbs₂ v (a i j) ≤ wedgeF v a i := by
  have := subsingleton_fin_last hi
  have := d_le_wedgeF v a i fun _ => j
  rwa [det_eq_elem_of_subsingleton _ ⟨i, le_rfl⟩] at this

theorem finiteTorusAbs_last_le (v : FinitePrime F) (a : Matrix (Fin n) (Fin n) F) (i : Fin n)
    (hi : i.1 + 1 = n) {r : ℝ} (h : ∀ j, finitePlaceAbs₂ v (a i j) ≤ r) : finiteTorusAbs v a i ≤ r := by
  have := subsingleton_fin_last hi
  rw [finiteTorusAbs, hi, d_wedgeF_n, div_one]
  refine d_wedgeF_le v a i fun s => ?_
  rw [det_eq_elem_of_subsingleton _ ⟨i, le_rfl⟩]
  exact h _

theorem absValue_natCast_le_one (v : FinitePrime F) (m : ℕ) : finitePlaceAbs₂ v (m : F) ≤ 1 := by
  simpa using finitePlaceAbs₂_int_le_one v (m : 𝓞 F)

theorem d_exists_E (S' : Finset (FinitePrime F)) (B : FinitePrime F → ℝ) :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ v ∈ S', finitePlaceAbs₂ v (E : F) * B v ≤ 1 := by
  classical
  induction S' using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert w s _ ih =>
    obtain ⟨E, hE, h⟩ := ih
    have h1 : finitePlaceAbs₂ w ((Ideal.absNorm w.asIdeal : ℕ) : F) < 1 := by
      simpa using (absValue_lt_one_iff_mem_asIdeal w (Ideal.absNorm w.asIdeal : 𝓞 F)).2 (Ideal.absNorm_mem _)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (max 1 (B w))⁻¹ by positivity) h1
    have hN : 1 ≤ Ideal.absNorm w.asIdeal := (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
    refine ⟨E * Ideal.absNorm w.asIdeal ^ k, Nat.mul_pos hE (Nat.pow_pos hN), fun v hv => ?_⟩
    rw [Nat.cast_mul, Nat.cast_pow, finitePlaceAbs₂_mul, finitePlaceAbs₂_pow]
    have a0 := finitePlaceAbs₂_nonneg v (E : F)
    have a1 := absValue_natCast_le_one v E
    have a2 := pow_nonneg (finitePlaceAbs₂_nonneg v ((Ideal.absNorm w.asIdeal : ℕ) : F)) k
    have a3 := pow_le_one₀ (n := k) (finitePlaceAbs₂_nonneg v ((Ideal.absNorm w.asIdeal : ℕ) : F))
      (absValue_natCast_le_one v _)
    rcases Finset.mem_insert.1 hv with rfl | hv
    · have h2 : finitePlaceAbs₂ v ((Ideal.absNorm v.asIdeal : ℕ) : F) ^ k * max 1 (B v) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity), one_div]; exact hk.le
      rcases le_total 0 (B v) with h3 | h3
      · exact le_trans (mul_le_mul (mul_le_of_le_one_left a2 a1) (le_max_right 1 (B v)) h3 a2) h2
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0 a2) h3).trans zero_le_one
    · have h2 := h v hv
      rcases le_total 0 (finitePlaceAbs₂ v (E : F) * B v) with h3 | h3 <;> nlinarith
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def dFin (S : Finset (FinitePrime F)) (a : Matrix (Fin n) (Fin n) F) : ℝ :=
  ∏ᶠ (v : FinitePrime F) (_ : v ∉ S), ∏ i, max (finiteTorusAbs v a i) (finiteTorusAbs v a i)⁻¹

theorem finiteTorusAbs_pos (v : FinitePrime F) {a : Matrix (Fin n) (Fin n) F} (ha : a.det ≠ 0) (i : Fin n) :
    0 < finiteTorusAbs v a i := div_pos (d_wedgeF_pos v ha _) (d_wedgeF_pos v ha _)

theorem d_one_le_loc (v : FinitePrime F) {a : Matrix (Fin n) (Fin n) F} (ha : a.det ≠ 0) :
    1 ≤ ∏ i, max (finiteTorusAbs v a i) (finiteTorusAbs v a i)⁻¹ :=
  Finset.one_le_prod₀ fun i _ => d_one_le_max (finiteTorusAbs_pos v ha i)

theorem d_one_le_dFin (S : Finset (FinitePrime F)) {a : Matrix (Fin n) (Fin n) F} (ha : a.det ≠ 0) :
    1 ≤ dFin S a :=
  finprod_induction (fun x : ℝ => 1 ≤ x) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun v =>
    finprod_induction (fun x : ℝ => 1 ≤ x) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le)
      fun _ => d_one_le_loc v ha

theorem d_finiteAbsOutside_nat [IsTotallyReal F] (S : Finset (FinitePrime F)) {M : ℕ} (hM : 1 ≤ M) :
    1 ≤ (M : ℝ) ^ Module.finrank ℚ F * finiteAbsOutside S (M : F) := by
  have h0 : (M : F) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have h := product_formula S h0
  have h1 : ∏ σ : RPl F, |σ (M : F)| = (M : ℝ) ^ Module.finrank ℚ F := by
    simp [card_realPlaces_eq_finrank₂]
  have h2 : ∏ v ∈ S, finitePlaceAbs₂ v (M : F) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ => finitePlaceAbs₂_nonneg _ _) fun v _ => absValue_natCast_le_one v M
  rw [h1] at h
  have h3 := finiteAbsOutside_pos (S := S) h0
  calc (1 : ℝ) = _ := h.symm
    _ ≤ (M : ℝ) ^ Module.finrank ℚ F * 1 * finiteAbsOutside S (M : F) := by gcongr
    _ = _ := by ring

theorem d_dFin_le [IsTotallyReal F] (S : Finset (FinitePrime F)) {a : Matrix (Fin n) (Fin n) F}
    (ha : a.det ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ v ∉ S, ∀ i, finiteTorusAbs v a i ≤ (finitePlaceAbs₂ v (N : F))⁻¹) :
    dFin S a ≤ ((N : ℝ) ^ (2 * n)) ^ Module.finrank ℚ F * (finiteAbsOutside S a.det)⁻¹ := by
  classical
  have h0 : (N : F) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hM : ((N ^ (2 * n) : ℕ) : F) ≠ 0 := by push_cast; exact pow_ne_zero _ h0
  set x : F := (((N ^ (2 * n) : ℕ) : F) * a.det)⁻¹ with hx
  have hx0 : x ≠ 0 := inv_ne_zero (mul_ne_zero hM ha)
  have loc : ∀ v ∉ S, ∏ i, max (finiteTorusAbs v a i) (finiteTorusAbs v a i)⁻¹ ≤ finitePlaceAbs₂ v x := by
    intro v hv
    have r1 : 1 ≤ (finitePlaceAbs₂ v (N : F))⁻¹ := one_le_inv_iff₀.2 ⟨finitePlaceAbs₂_pos v h0, absValue_natCast_le_one v N⟩
    have e : finitePlaceAbs₂ v x = ∏ i, ((finitePlaceAbs₂ v (N : F))⁻¹) ^ 2 * (finiteTorusAbs v a i)⁻¹ := by
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hx, finitePlaceAbs₂_inv, finitePlaceAbs₂_mul, Nat.cast_pow,
        finitePlaceAbs₂_pow, ← d_wedgeF_zero,
        zero_term_eq_prod_div_succ (wedgeF v a) (fun j _ => d_wedgeF_pos v ha j) (d_wedgeF_n v a)]
      simp [finiteTorusAbs, ← pow_mul, mul_comm]
    rw [e]
    refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (d_one_le_max (finiteTorusAbs_pos v ha i)))
      fun i _ => max_le ?_ ?_
    · have t0 := finiteTorusAbs_pos v ha i
      rw [← div_eq_mul_inv, le_div_iff₀ t0, ← sq]
      gcongr; exact h v hv i
    · exact le_mul_of_one_le_left (inv_pos.2 (finiteTorusAbs_pos v ha i)).le (one_le_pow₀ r1)
  have hg : Function.HasFiniteMulSupport fun v : FinitePrime F => ∏ᶠ _ : v ∉ S, finitePlaceAbs₂ v x := by
    refine (absValue_hasFiniteMulSupport hx0).subset fun v hv => ?_
    simp only [Function.mem_mulSupport, finprod_eq_if] at hv ⊢
    intro h'; simp [h'] at hv
  have h1 : dFin S a ≤ finiteAbsOutside S x := by
    refine finprod_le_finprod₀ (hg.subset fun v hv => ?_) (fun v => ?_) hg fun v => ?_
    · simp only [Function.mem_mulSupport, finprod_eq_if] at hv ⊢
      split_ifs at hv ⊢ with h'
      · exact hv
      · intro h''
        exact hv (le_antisymm (h'' ▸ loc v h') (d_one_le_loc v ha))
    · exact finprod_nonneg fun _ => zero_le_one.trans (d_one_le_loc v ha)
    · simp only [finprod_eq_if]
      split_ifs with h'
      exacts [le_rfl, loc v h']
  have h2 : finiteAbsOutside S x * (finiteAbsOutside S ((N ^ (2 * n) : ℕ) : F) * finiteAbsOutside S a.det) = 1 := by
    rw [← finiteAbsOutside_mul hM ha, ← finiteAbsOutside_mul hx0 (mul_ne_zero hM ha), hx,
      inv_mul_cancel₀ (mul_ne_zero hM ha)]
    simp [finiteAbsOutside, finitePlaceAbs₂_one]
  have h3 := d_finiteAbsOutside_nat S (M := N ^ (2 * n)) (Nat.one_le_pow _ _ hN)
  have h4 := finiteAbsOutside_pos (S := S) ha
  have h5 := finiteAbsOutside_pos (S := S) hx0
  refine h1.trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ h4]
  push_cast at h2 h3 ⊢
  calc _ = finiteAbsOutside S x * finiteAbsOutside S a.det * 1 := by ring
    _ ≤ finiteAbsOutside S x * finiteAbsOutside S a.det * _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by linear_combination ((N : ℝ) ^ (2 * n)) ^ Module.finrank ℚ F * h2

theorem d_fin [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ) (Cv : FinitePrime F → ℝ)
    (hC : {v | Cv v ≠ 1}.Finite) (C₂ : ℝ) : ∃ E : ℕ, 1 ≤ E ∧ ∀ (q : ℕ), 1 ≤ q →
      ∀ a : Matrix (Fin n) (Fin n) F, a.det ≠ 0 →
      (∀ v ∉ S, ∀ i j : Fin n, j.1 = i.1 + 1 → finiteTorusAbs v a i / finiteTorusAbs v a j ≤ Cv v) →
      (∀ v ∈ S, ∀ k < n, wedgeF v a k ≤ C₂) →
      (∀ i : Fin n, i.1 + 1 = n → ∀ j, (q : F) * a i j ∈ SIntegerRing₂ S) →
      (∀ (k : Fin n) (s : {i : Fin n // k.1 ≤ i.1} → Fin n), ∃ z : 𝓞 F,
        (z : F) = (((E * q) ^ n : ℕ) : F) * ((rowsFrom a k).submatrix id s).det) ∧
      dFin S a ≤ (((E * q : ℕ) : ℝ) ^ (2 * n)) ^ Module.finrank ℚ F * (finiteAbsOutside S a.det)⁻¹ := by
  classical
  obtain ⟨E, hE, hE'⟩ := d_exists_E (S ∪ hC.toFinset) fun v => max C₂ (max 1 (Cv v) ^ n)
  refine ⟨E, hE, fun q hq a ha h1 h2 h3 => ?_⟩
  have hE0 : (E : F) ≠ 0 := by exact_mod_cast (by omega : E ≠ 0)
  have hq0 : (q : F) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hN : 1 ≤ E * q := Nat.mul_pos hE hq
  have hN0 : ((E * q : ℕ) : F) ≠ 0 := by push_cast; exact mul_ne_zero hE0 hq0
  have ht : ∀ v ∉ S, ∀ i, finiteTorusAbs v a i ≤ (finitePlaceAbs₂ v ((E * q : ℕ) : F))⁻¹ := by
    intro v hv i
    have := d_chain (finiteTorusAbs v a) (finiteTorusAbs_pos v ha) (le_max_left 1 (Cv v)) (r := (finitePlaceAbs₂ v (q : F))⁻¹)
      (fun i j hij => (h1 v hv i j hij).trans (le_max_right _ _)) (fun i hi =>
        finiteTorusAbs_last_le v a i hi fun j => by
          have := (mem_sIntegerRing_iff_finitePlaceAbs_le_one _).1 (h3 i hi j) v hv
          rwa [finitePlaceAbs₂_mul, mul_comm, ← le_div_iff₀ (finitePlaceAbs₂_pos v hq0), one_div] at this) i
    refine this.trans ?_
    rw [Nat.cast_mul, finitePlaceAbs₂_mul, mul_inv]
    have := finitePlaceAbs₂_nonneg v (q : F)
    gcongr
    rw [← one_div, le_div_iff₀ (finitePlaceAbs₂_pos v hE0), mul_comm]
    by_cases hv' : Cv v = 1
    · simpa [hv'] using absValue_natCast_le_one v E
    · exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (finitePlaceAbs₂_nonneg _ _)).trans
        (hE' v (by simp [hv']))
  refine ⟨fun k s => exists_integer_of_absValue_le_one fun v => ?_, d_dFin_le S ha hN ht⟩
  have r1 : 1 ≤ (finitePlaceAbs₂ v ((E * q : ℕ) : F))⁻¹ := one_le_inv_iff₀.2 ⟨finitePlaceAbs₂_pos v hN0, absValue_natCast_le_one v _⟩
  have hw : wedgeF v a k ≤ ((finitePlaceAbs₂ v ((E * q : ℕ) : F))⁻¹) ^ n := by
    by_cases hv : v ∈ S
    · refine (h2 v hv k k.2).trans (le_trans ?_ (le_self_pow₀ r1 (by have := k.2; omega)))
      rw [← one_div, le_div_iff₀ (finitePlaceAbs₂_pos v hN0), mul_comm, Nat.cast_mul, finitePlaceAbs₂_mul]
      have h4 := (mul_le_mul_of_nonneg_left (le_max_left _ _) (finitePlaceAbs₂_nonneg _ _)).trans
        (hE' v (by simp [hv]))
      have h5 := finitePlaceAbs₂_nonneg v (q : F)
      have h6 := absValue_natCast_le_one v q
      rcases le_total 0 (finitePlaceAbs₂ v (E : F) * C₂) with h7 | h7 <;> nlinarith
    · simpa using le_prod_of_div_succ_le (wedgeF v a) (fun j _ => d_wedgeF_pos v ha j) (d_wedgeF_n v a) k.2.le
        (fun _ => (finitePlaceAbs₂ v ((E * q : ℕ) : F))⁻¹) (fun _ => r1) (ht v hv)
  rw [finitePlaceAbs₂_mul, Nat.cast_pow, finitePlaceAbs₂_pow, mul_comm, ← le_div_iff₀ (pow_pos (finitePlaceAbs₂_pos v hN0) _),
    one_div, ← inv_pow]
  exact (d_le_wedgeF v a k s).trans hw
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {n : ℕ}

def dW (G A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ := √(rowsFrom A k * G⁻¹ * (rowsFrom A k)ᵀ).det

theorem d_entrySupNorm_nonneg {m : Type} [Fintype m] (A : Matrix m m ℝ) : 0 ≤ entrySupNorm A := norm_nonneg _

theorem gramWedgeNorm_pos {G A : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hA : A.det ≠ 0) (k : ℕ) :
    0 < dW G A k := by
  obtain ⟨s, hs⟩ := d_exists_minor A hA k
  have := d_minor_le_gram (rowsFrom A k) G hG (Real.sqrt_nonneg (entrySupNorm G))
    (by rw [Real.sq_sqrt (d_entrySupNorm_nonneg G)]) s
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  unfold dW at h
  rw [← h, mul_zero] at this
  exact hs (abs_nonpos_iff.1 this)

theorem dW_self_eq_one (G A : Matrix (Fin n) (Fin n) ℝ) : dW G A n = 1 := by
  rw [dW, det_isEmpty, Real.sqrt_one]

theorem gramWedgeNorm_zero_mul_sqrt_det {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    dW G A 0 * √G.det = |A.det| := by
  have e : rowsFrom A 0 * G⁻¹ * (rowsFrom A 0)ᵀ = (A * G⁻¹ * Aᵀ).submatrix (dEquiv n) (dEquiv n) := by
    ext i j; simp [rowsFrom, mul_apply, dEquiv]
  have h0 := hG.det_pos
  rw [dW, e, det_submatrix_equiv_self, ← Real.sqrt_mul' _ h0.le, ← Real.sqrt_sq_eq_abs]
  congr 1
  rw [det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

theorem dW_last_eq_sqrt_dotProduct (G A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (hi : i.1 + 1 = n) :
    dW G A i = √(A i ⬝ᵥ G⁻¹ *ᵥ A i) := by
  have := subsingleton_fin_last hi
  rw [dW, det_eq_elem_of_subsingleton _ ⟨i, le_rfl⟩, dotProduct_mulVec]
  congr 1

theorem abs_det_minor_le_mul_dW {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (A : Matrix (Fin n) (Fin n) ℝ)
    {l : ℝ} (hl : 1 ≤ l) (hGl : entrySupNorm G ≤ l ^ 2) (k : Fin n) (s : {i : Fin n // k.1 ≤ i.1} → Fin n) :
    |((rowsFrom A k).submatrix id s).det| ≤ (n * l) ^ n * n.factorial * dW G A k := by
  refine (d_minor_le_gram _ G hG (by linarith) hGl s).trans ?_
  have h1 : Fintype.card {i : Fin n // k.1 ≤ i.1} ≤ n := by
    simpa using Fintype.card_subtype_le fun i : Fin n => k.1 ≤ i.1
  have h2 : (1 : ℝ) ≤ n := by have := k.2; exact_mod_cast (by omega : 1 ≤ n)
  rw [Fintype.card_fin, dW]
  gcongr
  exact one_le_mul_of_one_le_of_one_le h2 hl

theorem d_sqrt_det_le {G : Matrix (Fin n) (Fin n) ℝ} {l : ℝ} (hl : 0 ≤ l) (hGl : entrySupNorm G ≤ l ^ 2) :
    √G.det ≤ n.factorial * l ^ n := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := G) (x := l ^ 2)
    fun i j => (d_le_entrySupNorm G i j).trans hGl
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.sqrt_le_left (by positivity)]
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  refine (le_abs_self _).trans (h.trans ?_)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  gcongr
  exact le_self_pow₀ hf two_ne_zero

variable {F : Type} [Field F] [NumberField F] {c c' : Matrix (Fin n) (Fin n) F} {T : ℕ}
  {g : ArchimedeanComponent₃ F n} {a : Matrix (Fin n) (Fin n) F}

def dTau (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (a : Matrix (Fin n) (Fin n) F) :
    ℝ := ∏ σ : RPl F, ∏ i, max (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹

omit [NumberField F] in
theorem d_map_det (σ : RPl F) {m : Type} [Fintype m] [DecidableEq m] (a : Matrix m m F) :
    (a.map σ).det = σ a.det := (RingHom.map_det σ a).symm

omit [NumberField F] in
theorem d_wedgeR_pos {σ : RPl F} (hG : (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) (k : ℕ) :
    0 < wedgeR c c' T g σ a k := gramWedgeNorm_pos hG (by rw [d_map_det]; simpa using ha) k

omit [NumberField F] in
theorem realTorusAbs_pos {σ : RPl F} (hG : (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) (i : Fin n) :
    0 < realTorusAbs c c' T g σ a i := div_pos (d_wedgeR_pos hG ha _) (d_wedgeR_pos hG ha _)

omit [NumberField F] in
theorem one_le_prod_max_realTorusAbs_inv {σ : RPl F} (hG : (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) :
    1 ≤ ∏ i, max (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹ :=
  Finset.one_le_prod₀ fun i _ => d_one_le_max (realTorusAbs_pos hG ha i)

theorem d_one_le_tau (hG : ∀ σ, (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) :
    1 ≤ dTau c c' T g a := Finset.one_le_prod₀ fun σ _ => one_le_prod_max_realTorusAbs_inv (hG σ) ha

omit [NumberField F] in
theorem d_wedgeR_le {σ : RPl F} (hG : (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) {k : ℕ}
    (hk : k ≤ n) :
    wedgeR c c' T g σ a k ≤ ∏ i, max (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹ :=
  le_prod_of_div_succ_le (wedgeR c c' T g σ a) (fun j _ => d_wedgeR_pos hG ha j) (dW_self_eq_one _ _) hk _
    (fun i => d_one_le_max (realTorusAbs_pos hG ha i)) fun _ => le_max_left _ _

theorem d_minor_le_tau (hG : ∀ σ, (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) {l : ℝ} (hl : 1 ≤ l)
    (hGl : ∀ σ, entrySupNorm (gram c c' T g σ) ≤ l ^ 2) (σ : RPl F) (k : Fin n)
    (s : {i : Fin n // k.1 ≤ i.1} → Fin n) :
    |σ ((rowsFrom a k).submatrix id s).det| ≤ (n * l) ^ n * n.factorial * dTau c c' T g a := by
  classical
  rw [← d_map_det]
  refine (abs_det_minor_le_mul_dW (hG σ) (a.map σ) hl (hGl σ) k s).trans ?_
  gcongr
  refine (d_wedgeR_le (hG σ) ha k.2.le).trans ?_
  rw [dTau, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_prod_max_realTorusAbs_inv (hG σ) ha))
    (Finset.one_le_prod₀ fun τ _ => one_le_prod_max_realTorusAbs_inv (hG τ) ha)

theorem d_htT_pos (hG : ∀ σ, (gram c c' T g σ).PosDef) : 0 < htT c c' T g :=
  Finset.prod_pos fun σ _ => Real.sqrt_pos.2 (hG σ).det_pos

theorem d_det_tau (hG : ∀ σ, (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) :
    ∏ σ : RPl F, |σ a.det| ≤ dTau c c' T g a * htT c c' T g ∧
      htT c c' T g ≤ dTau c c' T g a * ∏ σ : RPl F, |σ a.det| := by
  have e : ∀ σ : RPl F, |σ a.det| = wedgeR c c' T g σ a 0 * √(gram c c' T g σ).det := fun σ => by
    rw [← d_map_det, ← gramWedgeNorm_zero_mul_sqrt_det (hG σ)]; rfl
  simp only [dTau, htT, ← Finset.prod_mul_distrib]
  refine ⟨Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun σ _ => ?_,
    Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun σ _ => ?_⟩
  · rw [e]; gcongr; exact d_wedgeR_le (hG σ) ha (Nat.zero_le _)
  · rw [e, ← mul_assoc]
    refine le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_
    rw [zero_term_eq_prod_div_succ (wedgeR c c' T g σ a) (fun j _ => d_wedgeR_pos (hG σ) ha j) (dW_self_eq_one _ _),
      ← Finset.prod_mul_distrib]
    refine Finset.one_le_prod₀ fun i _ => ?_
    have := realTorusAbs_pos (hG σ) ha i
    change 1 ≤ _ * realTorusAbs c c' T g σ a i
    rw [← div_le_iff₀ this, one_div]; exact le_max_right _ _

theorem d_htT_le [IsTotallyReal F] {l : ℝ} (hl : 0 ≤ l)
    (hGl : ∀ σ, entrySupNorm (gram c c' T g σ) ≤ l ^ 2) :
    htT c c' T g ≤ (n.factorial * l ^ n) ^ Module.finrank ℚ F := by
  rw [← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun σ _ => d_sqrt_det_le hl (hGl σ)

theorem archimedeanBracket_ge_one (y : Fin n → F) : 1 ≤ archimedeanBracket c c' T g y :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem d_w_le (hG : ∀ σ, (gram c c' T g σ).PosDef) (ha : a.det ≠ 0) (κ' A' : ℝ) (i₀ : Fin n)
    (hi₀ : i₀.1 + 1 = n) :
    ∏ σ : RPl F, ∏ i : Fin n, (realTorusAbs c c' T g σ a i ^ (n - i.1) *
        min (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹ ^ κ' *
        if i.1 + 1 = n then (1 + realTorusAbs c c' T g σ a i) ^ (-A') else 1) ≤
      dTau c c' T g a ^ ((n : ℝ) - κ') * archimedeanBracket c c' T g (a i₀) ^ (-A') := by
  have hm : ∀ σ i, 0 ≤ max (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹ := fun σ i =>
    zero_le_one.trans (d_one_le_max (realTorusAbs_pos (hG σ) ha i))
  rw [dTau, archimedeanBracket, ← Real.finsetProd_rpow _ _ fun σ _ => Finset.prod_nonneg fun i _ => hm σ i,
    ← Real.finsetProd_rpow _ (fun σ => 1 + realPlaceEuclideanNorm c c' T g (a i₀) σ) fun σ _ => add_nonneg zero_le_one (Real.sqrt_nonneg _),
    ← Finset.prod_mul_distrib]
  have hp : ∀ σ i, 0 ≤ (if i.1 + 1 = n then (1 + realTorusAbs c c' T g σ a i) ^ (-A') else 1) := by
    intro σ i; have := realTorusAbs_pos (hG σ) ha i; split_ifs <;> positivity
  have hq : ∀ σ (i : Fin n), 0 ≤ realTorusAbs c c' T g σ a i ^ (n - i.1) *
        min (realTorusAbs c c' T g σ a i) (realTorusAbs c c' T g σ a i)⁻¹ ^ κ' := by
    intro σ i; have := realTorusAbs_pos (hG σ) ha i; positivity
  refine Finset.prod_le_prod₀ (fun σ _ => Finset.prod_nonneg fun i _ => mul_nonneg (hq σ i) (hp σ i))
    fun σ _ => ?_
  rw [Finset.prod_mul_distrib, ← Real.finsetProd_rpow _ _ fun i _ => hm σ i]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => hq σ i) fun i _ => ?_) (le_of_eq ?_)
    (Finset.prod_nonneg fun i _ => hp σ i)
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hm σ i) _)
  · have t0 := realTorusAbs_pos (hG σ) ha i
    have t1 := d_one_le_max t0
    generalize realTorusAbs c c' T g σ a i = t at t0 t1
    have e : min t t⁻¹ = (max t t⁻¹)⁻¹ := by
      rcases le_total t t⁻¹ with h | h <;> simp [h]
    rw [e, Real.rpow_sub (by positivity), Real.inv_rpow (by positivity), Real.rpow_natCast,
      div_eq_mul_inv]
    gcongr
    exact (pow_le_pow_left₀ t0.le (le_max_left _ _) _).trans (pow_le_pow_right₀ t1 (by omega))
  · rw [Finset.prod_eq_single i₀ (fun i _ hi => if_neg fun h => hi (Fin.ext (by omega))) (by simp),
      if_pos hi₀, realTorusAbs, hi₀]
    have e1 : wedgeR c c' T g σ a n = 1 := dW_self_eq_one _ _
    have e2 : wedgeR c c' T g σ a i₀ = realPlaceEuclideanNorm c c' T g (a i₀) σ := dW_last_eq_sqrt_dotProduct _ _ i₀ hi₀
    rw [e1, e2, div_one]
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem mul_le_of_exponent_bounds {w I Cw K CW V x τ H l D f β M h c₁ Fn ς κ' b₁ r m b : ℝ} {n k : ℕ}
    (hCw : 0 ≤ Cw) (hK : 0 ≤ K) (hCW : 0 ≤ CW) (hV : 0 < V) (hx : 0 < x) (hτ : 1 ≤ τ) (hH : 0 < H)
    (hl : 1 ≤ l) (hD : 0 < D) (hf : 0 < f) (hβ : 0 ≤ β) (hς : 0 ≤ ς) (hb₁ : 0 ≤ b₁) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (hF : 1 ≤ Fn) (hI0 : 0 ≤ I) (hc₁ : 1 ≤ c₁) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hw : w ≤ Cw * (τ ^ ((n : ℝ) - κ') * β)) (hI : I ≤ K * V ^ ς * x ^ (ς + r) * (CW * Fn ^ b₁))
    (h1 : x ≤ D * τ / H) (h2 : x⁻¹ ≤ D * τ * H) (h3 : H ≤ f * l ^ k) (h4 : Fn ≤ l ^ (2 * k) * x⁻¹)
    (h5 : M ≤ l ^ n) (h6 : h ≤ c₁ * l ^ n * τ) (hκ : ς + (n + b₁ + m) ≤ κ')
    (hb : 2 * k * r + 3 * k * b₁ + 2 * n * m ≤ b) :
    w * I ≤ (Cw * K * CW * D ^ ς * (D * f) ^ b₁ * (2 * c₁) ^ m) * (V / H) ^ ς * l ^ b * β *
      (1 + M * h) ^ (-m) := by
  have l0 : 0 < l := by linarith
  have τ0 : 0 < τ := by linarith
  have a1 : x ^ ς ≤ D ^ ς * τ ^ ς / H ^ ς := by
    rw [← Real.mul_rpow hD.le τ0.le, ← Real.div_rpow (by positivity) hH.le]; gcongr
  have a2 : x ^ r ≤ l ^ (2 * k * r) := by
    have : x ≤ l ^ (2 * k) := by
      have := hF.trans h4
      rwa [← div_eq_mul_inv, le_div_iff₀ hx, one_mul] at this
    rw [show (2 * k * r : ℝ) = ((2 * k : ℕ) : ℝ) * r by push_cast; ring, Real.rpow_natCast_mul l0.le]
    gcongr
  have a3 : Fn ^ b₁ ≤ (D * f) ^ b₁ * l ^ (3 * k * b₁) * τ ^ b₁ := by
    rw [show (3 * k * b₁ : ℝ) = ((3 * k : ℕ) : ℝ) * b₁ by push_cast; ring,
      Real.rpow_natCast_mul l0.le, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    calc Fn ≤ l ^ (2 * k) * (D * τ * (f * l ^ k)) := h4.trans (by
          gcongr; exact h2.trans (by gcongr))
      _ = _ := by ring
  have a4 : τ ^ (-m) ≤ (2 * c₁) ^ m * l ^ (2 * n * m) * (1 + M * h) ^ (-m) := by
    have p1 : 1 ≤ c₁ * l ^ (2 * n) * τ := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hc₁ (one_le_pow₀ hl)) hτ
    have p2 : M * h ≤ c₁ * l ^ (2 * n) * τ := by
      calc M * h ≤ l ^ n * (c₁ * l ^ n * τ) := by gcongr
        _ = _ := by ring
    have p3 : (1 + M * h) ^ m ≤ (2 * c₁ * l ^ (2 * n) * τ) ^ m := by gcongr; linarith
    rw [Real.mul_rpow (by positivity) τ0.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul l0.le] at p3
    push_cast at p3
    rw [Real.rpow_neg τ0.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm (τ ^ m)]
    exact p3
  have a5 : τ ^ ((n : ℝ) - κ') * τ ^ ς * τ ^ b₁ ≤ τ ^ (-m) := by
    rw [← Real.rpow_add τ0, ← Real.rpow_add τ0]
    exact Real.rpow_le_rpow_of_exponent_le hτ (by linarith)
  have a6 : l ^ (2 * k * r) * l ^ (3 * k * b₁) * l ^ (2 * n * m) ≤ l ^ b := by
    rw [← Real.rpow_add l0, ← Real.rpow_add l0]
    exact Real.rpow_le_rpow_of_exponent_le hl hb
  rw [Real.rpow_add hx] at hI
  calc w * I ≤ (Cw * (τ ^ ((n : ℝ) - κ') * β)) * (K * V ^ ς * (D ^ ς * τ ^ ς / H ^ ς * l ^ (2 * k * r))
        * (CW * ((D * f) ^ b₁ * l ^ (3 * k * b₁) * τ ^ b₁))) :=
        mul_le_mul hw (hI.trans (by gcongr)) hI0 (by positivity)
    _ = (Cw * K * CW * D ^ ς * (D * f) ^ b₁) * (V ^ ς / H ^ ς) * β *
        (l ^ (2 * k * r) * l ^ (3 * k * b₁)) * (τ ^ ((n : ℝ) - κ') * τ ^ ς * τ ^ b₁) := by ring
    _ ≤ (Cw * K * CW * D ^ ς * (D * f) ^ b₁) * (V ^ ς / H ^ ς) * β *
        (l ^ (2 * k * r) * l ^ (3 * k * b₁)) *
        ((2 * c₁) ^ m * l ^ (2 * n * m) * (1 + M * h) ^ (-m)) := by
        exact mul_le_mul_of_nonneg_left (a5.trans a4) (by positivity)
    _ = (Cw * K * CW * D ^ ς * (D * f) ^ b₁ * (2 * c₁) ^ m) * (V ^ ς / H ^ ς) *
        (l ^ (2 * k * r) * l ^ (3 * k * b₁) * l ^ (2 * n * m)) * β * (1 + M * h) ^ (-m) := by ring
    _ ≤ _ := by rw [Real.div_rpow hV.le hH.le]; gcongr

variable {F : Type} [Field F] [NumberField F]

abbrev dIdx (n : ℕ) : Type := Σ k : Fin n, ({i : Fin n // k.1 ≤ i.1} → Fin n)
def dMin {n : ℕ} (a : Matrix (Fin n) (Fin n) F) (x : dIdx n) : F :=
  ((rowsFrom a x.1).submatrix id x.2).det
def dPsi {ι : Type} [Fintype ι] (M : ℕ) (t : ℝ) : (ι → F) → ℝ :=
  Set.indicator {y | ∀ i, ∃ a : 𝓞 F, (a : F) = M * y i}
    fun y => (1 + M * ‖(fun i (σ : RPl F) => σ (y i) : ι → RPl F → ℝ)‖) ^ (-t)

theorem dPsi_nonneg {ι : Type} [Fintype ι] (M : ℕ) (t : ℝ) (y : ι → F) : 0 ≤ dPsi M t y :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

theorem d_sum [IsTotallyReal F] (ι : Type) [Fintype ι] {t : ℝ}
    (ht : (Fintype.card ι * Module.finrank ℚ F : ℝ) < t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      ∀ (α : Type) (f : α → ι → F), Function.Injective f →
        Summable (fun a => dPsi M t (f a)) ∧ ∑' a, dPsi M t (f a) ≤ C := by
  obtain ⟨C, hC, h⟩ := tsum_lattice_le (F := F) ι ht
  refine ⟨C, hC, fun M hM α f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h M hM
  have h3 : Summable (dPsi (F := F) (ι := ι) M t) := summable_subtype_iff_indicator.1 h1
  refine ⟨h3.comp_injective hf, (tsum_comp_le_tsum_of_inj h3 (dPsi_nonneg M t) hf).trans ?_⟩
  unfold dPsi
  rw [← tsum_subtype]
  exact h2

theorem d_S_part (S : Finset (FinitePrime F)) {x : F} (hx : x ≠ 0) {C : ℝ}
    (h : ∀ v ∈ S, C⁻¹ ≤ finitePlaceAbs₂ v x ∧ finitePlaceAbs₂ v x ≤ C) :
    ∏ v ∈ S, finitePlaceAbs₂ v x ≤ max 1 C ^ S.card ∧ (∏ v ∈ S, finitePlaceAbs₂ v x)⁻¹ ≤ max 1 C ^ S.card := by
  rw [← Finset.prod_const, ← Finset.prod_inv_distrib]
  refine ⟨Finset.prod_le_prod₀ (fun v _ => finitePlaceAbs₂_nonneg _ _) fun v hv => le_max_of_le_right (h v hv).2,
    Finset.prod_le_prod₀ (fun v _ => inv_nonneg.2 (finitePlaceAbs₂_nonneg _ _)) fun v hv =>
      le_max_of_le_right ?_⟩
  exact inv_le_of_inv_le₀ ((finitePlaceAbs₂_pos v hx).trans_le (h v hv).2) (h v hv).1

theorem d_x_bounds {P s x D τ H : ℝ} (hP : 0 < P) (hs : 0 < s) (hx : 0 < x) (hH : 0 < H)
    (h : P * s * x = 1) (h1 : s ≤ D) (h2 : s⁻¹ ≤ D) (h3 : P ≤ τ * H) (h4 : H ≤ τ * P) :
    x ≤ D * τ / H ∧ x⁻¹ ≤ D * τ * H := by
  have hτ : 0 < τ := (mul_pos_iff_of_pos_right hH).1 (hP.trans_le h3)
  have hD := hs.trans_le h1
  constructor
  · rw [le_div_iff₀ hH]
    have e : x * (τ * P) = s⁻¹ * τ := by field_simp; linear_combination h
    calc x * H ≤ x * (τ * P) := by gcongr
      _ ≤ _ := by rw [e]; gcongr
  · have e : x⁻¹ = s * P := by field_simp; linear_combination -h
    rw [e, mul_assoc]; gcongr
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

def dTerm (se : Series F n 𝓛 P) (S : Finset (FinitePrime F)) (pa : Params F n P) (e ς : ℝ)
    (L : 𝓛) (T : ℕ) (a : Matrix (Fin n) (Fin n) F) (p : P) : ℂ :=
  se.w L T a p * ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, dJ n e ς se.Γ (fun t => se.W L t a)
    (finiteAbsOutside S a.det) (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) t)

theorem d_coef_eq (se : Series F n 𝓛 P) (pa : Params F n P) (e ς : ℝ) (L : 𝓛) (T : ℕ)
    (y : Fin n → F) (p : P) : se.coef S pa e ς L T y p =
      ∑' a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y}, dTerm se S pa e ς L T a p :=
  rfl

def dm (n d : ℕ) : ℝ := Fintype.card (dIdx n) * d + 1
def db (n d : ℕ) (b₁ : ℝ) : ℝ :=
  (2 * (n * d : ℕ) * (1 + n / 2) + 3 * (n * d : ℕ) * b₁ + 2 * n * dm n d) + (n + b₁ + dm n d) +
    n

theorem zero_le_dm (n d : ℕ) : 0 ≤ dm n d := by unfold dm; positivity

theorem d_term [IsTotallyReal F] {fr : Frames S n 𝓛} {pa : Params F n P} {se : Series F n 𝓛 P}
    {b₁ κ' ς e : ℝ} (hn : 1 ≤ n) (hb₁ : 0 ≤ b₁) (hς : 0 ≤ ς) (he : e = 1 ∨ e = -1)
    (hκ : ς + db n (Module.finrank ℚ F) b₁ ≤ κ') (hB : se.Bounds fr pa b₁ κ')
    (hG : ∀ L T p σ, 1 ≤ T → (gram (fr.c L) (fr.c' L) T (pa.g p) σ).PosDef)
    {A' : ℝ} (hA : 0 ≤ A') : ∃ (C : ℝ) (E : ℕ), 0 ≤ C ∧ 1 ≤ E ∧
      ∀ L T (q : ℕ) y p (l : ℝ), IsPrimeToExceptionalSet S T → 1 ≤ q → (∀ j, (q : F) * y j ∈ SIntegerRing₂ S) →
      ((E * q : ℕ) : ℝ) ≤ l → (∀ σ, entrySupNorm (gram (fr.c L) (fr.c' L) T (pa.g p) σ) ≤ l ^ 2) →
      ∀ a ∈ se.reps, (∀ i : Fin n, i.1 + 1 = n → a i = y) →
      ‖dTerm se S pa e ς L T a p‖ ≤ C * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F)) ^ e /
        htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * l ^ db n (Module.finrank ℚ F) b₁ *
        archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-A') *
        dPsi ((E * q) ^ n) (dm n (Module.finrank ℚ F)) (dMin a) := by
  obtain ⟨CΓ, m, hΓ⟩ := hB.Γ_growth
  obtain ⟨Cv, hCv, hsupp⟩ := hB.W1_supp
  obtain ⟨CW, hW⟩ := hB.W1_size
  obtain ⟨C₂, hS⟩ := hB.W2_S
  obtain ⟨Cw, hw⟩ := hB.W2_inf A' hA
  obtain ⟨K, hK, hI⟩ := d_int_le n ς he hΓ
  obtain ⟨E, hE, hfin⟩ := d_fin S n Cv hCv C₂
  set d := Module.finrank ℚ F with hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨|Cw| * K * |CW| * (max 1 C₂ ^ S.card) ^ ς * (max 1 C₂ ^ S.card * n.factorial ^ d) ^ b₁ *
    (2 * (n ^ n * n.factorial)) ^ dm n d, E, by positivity, hE,
    fun L T q y p l hT hq hy hl hGl a ha hay => ?_⟩
  have hT1 := hT.one_le
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  have hU : 0 < pa.u p / (T : ℝ) ^ (n * d) := div_pos (pa.u_pos p) (by positivity)
  have hG' := fun σ => hG L T p σ hT1
  have hH := d_htT_pos hG'
  have hN : 1 ≤ E * q := Nat.mul_pos hE hq
  have hl1 : 1 ≤ l := le_trans (by exact_mod_cast hN) hl
  have hβ := archimedeanBracket_ge_one (c := fr.c L) (c' := fr.c' L) (T := T) (g := pa.g p) y
  have hψ := dPsi_nonneg ((E * q) ^ n) (dm n d) (dMin a)
  by_cases h0 : dTerm se S pa e ς L T a p = 0
  · rw [h0, norm_zero]; positivity
  have hw0 : se.w L T a p ≠ 0 := left_ne_zero_of_mul h0
  obtain ⟨t₀, ht₀⟩ : ∃ t, se.W L t a ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [dTerm, dJ, h])
  have hdet := hB.reps_unit a ha
  have hSa := hS L T p a ha hT hw0
  obtain ⟨hlat, hF⟩ := hfin q hq a hdet (hsupp L t₀ a ha ht₀) (fun v hv k hk => (hSa v hv k hk).2)
    fun i hi j => by rw [hay i hi]; exact hy j
  have hx := finiteAbsOutside_pos (S := S) hdet
  have hτ := d_one_le_tau hG' hdet
  obtain ⟨s1, s2⟩ := d_S_part S hdet (C := C₂) fun v hv => by
    rw [← d_wedgeF_zero]; exact hSa v hv 0 hn
  obtain ⟨x1, x2⟩ := d_x_bounds (Finset.prod_pos fun σ _ => abs_pos.2 (by simpa using hdet))
    (Finset.prod_pos fun v _ => finitePlaceAbs₂_pos v hdet) hx hH (product_formula S hdet) s1 s2
    (d_det_tau hG' hdet).1 (d_det_tau hG' hdet).2
  have hF1 := d_one_le_dFin S hdet
  have hI' := hI (fun t => se.W L t a) (|CW| * dFin S a ^ b₁) _ _ (fun t => (hW L t a ha).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (zero_le_one.trans hF1) _))) hx hU
  have hw' := hw L T p a ha hT
  have hw2 := d_w_le hG' hdet κ' A' ⟨n - 1, by omega⟩ (by simp; omega)
  rw [hay _ (by simp; omega)] at hw2
  have hw3 : ‖se.w L T a p‖ ≤ |Cw| * (dTau (fr.c L) (fr.c' L) T (pa.g p) a ^ ((n : ℝ) - κ') *
      archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-A')) := by
    refine hw'.trans (mul_le_mul (le_abs_self _) hw2 (Finset.prod_nonneg fun σ _ =>
      Finset.prod_nonneg fun i _ => ?_) (abs_nonneg _))
    have := realTorusAbs_pos (hG' σ) hdet i
    split_ifs <;> positivity
  rw [dPsi, Set.indicator_of_mem (show dMin a ∈ {y : dIdx n → F | ∀ i, ∃ a : 𝓞 F,
    (a : F) = ((E * q) ^ n : ℕ) * y i} from fun x => hlat x.1 x.2), dTerm, norm_mul]
  rw [add_assoc] at hI'
  have hm := zero_le_dm n d
  refine mul_le_of_exponent_bounds (k := n * d) (abs_nonneg _) hK (abs_nonneg _) (Real.rpow_pos_of_pos hU _) hx hτ hH
    hl1 (by positivity) (by positivity) (by positivity) hς hb₁ (by positivity) hm hF1
    (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') hf) (by positivity)
    (norm_nonneg _) hw3 hI' x1 x2 ?_ ?_ ?_ ?_ ?_ ?_
  · refine (d_htT_le (by linarith) hGl).trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul]
  · refine hF.trans ?_
    rw [← pow_mul, mul_assoc]
    gcongr
  · push_cast at hl ⊢; gcongr
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    refine (d_minor_le_tau hG' hdet hl1 hGl σ x.1 x.2).trans (le_of_eq ?_)
    ring
  · have : (0 : ℝ) ≤ 2 * (n * d : ℕ) * (1 + n / 2) + 3 * (n * d : ℕ) * b₁ + 2 * n * dm n d := by
      positivity
    unfold db at hκ; linarith
  · unfold db; linarith
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem d_inj {fr : Frames S n 𝓛} {pa : Params F n P} {se : Series F n 𝓛 P} {b₁ κ' : ℝ}
    (hB : se.Bounds fr pa b₁ κ') (y : Fin n → F) : Function.Injective
      fun a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y} => dMin a.1 := by
  intro a a' h
  obtain ⟨ν, h1, h2, h3⟩ := d_coset a.1 a'.1 (hB.reps_unit _ a.2.1) fun k s =>
    (congrFun h ⟨k, s⟩).symm
  exact Subtype.ext (hB.reps_ineq _ a.2.1 _ a'.2.1 ν h1 h2 h3).symm

theorem d_term_cont {fr : Frames S n 𝓛} {pa : Params F n P} {se : Series F n 𝓛 P} {b₁ κ' ς e : ℝ}
    (he : e = 1 ∨ e = -1) (hB : se.Bounds fr pa b₁ κ') (L : 𝓛) {T : ℕ} (hT : 1 ≤ T)
    {a : Matrix (Fin n) (Fin n) F} (ha : a ∈ se.reps) : Continuous (dTerm se S pa e ς L T a) := by
  obtain ⟨CΓ, m, hΓ⟩ := hB.Γ_growth
  obtain ⟨CW, hW⟩ := hB.W1_size
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine (hB.w_cont L T a).mul (continuous_const.mul (continuous_iff_continuousAt.2 fun p => ?_))
  exact ContinuousAt.comp (f := fun p => pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F))
    (d_int_cont n ς he hΓ (fun t => hW L t a ha) (finiteAbsOutside_pos (hB.reps_unit a ha)) hB.Γ_cont
      (hB.W_cont L a) (div_pos (pa.u_pos p) (by positivity)))
    (pa.u_cont.div_const _).continuousAt

theorem d_common_den (y : Fin n → F) : ∃ q : ℕ, 1 ≤ q ∧ ∀ j, (q : F) * y j ∈ SIntegerRing₂ S := by
  choose m hm z hz using fun j => exists_den (y j)
  refine ⟨∏ j, m j, Finset.one_le_prod' fun j _ => hm j, fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Nat.cast_mul, mul_assoc, ← hz]
  exact mul_mem (natCast_mem _ _) (coe_ringOfIntegers_mem_sIntegerRing _)

theorem d_loc {u T c₀ C g H Λ e : ℝ} {k : ℕ} (he : e = 1 ∨ e = -1) (hu : 0 < u) (hT : 1 ≤ T)
    (hc : 0 < c₀) (hC : 0 ≤ C) (hg : 0 ≤ g) (hH : 0 < H) (h : c₀ ≤ C * g ^ k * T ^ k * H)
    (h1 : g + u + u⁻¹ ≤ Λ) : (u / T ^ k) ^ e / H ≤ Λ * T ^ k * (C * Λ ^ k * T ^ k / c₀) := by
  have hu' := inv_pos.2 hu
  have hTk : 1 ≤ T ^ k := one_le_pow₀ hT
  have hΛ : 0 < Λ := by linarith
  rw [div_eq_mul_inv _ H]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rcases he with rfl | rfl
    · rw [Real.rpow_one]
      exact (div_le_self hu.le hTk).trans
        ((by linarith : u ≤ Λ).trans (le_mul_of_one_le_right hΛ.le hTk))
    · rw [Real.rpow_neg_one, inv_div, div_eq_inv_mul]; gcongr; linarith
  · rw [le_div_iff₀ hc, inv_mul_le_iff₀ hH, mul_comm]
    refine h.trans ?_
    gcongr; linarith

theorem lemma42 (h41 : StLemma41) (hz : StSzCont) : StLemma42 := by
  intro n d b₁ hn hb₁
  have hdb : 0 ≤ db n d b₁ := by have := zero_le_dm n d; unfold db; positivity
  refine ⟨db n d b₁, hdb, fun ς κ' e hς hκ he F _ _ _ S hd 𝓛 P _ fr pa se hB => ?_⟩
  subst hd
  obtain ⟨c₀, C₁, h1⟩ := h41 F S n 𝓛 fr hn
  have hc₀ := h1.c₀_pos
  have hC₁ := h1.one_le_C
  have hG : ∀ L T p σ, 1 ≤ T → (gram (fr.c L) (fr.c' L) T (pa.g p) σ).PosDef :=
    fun L T p σ hT => h1.gram_pos L T _ σ hT (pa.g_unit p)
  have hg : ∀ p, c₀ ≤ gnorm (pa.g p) := fun p => h1.gnorm_ge _ (pa.g_unit p)
  obtain ⟨Cs, hCs, hsum⟩ := d_sum (F := F) (dIdx n) (t := dm n (Module.finrank ℚ F))
    (by unfold dm; linarith)
  refine ⟨fun L T y hT => ?_, ?_, fun A' hA => ?_⟩
  · obtain ⟨C, E, hC, hE, h⟩ := d_term hn hb₁ hς he hκ hB hG le_rfl
    obtain ⟨q, hq, hy⟩ := d_common_den (S := S) y
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have hs : {p | pa.parameterSizeBound p < pa.parameterSizeBound p₀ + 1} ∈ nhds p₀ :=
      (hz F n P pa).1.continuousAt.eventually (gt_mem_nhds (by simp))
    generalize pa.parameterSizeBound p₀ + 1 = Λ at hs
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.one_le
    have hH := h1.H_ge L
    have hH0 := hc₀.trans_le hH
    obtain ⟨hs1, -⟩ := hsum ((E * q) ^ n) (Nat.one_le_pow _ _ (Nat.mul_pos hE hq)) _ _ (d_inj hB y)
    refine ContinuousOn.continuousAt ?_ hs
    simp only [funext (d_coef_eq se pa e ς L T y)]
    refine continuousOn_tsum (fun a => (d_term_cont he hB L hT.one_le a.2.1).continuousOn)
      (hs1.mul_left (C * (Λ * T ^ (n * Module.finrank ℚ F) * (C₁ * Λ ^ (n * Module.finrank ℚ F) *
        T ^ (n * Module.finrank ℚ F) / c₀)) ^ ς * ((E * q : ℕ) + C₁ * htH (fr.c L) (fr.c' L) * T * Λ) ^
          db n (Module.finrank ℚ F) b₁)) fun a p hp => ?_
    have hp' : gnorm (pa.g p) + pa.u p + (pa.u p)⁻¹ ≤ Λ := le_of_lt hp
    have hu := pa.u_pos p
    have hu' := inv_pos.2 hu
    have hg0 := hc₀.trans_le (hg p)
    have hΛ : 0 < Λ := by linarith
    refine (h L T q y p ((E * q : ℕ) + C₁ * htH (fr.c L) (fr.c' L) * T * Λ) hT hq hy
      (le_add_of_nonneg_right (by positivity)) (fun σ => (h1.gram_le L T _ σ hT.one_le
        (pa.g_unit p)).1.trans ?_) a a.2.1 a.2.2).trans ?_
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr; linarith
    · rw [neg_zero, Real.rpow_zero, mul_one]
      have := dPsi_nonneg ((E * q) ^ n) (dm n (Module.finrank ℚ F)) (dMin a.1)
      have hH' := d_htT_pos fun σ => hG L T p σ hT.one_le
      gcongr
      exact d_loc he hu hT1 hc₀ (by linarith) hg0.le hH' (hH.trans
        ((h1.H_le_A L T hT.one_le).trans (h1.A_le_T L T _ hT.one_le (pa.g_unit p)))) hp'
  · obtain ⟨C₂, hS⟩ := hB.W2_S
    refine ⟨C₂, fun L T y p hT hc => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y},
        dTerm se S pa e ς L T a p ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (by rw [d_coef_eq]; simp [h])
    have hi : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by simp; omega
    have hy := a.2.2 _ hi
    refine ⟨fun h0 => hB.reps_unit _ a.2.1 (det_eq_zero_of_row_eq_zero ⟨n - 1, by omega⟩
      fun j => by rw [hy, h0]; rfl), fun v hv i => ?_⟩
    rw [← hy]
    exact (d_wedgeF_last_ge v _ _ i hi).trans
      (hS L T p a a.2.1 hT (left_ne_zero_of_mul ha) v hv _ (by simp; omega)).2
  · obtain ⟨C, E, hC, hE, h⟩ := d_term hn hb₁ hς he hκ hB hG hA
    refine ⟨C * (E * (C₁ + (c₀ ^ 2)⁻¹)) ^ db n (Module.finrank ℚ F) b₁ * Cs,
      fun L T 𝔮 y p hT h𝔮 hy => ?_⟩
    have hq' := one_le_absNorm h𝔮
    have hq : 1 ≤ Ideal.absNorm 𝔮 := by exact_mod_cast hq'
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.one_le
    have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hH := h1.H_ge L
    have hH0 := hc₀.trans_le hH
    have hgp := hg p
    have hg0 := hc₀.trans_le hgp
    have hTd : (T : ℝ) ≤ T ^ Module.finrank ℚ F :=
      le_self_pow₀ hT1 (by have := finrank_pos' (F := F); omega)
    have hQ0 : 0 < cellHeightBound fr pa L T 𝔮 p := by unfold cellHeightBound; positivity
    have hQ1 : (Ideal.absNorm 𝔮 : ℝ) ≤ (c₀ ^ 2)⁻¹ * cellHeightBound fr pa L T 𝔮 p := by
      rw [le_inv_mul_iff₀ (by positivity), cellHeightBound]
      calc _ = c₀ * 1 * (Ideal.absNorm 𝔮 : ℝ) * c₀ := by ring
        _ ≤ _ := by gcongr; exact hT1.trans hTd
    have hQ2 : htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p) ≤ cellHeightBound fr pa L T 𝔮 p := by
      rw [cellHeightBound]
      calc _ = htH (fr.c L) (fr.c' L) * T * 1 * gnorm (pa.g p) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨hs1, hs2⟩ := hsum ((E * Ideal.absNorm 𝔮) ^ n)
      (Nat.one_le_pow _ _ (Nat.mul_pos hE hq)) _ _ (d_inj hB y)
    have hb := fun a : {a // a ∈ se.reps ∧ ∀ i : Fin n, i.1 + 1 = n → a i = y} =>
      h L T (Ideal.absNorm 𝔮) y p (E * (C₁ + (c₀ ^ 2)⁻¹) * cellHeightBound fr pa L T 𝔮 p) hT hq
      (fun j => by simpa using hy _ (Ideal.absNorm_mem 𝔮) j)
      (by
        push_cast; rw [mul_assoc]; gcongr
        exact hQ1.trans (by gcongr; linarith))
      (fun σ => (h1.gram_le L T _ σ hT.one_le (pa.g_unit p)).1.trans (by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc _ = 1 * C₁ * (htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p)) := by ring
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity))) a a.2.1 a.2.2
    rw [d_coef_eq]
    refine (tsum_of_norm_bounded (hs1.hasSum.mul_left _) hb).trans ?_
    have hH' := d_htT_pos fun σ => hG L T p σ hT.one_le
    have hβ := archimedeanBracket_ge_one (c := fr.c L) (c' := fr.c' L) (T := T) (g := pa.g p) y
    have hu := pa.u_pos p
    refine (mul_le_mul_of_nonneg_left hs2 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hQ0.le]
    ring
end CellEstimates
end
end
