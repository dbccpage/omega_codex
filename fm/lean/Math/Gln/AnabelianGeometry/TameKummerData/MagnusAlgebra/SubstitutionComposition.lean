import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.SubstitutionCoefficients

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ μ : Type} [Fintype ι]

theorem ncSeries_subst_var [DecidableEq ι] (img : ι → NoncommPadicPowerSeries p κ) (c : ι) :
    subst img (var c) = aug (img c) := by
  funext w
  rw [subst_apply_eq_sum_wordProd_of_length_le img _ w (N := w.length + 1) (by omega), Finset.sum_eq_single [c]]
  · rw [show var c [c] = (1 : ℤ_[p]) by simp [var], one_mul]
    show mul (aug (img c)) one w = _
    rw [tr_mul_one]
  · intro u _ hu
    simp [var, hu]
  · intro h
    exact absurd (mem_words_iff_length_le.2 (by simp)) h
theorem ncSeries_subst_gen_aux [DecidableEq ι] (img : ι → NoncommPadicPowerSeries p κ) (c : ι) (h : img c [] = 1) :
    subst img (gen c) = img c := by
  show subst img (add one (var c)) = img c
  rw [ncSeries_subst_add_aux, magnusSubst_one, ncSeries_subst_var]
  funext w
  by_cases hw : w = []
  · subst hw
    simp [add, one, aug, h]
  · simp [add, one, aug, hw]
theorem subst_inv (img : ι → NoncommPadicPowerSeries p κ) {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) :
    subst img (inv f) = inv (subst img f) :=
  ncSeries_eq_inv_of_mul_eq_one_aux (by rw [ncSeries_subst_apply_nil_aux, hf]) (by rw [← ncSeries_subst_mul_aux, tr_inv_mul hf, magnusSubst_one])
theorem subst_prodL (img : ι → NoncommPadicPowerSeries p κ) (l : List (NoncommPadicPowerSeries p ι)) :
    subst img (prodL l) = prodL (l.map (subst img)) := by
  induction l with
  | nil => exact magnusSubst_one img
  | cons f l ih =>
    show subst img (mul f (prodL l)) = mul (subst img f) (prodL (l.map (subst img)))
    rw [ncSeries_subst_mul_aux, ih]
theorem aug_eq_add_smul_one {ν : Type} (g : NoncommPadicPowerSeries p ν) : aug g = add g (smul (-(g [])) one) := by
  funext u
  by_cases hu : u = []
  · subst hu
    simp [aug, add, smul, one]
  · simp [aug, add, smul, one, hu]
theorem subst_aug (img : ι → NoncommPadicPowerSeries p κ) (g : NoncommPadicPowerSeries p ι) : subst img (aug g) = aug (subst img g) := by
  rw [aug_eq_add_smul_one g, aug_eq_add_smul_one (subst img g), ncSeries_subst_apply_nil_aux, ncSeries_subst_add_aux, ncSeries_subst_smul_aux, magnusSubst_one]
theorem subst_npow (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) (n : ℕ) :
    subst img (npow f n) = npow (subst img f) n := by
  induction n with
  | zero => exact magnusSubst_one img
  | succ n ih =>
    show subst img (mul (npow f n) f) = mul (npow (subst img f) n) (subst img f)
    rw [ncSeries_subst_mul_aux, ih]
theorem npow_apply_eq_zero_of_length_lt {ν : Type} {h : NoncommPadicPowerSeries p ν} (hh : h [] = 0) (n : ℕ) (u : List ν)
    (hu : u.length < n) : npow h n u = 0 := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    show ∑ i ∈ Finset.range (u.length + 1), npow h n (u.take i) * h (u.drop i) = 0
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.lt_or_ge i u.length with hlt | hge
    · rw [ih _ (by simp; omega), zero_mul]
    · rw [List.drop_eq_nil_of_le hge, hh, mul_zero]
theorem sum_range_mul_npow_eq_of_length_le {ν : Type} {h : NoncommPadicPowerSeries p ν} (hh : h [] = 0) (c : ℕ → ℤ_[p]) (u : List ν)
    {M : ℕ} (hM : u.length ≤ M) :
    ∑ n ∈ Finset.range (u.length + 1), c n * npow h n u =
      ∑ n ∈ Finset.range (M + 1), c n * npow h n u := by
  apply Finset.sum_subset
  · intro n
    simp only [Finset.mem_range]
    omega
  · intro n hn hn'
    simp only [Finset.mem_range] at hn hn'
    rw [npow_apply_eq_zero_of_length_lt hh n u (by omega), mul_zero]
theorem subst_padicIntPow₂ (img : ι → NoncommPadicPowerSeries p κ) {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a : ℤ_[p]) :
    subst img (padicIntPow g a) = padicIntPow (subst img g) a := by
  funext w
  have hZ : tEqUpTo w.length (padicIntPow g a)
      (fun u => ∑ n ∈ Finset.range (w.length + 1), Ring.choose a n * npow (aug g) n u) := by
    intro u hu
    exact sum_range_mul_npow_eq_of_length_le (by simp [aug]) (fun n => Ring.choose a n) u hu
  rw [ncSeries_eqUpTo_subst_aux img hZ w le_rfl,
    subst_finset_sum_mul img _ (fun n => Ring.choose a n) (fun n => npow (aug g) n) w]
  show _ = ∑ n ∈ Finset.range (w.length + 1), Ring.choose a n * npow (aug (subst img g)) n w
  simp only [subst_npow, subst_aug]
theorem var_prodL [DecidableEq ι] (u : List ι) (w : List ι) :
    prodL (u.map fun c : ι => (var c : NoncommPadicPowerSeries p ι)) w = if w = u then 1 else 0 := by
  induction u generalizing w with
  | nil => rfl
  | cons c u ih =>
    show ∑ i ∈ Finset.range (w.length + 1), var c (w.take i) * prodL (u.map var) (w.drop i) = _
    rw [Finset.sum_eq_single 1]
    · rw [ih]
      rcases w with _ | ⟨d, w'⟩
      · simp [var]
      · by_cases hd : d = c <;> by_cases hw : w' = u <;> simp [var, hd, hw]
    · intro i hi hi1
      rw [Finset.mem_range] at hi
      have : w.take i ≠ [c] := by
        intro h
        have := congrArg List.length h
        simp only [List.length_take, List.length_singleton] at this
        omega
      simp [var, this]
    · intro h
      rw [Finset.mem_range] at h
      have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw
      simp [var]
theorem subst_gen_eq_self [DecidableEq ι] (f : NoncommPadicPowerSeries p ι) : subst (gen (p := p)) f = f := by
  funext w
  have haug : (fun c => aug (gen (p := p) c)) = fun c : ι => (var c : NoncommPadicPowerSeries p ι) := by
    funext c u
    by_cases hu : u = []
    · subst hu
      simp [aug, var]
    · simp [aug, gen, add, one, hu]
  rw [subst_apply_eq_sum_wordProd, Finset.sum_eq_single w]
  · rw [tsP, haug, var_prodL, if_pos rfl, mul_one]
  · intro u _ hu
    rw [tsP, haug, var_prodL, if_neg (Ne.symm hu), mul_zero]
  · intro h
    exact absurd (mem_words_iff_length_le.2 le_rfl) h
theorem subst_tsP [Fintype κ] (img1 : ι → NoncommPadicPowerSeries p κ) (img2 : κ → NoncommPadicPowerSeries p μ) (u : List ι) :
    subst img2 (tsP img1 u) = tsP (fun c => subst img2 (img1 c)) u := by
  simp only [tsP, subst_prodL, List.map_map, Function.comp_def, subst_aug]
theorem subst_subst₂ [Fintype κ] (img1 : ι → NoncommPadicPowerSeries p κ) (img2 : κ → NoncommPadicPowerSeries p μ) (f : NoncommPadicPowerSeries p ι) :
    subst img2 (subst img1 f) = subst (fun c => subst img2 (img1 c)) f := by
  funext w
  have hS : tEqUpTo w.length (subst img1 f)
      (fun v => ∑ u ∈ tsW ι w.length, f u * tsP img1 u v) := by
    intro v hv
    exact subst_apply_eq_sum_wordProd_of_length_le img1 f v hv
  rw [ncSeries_eqUpTo_subst_aux img2 hS w le_rfl, subst_finset_sum_mul img2 _ f (tsP img1) w, subst_apply_eq_sum_wordProd]
  simp only [subst_tsP]
theorem subst_ext_gen [DecidableEq ι] {img img' : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c [] = 1)
    (h' : ∀ c, img' c [] = 1) (he : ∀ c, subst img (gen c) = subst img' (gen c)) :
    subst img = subst img' := by
  have : img = img' := funext fun c => by rw [← ncSeries_subst_gen_aux img c (h c), ← ncSeries_subst_gen_aux img' c (h' c), he c]
  rw [this]
theorem magnusSubst_mem_freeProP [DecidableEq ι] [DecidableEq κ] {img : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c ∈ F p κ)
    {f : NoncommPadicPowerSeries p ι} (hf : f ∈ F p ι) : subst img f ∈ F p κ := by
  have himg : ∀ c, img c [] = 1 := fun c => subst_F_const (h c)
  have hM : ∀ w : FreeGroup ι, subst img (magnus w) ∈ F p κ := by
    intro w
    show subst img (prodL _) ∈ F p κ
    rw [subst_prodL, List.map_map]
    apply F_prodL
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨cb, -, rfl⟩ := hf
    simp only [Function.comp_apply]
    split_ifs
    · rw [ncSeries_subst_gen_aux img _ (himg _)]
      exact h _
    · rw [subst_inv img (ncSeries_gen_apply_nil_aux _), ncSeries_subst_gen_aux img _ (himg _)]
      exact freeProP_inv_mem (h _)
  apply F_mem_of
  intro N k
  obtain ⟨w, hw⟩ := hf N k
  exact ⟨_, hM w, pow_dvd_subst_sub_subst_of_length_le img hw⟩
theorem subst_mem_gam [DecidableEq ι] [DecidableEq κ] {img : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c ∈ F p κ)
    {j : ℕ} {f : NoncommPadicPowerSeries p ι} (hf : f ∈ gam p ι j) : subst img f ∈ gam p κ j := by
  refine ⟨magnusSubst_mem_freeProP h hf.1, ?_⟩
  intro w hw hwj
  rw [subst_apply_eq_sum_wordProd]
  apply Finset.sum_eq_zero
  intro u hu
  rw [mem_words_iff_length_le] at hu
  by_cases hu0 : u = []
  · subst hu0
    simp [tsP, prodL, one, hw]
  · rw [hf.2 u hu0 (by omega), zero_mul]

end NoncommPadicPowerSeries

end

end TameKummerData
