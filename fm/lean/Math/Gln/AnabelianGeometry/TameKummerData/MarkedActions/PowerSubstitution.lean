import Gln.AnabelianGeometry.TameKummerData.MarkedActions.CommutativeImage
import Gln.AnabelianGeometry.TameKummerData.PowerSeriesIntegrality.Substitution

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem aUm_iota_inj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) :=
  FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]

abbrev mapSeriesToPadic : MvPowerSeries (Fin 2) ℤ_[p] →+* PadicBivariateSeries p := MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p])

theorem aUm_I_inj {F G : MvPowerSeries (Fin 2) ℤ_[p]} (h : mapSeriesToPadic F = mapSeriesToPadic G) : F = G := by
  ext k
  have := congrArg (coeff k) h
  simp only [mapSeriesToPadic, coeff_map] at this
  exact aUm_iota_inj this

theorem aUm_I_P (c : ℤ_[p]) (i : Fin 2) : mapSeriesToPadic (binomialSeriesSubOne₂ c i) = BinomialPowSubOne p c i := by
  ext k
  simp only [mapSeriesToPadic, coeff_map]
  show algebraMap ℤ_[p] ℚ_[p] (binomialSeriesSubOne₂ c i k) = BinomialPowSubOne p c i k
  unfold binomialSeriesSubOne₂ BinomialPowSubOne
  split_ifs
  · rw [padicBinomialCoeff_eq_ringChoose]; rfl
  · exact map_zero _

def separateVarSubst (u v F : MvPowerSeries (Fin 2) ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => ∑ n ∈ Finset.Iic k, coeff n F * coeff k (u ^ (n 0) * v ^ (n 1))

def padicIntPowerSubst (c : ℤ_[p]) (F : MvPowerSeries (Fin 2) ℤ_[p]) : MvPowerSeries (Fin 2) ℤ_[p] :=
  separateVarSubst (binomialSeriesSubOne₂ c 0) (binomialSeriesSubOne₂ c 1) F

theorem aUm_I_sig (c : ℤ_[p]) (F : MvPowerSeries (Fin 2) ℤ_[p]) :
    mapSeriesToPadic (padicIntPowerSubst c F) = sig p c (mapSeriesToPadic F) := by
  ext k
  simp only [mapSeriesToPadic, coeff_map]
  show algebraMap ℤ_[p] ℚ_[p] (∑ n ∈ Finset.Iic k, coeff n F * coeff k ((binomialSeriesSubOne₂ c 0) ^ (n 0) *
    (binomialSeriesSubOne₂ c 1) ^ (n 1))) = ∑ n ∈ Finset.Iic k, coeff n (mapSeriesToPadic F) * coeff k ((BinomialPowSubOne p c 0) ^ (n 0) *
    (BinomialPowSubOne p c 1) ^ (n 1))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul]
  congr 1
  rw [← aUm_I_P, ← aUm_I_P, ← map_pow, ← map_pow, ← map_mul]
  exact (coeff_map _ _ _).symm

theorem aUm_sig_mul (c : ℤ_[p]) (F G : MvPowerSeries (Fin 2) ℤ_[p]) :
    padicIntPowerSubst c (F * G) = padicIntPowerSubst c F * padicIntPowerSubst c G := by
  apply aUm_I_inj
  rw [map_mul, aUm_I_sig, aUm_I_sig, aUm_I_sig, map_mul, d_sig_mul]

theorem aUm_sig_add (c : ℤ_[p]) (F G : MvPowerSeries (Fin 2) ℤ_[p]) :
    padicIntPowerSubst c (F + G) = padicIntPowerSubst c F + padicIntPowerSubst c G := by
  apply aUm_I_inj
  rw [map_add, aUm_I_sig, aUm_I_sig, aUm_I_sig, map_add, d_sig_add]

theorem aUm_sig_sub (c : ℤ_[p]) (F G : MvPowerSeries (Fin 2) ℤ_[p]) :
    padicIntPowerSubst c (F - G) = padicIntPowerSubst c F - padicIntPowerSubst c G := by
  apply aUm_I_inj
  rw [map_sub, aUm_I_sig, aUm_I_sig, aUm_I_sig, map_sub, d_sig_sub]

theorem aUm_sig_one (c : ℤ_[p]) : padicIntPowerSubst c 1 = 1 := by
  apply aUm_I_inj
  rw [aUm_I_sig, map_one, d_sig_one]

theorem aUm_sig_id (F : MvPowerSeries (Fin 2) ℤ_[p]) : padicIntPowerSubst 1 F = F := by
  apply aUm_I_inj
  rw [aUm_I_sig, d_sig_id]

theorem aUm_P_one (i : Fin 2) : binomialSeriesSubOne₂ (1 : ℤ_[p]) i = X i := by
  apply aUm_I_inj
  have h : mapSeriesToPadic (X i : MvPowerSeries (Fin 2) ℤ_[p]) = X i := map_X _ i
  rw [aUm_I_P, h]
  have := d_sig_id (p := p) (X i)
  rw [sig_eq_subst_binomialPowSubOne, subst_X (hasSubst_binomialPowSubOne 1)] at this
  exact this

theorem coeff_binomialSeriesSubOne_pow_mul_pow_eq_zero (c : ℤ_[p]) (a b : ℕ) (k : Fin 2 →₀ ℕ) (h : ¬(a ≤ k 0 ∧ b ≤ k 1)) :
    coeff k (binomialSeriesSubOne₂ c 0 ^ a * binomialSeriesSubOne₂ c 1 ^ b) = 0 := by
  have : algebraMap ℤ_[p] ℚ_[p] (coeff k (binomialSeriesSubOne₂ c 0 ^ a * binomialSeriesSubOne₂ c 1 ^ b)) = 0 := by
    rw [← coeff_map, map_mul, map_pow, map_pow]
    show coeff k (mapSeriesToPadic (binomialSeriesSubOne₂ c 0) ^ a * mapSeriesToPadic (binomialSeriesSubOne₂ c 1) ^ b) = 0
    rw [aUm_I_P, aUm_I_P]
    exact coeff_binomialPowSubOne_pow_mul_pow_of_not_le c a b k h
  exact aUm_iota_inj (this.trans (map_zero _).symm)

theorem commutativeImage_wordProd (c : ℤ_[p]) {img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)}
    (himg : ∀ i, commutativeImage (aug (img i)) = binomialSeriesSubOne₂ c i) (u : List (Fin 2)) :
    commutativeImage (tsP img u) = binomialSeriesSubOne₂ c 0 ^ (wordMultidegree u 0) * binomialSeriesSubOne₂ c 1 ^ (wordMultidegree u 1) := by
  induction u with
  | nil =>
    rw [aUm_wt_nil]
    show commutativeImage (one : NoncommPadicPowerSeries p (Fin 2)) = _
    rw [aUm_ab_one]; simp
  | cons a u ih =>
    show commutativeImage (mul (aug (img a)) (tsP img u)) = _
    rw [aUm_ab_mul, ih, himg]
    simp only [aUm_wt_apply, List.count_cons]
    fin_cases a <;> simp <;> ring

theorem aUm_aug_img (c : ℤ_[p]) {img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)}
    (himg : ∀ i, commutativeImage (img i) = 1 + binomialSeriesSubOne₂ c i) (h1 : ∀ i, img i [] = 1) (i : Fin 2) :
    commutativeImage (aug (img i)) = binomialSeriesSubOne₂ c i := by
  rw [aUm_ab_aug, himg, h1, map_one, add_sub_cancel_left]

theorem aUm_ab_subst (c : ℤ_[p]) {img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)}
    (himg : ∀ i, commutativeImage (img i) = 1 + binomialSeriesSubOne₂ c i) (h1 : ∀ i, img i [] = 1) (g : NoncommPadicPowerSeries p (Fin 2)) :
    commutativeImage (subst img g) = padicIntPowerSubst c (commutativeImage g) := by
  have hP := commutativeImage_wordProd c (aUm_aug_img c himg h1)
  ext k
  rw [aUm_coeff_ab, aUm_ab_eq]
  set N := k 0 + k 1
  set Q : (Fin 2 →₀ ℕ) → ℤ_[p] := fun n => coeff k (binomialSeriesSubOne₂ c 0 ^ (n 0) * binomialSeriesSubOne₂ c 1 ^ (n 1)) with hQ
  have hL : ∑ w ∈ wordsOfMultidegree k, (subst img g w : ℤ_[p]) =
      ∑ u ∈ tsW (Fin 2) N, (g u : ℤ_[p]) * Q (wordMultidegree u) := by
    have e1 : ∀ w ∈ wordsOfMultidegree k, (subst img g w : ℤ_[p]) =
        ∑ u ∈ tsW (Fin 2) N, (g u : ℤ_[p]) * tsP img u w := by
      intro w hw
      rw [aUm_mem_W] at hw
      exact subst_apply_eq_sum_wordProd_of_length_le img g w (by have := aUm_wt_len w; rw [hw] at this; omega)
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    refine (Finset.mul_sum (wordsOfMultidegree k) (fun x => (tsP img u x : ℤ_[p])) (g u : ℤ_[p])).symm.trans ?_
    congr 1
    rw [hQ]
    simp only
    rw [← hP u, aUm_coeff_ab, aUm_ab_eq]
  have hR : coeff k (padicIntPowerSubst c (commutativeImage g)) =
      ∑ u ∈ (Finset.Iic k).biUnion wordsOfMultidegree, (g u : ℤ_[p]) * Q (wordMultidegree u) := by
    show ∑ n ∈ Finset.Iic k, coeff n (commutativeImage g) * Q n = _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro n _
      rw [aUm_coeff_ab, aUm_ab_eq]
      refine (Finset.sum_mul (wordsOfMultidegree n) (fun u => (g u : ℤ_[p])) (Q n)).trans ?_
      apply Finset.sum_congr rfl
      intro u hu
      rw [aUm_mem_W] at hu
      rw [hu]
    · intro n _ n' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu hu'
      rw [aUm_mem_W] at hu hu'
      exact hne (hu.symm.trans hu')
  rw [hL, hR]
  symm
  apply Finset.sum_subset
  · intro u hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨n, hn, hu⟩ := hu
    rw [aUm_mem_W] at hu
    rw [Finset.mem_Iic] at hn
    rw [mem_words_iff_length_le, ← aUm_wt_len, hu]
    have h0 := hn 0
    have h1 := hn 1
    omega
  · intro u _ hu
    have : ¬ (wordMultidegree u 0 ≤ k 0 ∧ wordMultidegree u 1 ≤ k 1) := by
      rintro ⟨h0, h1⟩
      apply hu
      rw [Finset.mem_biUnion]
      refine ⟨wordMultidegree u, ?_, aUm_mem_W.mpr rfl⟩
      rw [Finset.mem_Iic]
      intro i
      fin_cases i
      · exact h0
      · exact h1
    rw [hQ]
    simp only
    rw [coeff_binomialSeriesSubOne_pow_mul_pow_eq_zero c _ _ k this, mul_zero]

theorem aUm_mul_apply (f h : NoncommPadicPowerSeries p (Fin 2)) (w : List (Fin 2)) :
    mul f h w = ∑ t ∈ Finset.range (w.length + 1), (f (w.take t) * h (w.drop t) : ℤ_[p]) := rfl

theorem fox_sum_mul_wordProd_eq_mul_subst (img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)) (g h : NoncommPadicPowerSeries p (Fin 2)) (w : List (Fin 2)) :
    ∑ u ∈ tsW (Fin 2) w.length, (g u * mul (tsP img u) h w : ℤ_[p]) =
      mul (subst img g) h w := by
  rw [aUm_mul_apply]
  have e1 : ∀ t ∈ Finset.range (w.length + 1), (subst img g (w.take t) * h (w.drop t) : ℤ_[p]) =
      ∑ u ∈ tsW (Fin 2) w.length, (g u * (tsP img u (w.take t) * h (w.drop t)) : ℤ_[p]) := by
    intro t _
    rw [subst_apply_eq_sum_wordProd_of_length_le img g (w.take t) (N := w.length) (by simp)]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun u _ => ?_)
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [aUm_mul_apply]
  exact Finset.mul_sum _ _ _

theorem aUm_D_aug (j : Fin 2) (f : NoncommPadicPowerSeries p (Fin 2)) : removeLastLetter j (aug f) = removeLastLetter j f := by
  funext w
  show (if w ++ [j] = [] then 0 else f (w ++ [j]) : ℤ_[p]) = f (w ++ [j])
  rw [if_neg (by simp)]

theorem wordProd_concat_apply_concat (img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)) (u : List (Fin 2)) (i j : Fin 2)
    (w : List (Fin 2)) :
    tsP img (u ++ [i]) (w ++ [j]) = mul (tsP img u) (removeLastLetter j (img i)) w := by
  rw [wordProd_append_eq_mul]
  have h1 : tsP img [i] = aug (img i) := by
    show mul (aug (img i)) one = aug (img i)
    exact tr_mul_one _
  rw [h1]
  have := congrFun (aUm_D_mul j (tsP img u) (aug (img i))) w
  rw [aUm_D_aug] at this
  refine this.trans ?_
  show (mul (tsP img u) (removeLastLetter j (img i)) w + aug (img i) [] * _ : ℤ_[p]) = _
  simp [aug]

theorem aUm_D_subst (img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)) (g : NoncommPadicPowerSeries p (Fin 2)) (j : Fin 2) :
    removeLastLetter j (subst img g) = add (mul (subst img (removeLastLetter 0 g)) (removeLastLetter j (img 0)))
      (mul (subst img (removeLastLetter 1 g)) (removeLastLetter j (img 1))) := by
  funext w
  show (subst img g (w ++ [j]) : ℤ_[p]) = mul (subst img (removeLastLetter 0 g)) (removeLastLetter j (img 0)) w +
    mul (subst img (removeLastLetter 1 g)) (removeLastLetter j (img 1)) w
  rw [← fox_sum_mul_wordProd_eq_mul_subst, ← fox_sum_mul_wordProd_eq_mul_subst, ← Finset.sum_add_distrib, subst_apply_eq_sum_wordProd]
  set F : List (Fin 2) → ℤ_[p] := fun u => g u * tsP img u (w ++ [j]) with hF
  have hI : ∑ u ∈ tsW (Fin 2) (w ++ [j]).length, F u =
      ∑ x ∈ tsW (Fin 2) w.length ×ˢ (Finset.univ : Finset (Fin 2)), F (x.1 ++ [x.2]) := by
    rw [← Finset.sum_image (f := F) (g := fun x : List (Fin 2) × Fin 2 => x.1 ++ [x.2])]
    · symm
      apply Finset.sum_subset
      · intro u hu
        rw [Finset.mem_image] at hu
        obtain ⟨x, hx, rfl⟩ := hu
        rw [Finset.mem_product, mem_words_iff_length_le] at hx
        rw [mem_words_iff_length_le]
        simp only [List.length_append, List.length_singleton]
        omega
      · intro u hu hnot
        by_cases h0 : u = []
        · subst h0
          rw [hF]
          show g [] * one (w ++ [j]) = 0
          simp [one]
        · exfalso
          apply hnot
          rw [Finset.mem_image]
          refine ⟨(u.dropLast, u.getLast h0), ?_, List.dropLast_append_getLast h0⟩
          rw [Finset.mem_product, mem_words_iff_length_le]
          rw [mem_words_iff_length_le] at hu
          simp only [List.length_append, List.length_singleton] at hu
          simp only [List.length_dropLast, Finset.mem_univ, and_true]
          omega
    · intro x _ y _ hxy
      have := List.append_inj' hxy rfl
      exact Prod.ext this.1 (by simpa using this.2)
  rw [hI, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.sum_univ_two, hF]
  simp only
  rw [wordProd_concat_apply_concat, wordProd_concat_apply_concat]
  rfl

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

theorem isMetabelianImage_subst_via_magnus (c : ℤ_[p]) {img : Fin 2 → NoncommPadicPowerSeries p (Fin 2)}
    (himg : ∀ i, commutativeImage (img i) = 1 + binomialSeriesSubOne₂ c i) (h1 : ∀ i, img i [] = 1) {g : NoncommPadicPowerSeries p (Fin 2)}
    {m m' : D.Pr} {n : Fin 2 → D.Pr} (hm : isMagnusMetabelianImage D g m) (hn : ∀ i, isMagnusMetabelianImage D (img i) (n i))
    (hm' : isMagnusMetabelianImage D (subst img g) m') :
    (m'.1 : MvPowerSeries (Fin 2) ℤ_[p]) = padicIntPowerSubst c (m.1 : MvPowerSeries (Fin 2) ℤ_[p]) ∧
      ∀ j, m'.2 j = padicIntPowerSubst c (m.2 0) * (n 0).2 j + padicIntPowerSubst c (m.2 1) * (n 1).2 j := by
  refine ⟨by rw [hm'.1, hm.1, aUm_ab_subst c himg h1], fun j => ?_⟩
  rw [hm'.2 j]
  show commutativeImage (removeLastLetter j (subst img g)) = _
  rw [aUm_D_subst, aUm_ab_add, aUm_ab_mul, aUm_ab_mul, aUm_ab_subst c himg h1,
    aUm_ab_subst c himg h1, hm.2 0, hm.2 1, (hn 0).2 j, (hn 1).2 j]
  rfl

end

end TameKummerData
