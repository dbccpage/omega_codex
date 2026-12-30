import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.PlacesOverAndUnder
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.FixedPlaces
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.CountingPlaces
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.LargeGenus

namespace PadicSections
namespace G

open B

theorem divisor_coeff_le_deg_of_nonneg {k E : Type} [Field k] [Field E] [Algebra k E]
    (hdeg : ∀ W : HPlace k E, W.deg = 1) (T : HDiv k E) (hT0 : ∀ W, 0 ≤ T W) (W : HPlace k E) :
    T W ≤ T.deg := by
  classical
  have hdegT : T.deg = ∑ V ∈ T.support, T V := by unfold HDiv.deg Finsupp.sum; simp [hdeg]
  rw [hdegT]
  by_cases hW : W ∈ T.support
  · exact Finset.single_le_sum (f := fun V => T V) (fun V _ => hT0 V) hW
  · rw [Finsupp.notMem_support_iff.1 hW]; exact Finset.sum_nonneg (fun V _ => hT0 V)

theorem card_support_eq_deg_of_coeff_zero_or_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (A : HDiv k F) (hA : ∀ V, A V = 0 ∨ A V = 1) :
    (A.support.card : ℤ) = A.deg := by
  classical
  unfold HDiv.deg Finsupp.sum
  simp only [hdeg, Nat.cast_one, mul_one]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro V hV
  rcases hA V with h | h
  · exact absurd h (Finsupp.mem_support_iff.1 hV)
  · rw [h]; simp

theorem primeDegreeFunctionLemma_of (hga : GenusUpperBoundTwoFunctions) (hkd : KummerCoverDegree) (hkr : KummerTotallyRamifiedExists) (hdd : DegreeEqPoleDegree) :
    PrimeDegreeFunctionLemma := by
  intro l hl k F _ _ _ _ hF hlk j m f A B N hAB hmn hdiv
  classical
  obtain ⟨hA, hB, hABd, hMeanInnerSubDegree, hBdeg, hm, hml⟩ := hAB
  have hnZ : ((l : ℤ) ^ j) = ((l ^ j : ℕ) : ℤ) := by push_cast; rfl
  rw [hnZ] at hdiv
  generalize harderNarasimhan_def : l ^ j = n at hmn hdiv ⊢
  intro C g hRR hg z hz
  have bF := PadicSections.V.CBaseT_base k F hF
  have bE := PadicSections.V.CBaseT_base k C.E C.ff
  have hUF := bF.2.1
  have hUE := bE.2.1
  have hdivF := bF.2.2.1
  have hdivE := bE.2.2.1
  have hdegF := bF.2.2.2.2.2.1
  have hdegE := bE.2.2.2.2.2.1
  have : Nonempty (HPlace k F) := by have := bF.2.2.2.2.1; infer_instance
  have : Nonempty (HPlace k C.E) := by have := bE.2.2.2.2.1; infer_instance
  have hm2 := hm.two_le
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnk : (n : k) ≠ 0 := by rw [← harderNarasimhan_def, Nat.cast_pow]; exact pow_ne_zero _ hlk
  set D := A - B + (n : ℤ) • N with hD_def
  have hf0 : f ≠ 0 := ne_zero_of_isDivOf₄ hUF hdiv
  obtain ⟨V0, hV0⟩ : ∃ V0, A V0 = 1 := by
    by_contra h
    push Not at h
    have hA0 : A = 0 := by
      ext V; rcases hA V with h' | h'
      · exact h'
      · exact absurd h' (h V)
    rw [hA0] at hMeanInnerSubDegree; simp [HDiv.deg] at hMeanInnerSubDegree; omega
  have hcop : ∀ V, (A V = 1 ∨ B V = 1) → IsCoprime (D V) (n : ℤ) := by
    intro V hV
    simp only [hD_def, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases hV with h | h
    · have hb : B V = 0 := by rcases hABd V with h' | h' <;> omega
      rw [h, hb]; exact ⟨1, -N V, by ring⟩
    · have ha : A V = 0 := by rcases hABd V with h' | h' <;> omega
      rw [h, ha]; exact ⟨-1, N V, by ring⟩
  obtain ⟨hfin, ze, ta, hze, hta⟩ := hkd k F hF n f D V0 hnk hn1 hdiv (hcop V0 (Or.inl hV0)) C
  have hram : ∀ V, (A V = 1 ∨ B V = 1) → ∃ W : HPlace k C.E, FunctionFieldPlaceLiesOver W V ∧
      (∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = W) ∧ ∀ (t : F) (s : C.E), IsUnif V t →
        IsUnif W s → W.1.valuation (algebraMap F C.E t) = W.1.valuation s ^ n :=
    fun V hV => hkr k F hF n f D V hnk hn1 hdiv (hcop V hV) C
  choose! Wf hWo hWu hWi using hram
  have hpow : ta ^ n = 1 := by
    have h := pow_orderOf_eq_one ta
    rwa [cyclicCover_orderOf_aut C hf0 hn1 hze hta] at h
  have hfix : ∀ x, ta x = x → ∃ a : F, algebraMap F C.E a = x :=
    fun x hx => cyclicCover_mem_range_of_aut_fixed C hf0 hn1 hfin hze hta hx
  have hnm : ¬ n ∣ m := fun h => by have := Nat.le_of_dvd hm.pos h; omega
  set W0 := Wf V0 with hW0_def
  obtain ⟨z2, a, hz2, hz2W, ha1, hta2⟩ := exists_eigenfunction_of_prime_degree C hga C.ff hdegE hm hRR hg hnk hnm hfin ta
    hpow hfix W0 (mem_iff_aut_mem_of_unique_place_over C ta V0 W0 (hWo V0 (Or.inl hV0)) (hWu V0 (Or.inl hV0))) hz
  have hz20 : z2 ≠ 0 := fun h => hz2W (h ▸ W0.1.zero_mem)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, map_eq_zero_iff _ ta.injective] at hta2
    exact hz20 hta2
  have hzp : ∀ V, (A V = 1 ∨ B V = 1) → (Wf V).1.valuation z2 ≠ 1 := fun V hV =>
    valuation_ne_one_of_eigenvector C (Wf V) (hdegE _) ta (valuation_lt_one_iff_aut_of_unique_place_over C ta V (Wf V) (hWo V hV) (hWu V hV))
      ha1 ha0 hta2
  obtain ⟨D2, hD2⟩ := hdivE z2 hz20
  set Z : HDiv k C.E := D2.mapRange (fun a => max a 0) (by simp) with hZ_def
  set P : HDiv k C.E := D2.mapRange (fun a => max (-a) 0) (by simp) with hP_def
  have hZa : ∀ W, Z W = max (D2 W) 0 := fun W => by simp [hZ_def]
  have hPa : ∀ W, P W = max (-D2 W) 0 := fun W => by simp [hP_def]
  have heqZerosSubPoles : D2 = Z - P := by ext W; rw [Finsupp.sub_apply, hZa, hPa]; omega
  have hZ0 : ∀ W, 0 ≤ Z W := fun W => by rw [hZa]; omega
  have hP0 : ∀ W, 0 ≤ P W := fun W => by rw [hPa]; omega
  have hD2W0 : D2 W0 < 0 := by
    by_contra h
    push Not at h
    obtain ⟨s, hs⟩ := hUE W0
    apply hz2W
    rw [← W0.1.valuation_le_one_iff, hD2 W0 s hs]
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h
    rw [hd, zpow_natCast]
    exact pow_le_one₀ zero_le' hs.1.le
  have hPW0 : 1 ≤ P W0 := by rw [hPa]; omega
  have hPdeg1 : 1 ≤ P.deg := le_trans hPW0 (divisor_coeff_le_deg_of_nonneg hdegE P hP0 W0)
  have hPdeg : P.deg = m := by
    have h := hdd k C.E C.ff z2 Z P P.deg.toNat (Finsupp.le_def.2 hZ0) (Finsupp.le_def.2 hP0)
      (fun W => by rw [hZa, hPa]; omega) (by omega) (by omega) (by rw [← heqZerosSubPoles]; exact hD2)
    rw [hz2] at h; omega
  have hdegreeD : D2.deg = 0 := principalDivisorDegreeZeroAlgClosed_holds k C.E C.ff D2 ⟨z2, hz20, hD2⟩
  have hZdeg : Z.deg = m := by
    have := (degHom k C.E).map_sub Z P
    change (Z - P).deg = Z.deg - P.deg at this
    rw [← heqZerosSubPoles, hdegreeD, hPdeg] at this; linarith
  set SF : Finset (HPlace k F) := A.support ∪ B.support with hSF_def
  have hSF : ∀ V, V ∈ SF ↔ (A V = 1 ∨ B V = 1) := by
    intro V
    simp only [hSF_def, Finset.mem_union, Finsupp.mem_support_iff]
    rcases hA V with h | h <;> rcases hB V with h' | h' <;> simp [h, h']
  have hdisj : Disjoint A.support B.support := by
    rw [Finset.disjoint_left]; intro V h1 h2
    rw [Finsupp.mem_support_iff] at h1 h2
    rcases hABd V with h | h
    · exact h1 h
    · exact h2 h
  have hSFcard : (SF.card : ℤ) = 2 * m := by
    rw [hSF_def, Finset.card_union_of_disjoint hdisj, Nat.cast_add, card_support_eq_deg_of_coeff_zero_or_one hdegF A hA,
      card_support_eq_deg_of_coeff_zero_or_one hdegF B hB, hMeanInnerSubDegree, hBdeg]; ring
  have hmemW : ∀ V, (A V = 1 ∨ B V = 1) → ∀ a : F, algebraMap F C.E a ∈ (Wf V).1 ↔ a ∈ V.1 := by
    intro V hV a
    have := hWo V hV
    unfold FunctionFieldPlaceLiesOver at this
    rw [← this, ValuationSubring.mem_comap]
  have hinj : Set.InjOn Wf SF := by
    intro V hV V' hV' h
    have h1 := hmemW V ((hSF V).1 hV)
    have h2 := hmemW V' ((hSF V').1 hV')
    rw [h] at h1
    apply Subtype.ext
    ext a
    rw [← h1 a, h2 a]
  set S := SF.image Wf with hS_def
  have hScard : (S.card : ℤ) = 2 * m := by rw [hS_def, Finset.card_image_of_injOn hinj, hSFcard]
  set T := Z + P with hT_def
  have hTa : ∀ W, T W = Z W + P W := fun W => by rw [hT_def, Finsupp.add_apply]
  have hT0 : ∀ W, 0 ≤ T W := fun W => by rw [hTa]; linarith [hZ0 W, hP0 W]
  have hTdeg : T.deg ≤ S.card := by
    have := (degHom k C.E).map_add Z P
    change (Z + P).deg = Z.deg + P.deg at this
    rw [hScard, hT_def, this, hZdeg, hPdeg]; linarith
  have hTS : ∀ W ∈ S, 1 ≤ T W := by
    intro W hW
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
    have hne := hzp V ((hSF V).1 hV)
    obtain ⟨s, hs⟩ := hUE (Wf V)
    have hD : D2 (Wf V) ≠ 0 := by
      intro h0; apply hne; rw [hD2 _ s hs, h0, zpow_zero]
    rw [hTa, hZa, hPa]; omega
  obtain ⟨hT1, hT0'⟩ := degreeOnePlaces_count hdegE T S hT0 hTdeg hTS
  have hplusMinusOneOn : ∀ W ∈ S, D2 W = 1 ∨ D2 W = -1 := by
    intro W hW; have := hT1 W hW; rw [hTa, hZa, hPa] at this; omega
  have hzeroOffSupport : ∀ W ∉ S, D2 W = 0 := by
    intro W hW; have := hT0' W hW; rw [hTa, hZa, hPa] at this; omega
  have hiter := aut_pow_apply_of_eq_const_mul C hta2 n
  rw [hpow, AlgEquiv.one_apply] at hiter
  have han : a ^ n = 1 := by
    have h1 : algebraMap k C.E (a ^ n) = 1 :=
      mul_right_cancel₀ hz20 (hiter.symm.trans (one_mul z2).symm)
    rw [← map_one (algebraMap k C.E)] at h1
    exact (algebraMap k C.E).injective h1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i, -, hi⟩ := hze.eq_pow_of_pow_eq_one han
  have hy0 := cyclicCover_y_ne_zero C hf0 hn1
  have hyi : ta (C.y ^ i) = algebraMap k C.E a * C.y ^ i := by
    rw [map_pow, hta, mul_pow, ← map_pow, hi]
  set gE := z2 * (C.y ^ i)⁻¹ with hgE_def
  have haE : algebraMap k C.E a ≠ 0 := (_root_.map_ne_zero _).2 ha0
  have hgfix : ta gE = gE := by
    rw [hgE_def, map_mul, map_inv₀, hyi, hta2]
    field_simp
  obtain ⟨g0, hg0⟩ := hfix gE hgfix
  have hgE0 : gE ≠ 0 := mul_ne_zero hz20 (inv_ne_zero (pow_ne_zero _ hy0))
  have hg00 : g0 ≠ 0 := by rintro rfl; rw [map_zero] at hg0; exact hgE0 hg0.symm
  set x0 := g0 ^ n * f ^ i with hx0_def
  have hx0E : algebraMap F C.E x0 = z2 ^ n := by
    rw [hx0_def, map_mul, map_pow, map_pow, hg0, ← C.pow, hgE_def, mul_pow, inv_pow, ← pow_mul,
      ← pow_mul, mul_comm n i, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hy0), mul_one]
  have hx00 : x0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hg00) (pow_ne_zero _ hf0)
  obtain ⟨X0, hX0⟩ := hdivF x0 hx00
  have hon : ∀ V, (A V = 1 ∨ B V = 1) → X0 V = 1 ∨ X0 V = -1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hUF V
    obtain ⟨s, hs⟩ := hUE (Wf V)
    have hWS : Wf V ∈ S := Finset.mem_image.2 ⟨V, (hSF V).2 hV, rfl⟩
    have ht0 : t ≠ 0 := (Valuation.ne_zero_iff _).1 (Voc_unif_ne_zero V ht)
    have hv := valuation_eq_pow_of_algebraMap_eq_pow (hmemW V hV) n (D2 (Wf V)) ht0 hx00 (hWi V hV t s ht hs)
      (hD2 _ s hs) hx0E
    have hX := valuation_uniformizer_zpow_injective₃ V ht ((hX0 V t ht).symm.trans hv)
    rw [hX]; exact hplusMinusOneOn _ hWS
  have hoff : ∀ V, A V = 0 → B V = 0 → X0 V = 0 := by
    intro V hAV hBV
    obtain ⟨W, hW⟩ := exists_place_over₂ (F₁ := C.E) (k := k) V
    have hWS : W ∉ S := by
      intro h
      obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 h
      have h2 := hmemW V' ((hSF V').1 hV')
      have hVV : V = V' := by apply Subtype.ext; ext a; rw [← hW a, h2 a]
      subst hVV
      rcases (hSF V).1 hV' with h | h <;> omega
    obtain ⟨t, ht⟩ := hUF V
    obtain ⟨s, hs⟩ := hUE W
    have hz2W1 : W.1.valuation z2 = 1 := by rw [hD2 W s hs, hzeroOffSupport W hWS, zpow_zero]
    have hx1 : W.1.valuation (algebraMap F C.E x0) = 1 := by
      rw [hx0E, map_pow, hz2W1, one_pow]
    have hv : V.1.valuation x0 = 1 := (valuation_algebraMap_eq_one_iff₂ hW hx00).1 hx1
    have h3 := (hX0 V t ht).symm.trans hv
    exact valuation_uniformizer_zpow_injective₃ V ht (h3.trans (zpow_zero _).symm)
  exact sub_mem_principal_of_coeff_pm_one hUF hdivF hn3 hA hB hABd hV0 hdiv hg00 i rfl hx00 hX0 hon hoff

end G
end PadicSections
