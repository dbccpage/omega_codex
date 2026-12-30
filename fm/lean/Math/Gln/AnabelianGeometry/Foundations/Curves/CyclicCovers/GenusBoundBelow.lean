import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

namespace PadicSections
namespace G

open PadicSections.B

section GenusLowerBound₂

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_place_liesOver₂ (V : HPlace k F) : ∃ W : HPlace k E, FunctionFieldPlaceLiesOver W V := by
  obtain ⟨W, hW⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (K := E) V.1
  refine ⟨⟨W, fun c => ?_, fun h => ?_⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k F E]; exact (hW _).2 (V.2.1 c)
  · apply V.2.2; rw [eq_top_iff]; intro a _
    exact (hW a).1 (h ▸ ValuationSubring.mem_top _)
  · ext a; simp [ValuationSubring.mem_comap, hW]

theorem placeLiesOver_of_placeLiesOver {W : HPlace k E} {V : HPlace k F} (hO : FunctionFieldPlaceLiesOver W V) : PlaceLiesOver₂ W V := by
  intro f; rw [← hO, ValuationSubring.mem_comap]

theorem place_eq_of_liesOver₂ {W : HPlace k E} {V V' : HPlace k F} (h : FunctionFieldPlaceLiesOver W V) (h' : FunctionFieldPlaceLiesOver W V') :
    V = V' := Subtype.ext (h.symm.trans h')

theorem valuation_algebraMap_eq_zpow_of_liesOver₂ {W : HPlace k E} {V : HPlace k F} (hO : FunctionFieldPlaceLiesOver W V) {t a : F} (ht : IsUnif V t)
    {z : ℤ} (ha : V.1.valuation a = V.1.valuation t ^ z) :
    W.1.valuation (algebraMap F E a) = W.1.valuation (algebraMap F E t) ^ z := by
  have hvt : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := by rintro rfl; exact hvt (by simp)
  have hu : V.1.valuation (a * (t ^ z)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, ha, mul_inv_cancel₀ (zpow_ne_zero _ hvt)]
  have h1 := valuation_algebraMap_eq_one_of_liesOver (placeLiesOver_of_placeLiesOver hO) hu
  rw [map_mul, map_inv₀, map_zpow₀, map_mul, map_inv₀, map_zpow₀] at h1
  have hw : W.1.valuation (algebraMap F E t) ^ z ≠ 0 := by
    apply zpow_ne_zero
    rw [Ne, Valuation.zero_iff]
    exact (_root_.map_ne_zero _).2 ht0
  exact (mul_inv_eq_one₀ hw).1 h1

def LiesOverWithIndex (n : ℕ) (W : HPlace k E) (V : HPlace k F) : Prop :=
  FunctionFieldPlaceLiesOver W V ∧ ∀ (t : F) (s : E), IsUnif V t → IsUnif W s →
    W.1.valuation (algebraMap F E t) = W.1.valuation s ^ n

end GenusLowerBound₂


section GenusLowerBoundRamified

variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem exists_sum_algebraMap_mul_pow_eq {n : ℕ} (hn : 1 ≤ n) {y : E} {h : F} (hy : y ^ n = algebraMap F E h)
    (hg : IntermediateField.adjoin F ({y} : Set E) = ⊤) (f : E) :
    ∃ c : Fin n → F, ∑ i, algebraMap F E (c i) * y ^ (i : ℕ) = f := by
  set S := Submodule.span F (Set.range fun i : Fin n => y ^ (i : ℕ)) with hS
  have hpow : ∀ m, y ^ m ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < n
      · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
      · have e : y ^ m = h • y ^ (m - n) := by
          rw [Algebra.smul_def, ← hy, ← pow_add]; congr 1; omega
        rw [e]; exact S.smul_mem _ (ih _ (by omega))
  have hint : IsIntegral F y := by
    refine ⟨Polynomial.X ^ n - Polynomial.C h, Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    simp [hy]
  have hA : Algebra.adjoin F ({y} : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hg,
      IntermediateField.top_toSubalgebra]
  have hf : f ∈ Algebra.adjoin F ({y} : Set E) := hA ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p, rfl⟩ := hf
  have hm : Polynomial.aeval y p ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]
    exact Submodule.sum_mem _ fun m _ => S.smul_mem _ (hpow m)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hm
  exact ⟨c, by simpa [Algebra.smul_def] using hc⟩

theorem eq_one_of_pow_eq_one_valueGroup₃ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hn).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hn).ne'

theorem inL_zero_of_inL_algebraMap_mul_pow (hdiv : ∀ g : F, g ≠ 0 → ∃ D : HDiv k F, IsDivOf k F g D)
    (huE : ∀ W : HPlace k E, ∃ s : E, IsUnif W s) {n : ℕ} (hn : 1 ≤ n) {y : E} {h : F}
    (hy : y ^ n = algebraMap F E h) {A B : HDiv k F} (hA01 : ∀ V, A V = 0 ∨ A V = 1)
    (hB01 : ∀ V, B V = 0 ∨ B V = 1) (hAB : ∀ V, A V = 0 ∨ B V = 0) (hh : IsDivOf k F h (A - B))
    (hram : ∀ V, (A V = 1 ∨ B V = 1) → ∃ W : HPlace k E, LiesOverWithIndex n W V) (D' : HDiv k E)
    (hD0 : ∀ (W : HPlace k E) (V : HPlace k F), FunctionFieldPlaceLiesOver W V → B V = 0 → D' W = 0)
    (hD1 : ∀ (W : HPlace k E) (V : HPlace k F), LiesOverWithIndex n W V → B V = 1 → D' W = (n : ℤ) - 1) {g : F} {i : ℕ} (hi : i < n)
    (hL : InL D' (algebraMap F E g * y ^ i)) : InL (0 : HDiv k F) g := by
  intro V t ht
  rw [Finsupp.zero_apply, neg_zero, zpow_zero]
  by_cases hg0 : g = 0
  · simp [hg0]
  have hn0 : n ≠ 0 := by omega
  have hhV := hh V t ht
  rw [Finsupp.sub_apply] at hhV
  by_cases hr : A V = 1 ∨ B V = 1
  · obtain ⟨W, hWO, hWr⟩ := hram V hr
    obtain ⟨s, hs⟩ := huE W
    obtain ⟨Dg, hDg⟩ := hdiv g hg0
    set e := Dg V
    have hge := hDg V t ht
    have hrt := hWr t s ht hs
    set σ := W.1.valuation s
    have hσ0 : σ ≠ 0 := Voc_unif_ne_zero W hs
    have hvg : W.1.valuation (algebraMap F E g) = σ ^ ((n : ℤ) * e) := by
      rw [valuation_algebraMap_eq_zpow_of_liesOver₂ hWO ht hge, hrt, zpow_mul, zpow_natCast]
    have hvh : W.1.valuation (algebraMap F E h) = σ ^ ((n : ℤ) * (A V - B V)) := by
      rw [valuation_algebraMap_eq_zpow_of_liesOver₂ hWO ht hhV, hrt, zpow_mul, zpow_natCast]
    have hvy : W.1.valuation y = σ ^ (A V - B V) := by
      have h1 : (W.1.valuation y * (σ ^ (A V - B V))⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← map_pow, hy, hvh, ← zpow_natCast (σ ^ _),
          ← zpow_mul, mul_comm ((A V - B V)) (n : ℤ),
          mul_inv_cancel₀ (zpow_ne_zero _ hσ0)]
      have h2 := eq_one_of_pow_eq_one_valueGroup₃ hn0 h1
      exact (mul_inv_eq_one₀ (zpow_ne_zero _ hσ0)).1 h2
    have hLW := hL W s hs
    rw [map_mul, map_pow, hvg, hvy, ← zpow_natCast (σ ^ _), ← zpow_mul,
      ← zpow_add₀ hσ0] at hLW
    have hk := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ W hs _ _).1 hLW
    have he : 0 ≤ e := by
      rcases hB01 V with hb | hb
      · have ha : A V = 1 := by rcases hr with h' | h' <;> [exact h'; omega]
        rw [hD0 W V hWO hb, ha, hb] at hk
        by_contra hne
        replace hne : e < 0 := lt_of_not_ge hne
        have : (n : ℤ) * e ≤ -(n : ℤ) := by nlinarith
        omega
      · have ha : A V = 0 := by rcases hAB V with h' | h' <;> [exact h'; omega]
        rw [hD1 W V ⟨hWO, hWr⟩ hb, ha, hb] at hk
        by_contra hne
        replace hne : e < 0 := lt_of_not_ge hne
        have : (n : ℤ) * e ≤ -(n : ℤ) := by nlinarith
        omega
    rw [hge]
    have := (PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht e 0).2 he
    simpa using this
  · replace hr := not_or.1 hr
    have ha : A V = 0 := by rcases hA01 V with h' | h' <;> [exact h'; exact absurd h' hr.1]
    have hb : B V = 0 := by rcases hB01 V with h' | h' <;> [exact h'; exact absurd h' hr.2]
    obtain ⟨W, hWO⟩ := exists_place_liesOver₂ (E := E) V
    obtain ⟨s, hs⟩ := huE W
    rw [ha, hb, sub_zero, zpow_zero] at hhV
    have hvh := valuation_algebraMap_eq_one_of_liesOver (placeLiesOver_of_placeLiesOver hWO) hhV
    have hvy : W.1.valuation y = 1 := by
      apply eq_one_of_pow_eq_one_valueGroup₃ hn0
      rw [← map_pow, hy, hvh]
    have hLW := hL W s hs
    rw [hD0 W V hWO hb, neg_zero, zpow_zero, map_mul, map_pow, hvy, one_pow, mul_one] at hLW
    have hm : algebraMap F E g ∈ W.1 := (W.1.valuation_le_one_iff _).1 hLW
    exact (V.1.valuation_le_one_iff _).2 ((placeLiesOver_of_placeLiesOver hWO g).2 hm)

end GenusLowerBoundRamified


theorem placeLiesOver_comap_algEquiv_iff {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E]
    [Algebra k E] (σ : E ≃ₐ[F] E) {W W' : HPlace k E} (h : W'.1 = W.1.comap (σ : E →+* E))
    (V : HPlace k F) : FunctionFieldPlaceLiesOver W' V ↔ FunctionFieldPlaceLiesOver W V := by
  unfold FunctionFieldPlaceLiesOver
  rw [h]
  have e : (W.1.comap (σ : E →+* E)).comap (algebraMap F E) = W.1.comap (algebraMap F E) := by
    ext x; simp [ValuationSubring.mem_comap]
  rw [e]

theorem kummerGenusLowerBound_of (hkd : KummerCoverDegree) (hkr : KummerTotallyRamifiedExists) (hka : KummerAveraging) : KummerGenusLowerBound := by
  classical
  intro l hl k F _ _ _ _ hF hl0 j m h A B hP hh C g hRR
  obtain ⟨hA01, hB01, hAB, -, hBm, hmP, -⟩ := hP
  revert C g hRR
  generalize harderNarasimhan_def : l ^ j = n
  intro C g hRR
  have hn1 : 1 ≤ n := harderNarasimhan_def ▸ Nat.one_le_pow _ _ hl.pos
  have hnk : (n : k) ≠ 0 := by rw [← harderNarasimhan_def, Nat.cast_pow]; exact pow_ne_zero _ hl0
  obtain ⟨-, -, hdivF, hL0F, -, hdegF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, huE, -, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k C.E C.ff
  have hcop : ∀ V, (A V = 1 ∨ B V = 1) → IsCoprime ((A - B) V) (n : ℤ) := by
    intro V hV
    rw [Finsupp.sub_apply]
    rcases hV with ha | hb
    · have hb : B V = 0 := (hAB V).resolve_left (by omega)
      rw [ha, hb, sub_zero]; exact isCoprime_one_left
    · have ha : A V = 0 := (hAB V).resolve_right (by omega)
      rw [ha, hb, zero_sub]; exact isCoprime_one_left.neg_left
  have hR := fun V (hV : A V = 1 ∨ B V = 1) => hkr k F hF n h (A - B) V hnk hn1 hh (hcop V hV) C
  let Wt : HPlace k F → HPlace k C.E := fun V =>
    if hV : (A V = 1 ∨ B V = 1) then (hR V hV).choose else (exists_place_liesOver₂ (E := C.E) V).choose
  have hWt : ∀ V, (A V = 1 ∨ B V = 1) → FunctionFieldPlaceLiesOver (Wt V) V ∧
      (∀ W' : HPlace k C.E, FunctionFieldPlaceLiesOver W' V → W' = Wt V) ∧ LiesOverWithIndex n (Wt V) V := by
    intro V hV
    have hs := (hR V hV).choose_spec
    simp only [Wt, dif_pos hV]
    exact ⟨hs.1, hs.2.1, hs.1, hs.2.2⟩
  let Bt : HDiv k C.E := ∑ V ∈ B.support, Finsupp.single (Wt V) 1
  let D' : HDiv k C.E := ((n : ℤ) - 1) • Bt
  have hBt : ∀ W, Bt W = if ∃ V, B V = 1 ∧ FunctionFieldPlaceLiesOver W V then 1 else 0 := by
    intro W
    simp only [Bt, Finsupp.finset_sum_apply, Finsupp.single_apply]
    split_ifs with hex
    · obtain ⟨V0, hV0, hO0⟩ := hex
      have hW0 := (hWt V0 (Or.inr hV0)).2.1 W hO0
      rw [Finset.sum_eq_single V0]
      · rw [if_pos hW0.symm]
      · intro V hV hne
        rw [if_neg]
        intro heq
        have hBV : B V = 1 := (hB01 V).resolve_left (Finsupp.mem_support_iff.1 hV)
        have hOV : FunctionFieldPlaceLiesOver W V := heq ▸ (hWt V (Or.inr hBV)).1
        exact hne (place_eq_of_liesOver₂ hOV hO0)
      · intro hn; exact absurd (Finsupp.mem_support_iff.2 (by omega)) hn
    · apply Finset.sum_eq_zero
      intro V hV
      rw [if_neg]
      intro heq
      have hBV : B V = 1 := (hB01 V).resolve_left (Finsupp.mem_support_iff.1 hV)
      exact hex ⟨V, hBV, heq ▸ (hWt V (Or.inr hBV)).1⟩
  have hD' : ∀ W, D' W = if ∃ V, B V = 1 ∧ FunctionFieldPlaceLiesOver W V then (n : ℤ) - 1 else 0 := by
    intro W
    simp only [D', Finsupp.smul_apply, hBt W, smul_eq_mul]
    split_ifs <;> simp
  have hD0 : ∀ (W : HPlace k C.E) (V : HPlace k F), FunctionFieldPlaceLiesOver W V → B V = 0 → D' W = 0 := by
    intro W V hO hb
    rw [hD' W, if_neg]
    rintro ⟨V', hV', hO'⟩
    rw [place_eq_of_liesOver₂ hO hO'] at hb; omega
  have hD1 : ∀ (W : HPlace k C.E) (V : HPlace k F), LiesOverWithIndex n W V → B V = 1 →
      D' W = (n : ℤ) - 1 := by
    intro W V hR' hb
    rw [hD' W, if_pos ⟨V, hb, hR'.1⟩]
  obtain ⟨V0, hV0⟩ : B.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : B.deg = 0 := by simp [HDiv.deg, Finsupp.sum, he]
    rw [hBm] at this
    exact hmP.ne_zero (by exact_mod_cast this)
  have hB0 : B V0 = 1 := (hB01 V0).resolve_left (Finsupp.mem_support_iff.1 hV0)
  obtain ⟨-, ze, ta, hze, hta⟩ := hkd k F hF n h (A - B) V0 hnk hn1 hh (hcop V0 (Or.inr hB0)) C
  have hinv : ∀ W W' : HPlace k C.E, W'.1 = W.1.comap (ta : C.E →+* C.E) → D' W' = D' W := by
    intro W W' hW
    rw [hD' W, hD' W']
    simp only [placeLiesOver_comap_algEquiv_iff ta hW]
  have hle : LSp D' ≤ Submodule.span k (Set.range fun i : Fin n => C.y ^ (i : ℕ)) := by
    refine Submodule.span_le.2 fun f hf => ?_
    obtain ⟨c, hc⟩ := exists_sum_algebraMap_mul_pow_eq hn1 C.pow C.gen f
    have hf' : (∑ i, algebraMap F C.E (c i) * C.y ^ (i : ℕ)) ∈ LSp D' := by
      rw [hc]; exact Submodule.subset_span hf
    have hterm := hka k F hF n h hnk C ze ta hze hta D' hinv c hf'
    rw [← hc]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hLi := PadicSections.V.inL_of_mem_LSp₂ (hterm i)
    have h0 := inL_zero_of_inL_algebraMap_mul_pow hdivF huE hn1 C.pow hA01 hB01 hAB hh
      (fun V hV => ⟨Wt V, (hWt V hV).2.2⟩) D' hD0 hD1 i.2 hLi
    obtain ⟨a, ha⟩ := PadicSections.V.const_of_finrank (le_refl (0 : HDiv k F)) hL0F
      (PadicSections.V.mem_of_InL h0)
    rw [ha, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨Kd, hKd⟩ := hRR
  obtain ⟨hfin, hrr⟩ := hKd D'
  have hlD : (Module.finrank k (LSp D') : ℤ) ≤ n := by
    have : FiniteDimensional k (Submodule.span k (Set.range fun i : Fin n => C.y ^ (i : ℕ))) :=
      FiniteDimensional.span_of_finite k (Set.finite_range _)
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_range_le_card (R := k) (fun i : Fin n => C.y ^ (i : ℕ))
    simp only [Fintype.card_fin] at h2
    exact_mod_cast h1.trans h2
  have hcard : B.deg = (B.support.card : ℤ) := by
    unfold HDiv.deg Finsupp.sum
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [(hB01 V).resolve_left (Finsupp.mem_support_iff.1 hV)]; simp [hdegF V]
  have hdegBt : Bt.deg = (B.support.card : ℤ) := by
    change degHom k C.E Bt = _
    simp only [Bt, map_sum]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    change HDiv.deg (Finsupp.single (Wt V) (1 : ℤ)) = _
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp)]; simp [hdegE]
  have hdegD : D'.deg = ((n : ℤ) - 1) * m := by
    change degHom k C.E D' = _
    simp only [D', map_zsmul, smul_eq_mul]
    change ((n : ℤ) - 1) * Bt.deg = _
    rw [hdegBt, ← hcard, hBm]
  have hK0 : (0 : ℤ) ≤ Module.finrank k (LSp (Kd - D')) := by positivity
  have hnl : ((n : ℕ) : ℤ) = (l : ℤ) ^ j := by rw [← harderNarasimhan_def]; push_cast; rfl
  rw [← hnl]
  have e1 : ((n : ℤ) - 1) * ((m : ℤ) - 1) = ((n : ℤ) - 1) * m - ((n : ℤ) - 1) := by ring
  rw [e1]
  linarith

end G
end PadicSections
