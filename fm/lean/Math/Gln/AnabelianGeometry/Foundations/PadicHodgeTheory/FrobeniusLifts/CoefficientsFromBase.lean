import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ConstantsNormOne
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
import Gln.AnabelianGeometry.Foundations.Curves.PlacesInCover.FinitePoles
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_base_eq_of_norm_le_one {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (c : ℂ_[l]) (hc : ‖c‖ ≤ 1)
    (hk : ∃ k' : FinitePadicSubfield l, c ∈ k'.1) : ∃ c0 : b.O, b.j c0 = c := by
  obtain ⟨k', hck⟩ := hk
  have := k'.2
  have halg : IsAlgebraic ℚ_[l] c :=
    (IntermediateField.isAlgebraic_iff (x := (⟨c, hck⟩ : k'.1))).1 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨c0, hc0⟩ := RingHom.mem_range.1 ((b.ok.2.2.2 c).2 halg)
  exact ⟨⟨c0, (b.ok.2.2.1 c0).2 (by rw [hc0]; exact hc)⟩, hc0⟩

theorem place_eq_of_disc_values_of (hX1 : X1) (hM1 : M1) : PlaceEqOfDiscValues := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j z hz Q' hQ'
  have hXt := U.xt.1 (X.w j).1
  obtain ⟨-, -, hκac, hκbar, hBac, hFf, hLf, -, hcompat⟩ := hXt
  have hUl : IsCompleteUltrametricRing B := Y.tt.1.ul.1
  have : IsUltrametricDist B := hUl.1
  have hrs := b.ok.2.1
  obtain ⟨hGd, -, hUnif, hta⟩ := X.pl.2.2.2.2 j
  have hdegF : ∀ V : HPlace κ (M.Fb (X.w j).1), V.deg = 1 := (PadicSections.V.CBaseT_base κ _ hFf).2.2.2.2.2.1
  have hdegL : ∀ V : HPlace B (U.L (X.w j).1), V.deg = 1 := (PadicSections.V.CBaseT_base B _ hLf).2.2.2.2.2.1
  obtain ⟨φ1, -, hW1⟩ := (hX1 l κ (M.Fb (X.w j).1) B (U.L (X.w j).1) (U.xt.1 (X.w j).1)).1
  have hι := (hX1 l κ (M.Fb (X.w j).1) B (U.L (X.w j).1) (U.xt.1 (X.w j).1)).2.1
  have hQ : ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (U.Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * z ^ n) :=
    fun x hx hc => (U.pt j z hz).2 x hx hc
  have hrd : ∀ c0 : b.O, U.rd (b.j c0) = algebraMap κ B (b.r c0) := U.xt.2.1
  have hrd0 : U.rd 0 = 0 := by have := hrd 0; simpa using this
  have hrd1 : U.rd 1 = 1 := by have := hrd 1; simpa using this
  have htaV : X.ta j ∈ M.V (X.w j).1 := ((X.xp.2.2 (X.ta j)).2.2.2 j).1.2 (fun n => by
    rw [hta, Pi.single_apply]; split_ifs <;> simp)
  have htac : ∀ n < (0 : ℤ), ‖S.C.co (X.ex (X.ta j)) j n‖ < 1 := fun n hn => by
    rw [hta, Pi.single_apply, if_neg (by omega)]; simp
  have hWk : ∀ Pl : HPlace B (U.L (X.w j).1), ∀ c : κ,
      algebraMap κ (M.Fb (X.w j).1) c ∈ Pl.1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) := fun Pl c => by
    rw [ValuationSubring.mem_comap, hcompat]; exact Pl.2.1 _
  by_cases hz0 : z = 0
  · subst hz0
    have key0 : ∀ Pl : HPlace B (U.L (X.w j).1), (∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
        Val Pl (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * (0 : B) ^ n)) →
        Pl.1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) = (X.w j).2.1 := by
      intro Pl hP
      have hval0 : ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
          Val Pl (algebraMap _ _ (M.red (X.w j).1 x)) (U.rd (S.C.co (X.ex x) j 0)) := fun x hx hc => by
        have h := hP x hx hc
        rwa [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero]), pow_zero, mul_one] at h
      have hta0 : Val Pl (algebraMap _ _ (M.red (X.w j).1 (X.ta j))) 0 := by
        have h := hval0 _ htaV htac
        rwa [hta, Pi.single_apply, if_neg (by norm_num), hrd0] at h
      set Wv := Pl.1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) with hWv
      have hta_ne : M.red (X.w j).1 (X.ta j) ≠ 0 := by
        intro h0
        rw [h0] at hUnif
        obtain ⟨y, hy⟩ : ∃ y, y ∉ (X.w j).2.1 := by
          by_contra hc
          push Not at hc
          exact (X.w j).2.2.2 (eq_top_iff.2 fun y _ => hc y)
        have hy0 : y ≠ 0 := fun h => hy (h ▸ (X.w j).2.1.zero_mem)
        have hv1 : 1 < (X.w j).2.1.valuation y := by
          by_contra hle; push Not at hle; exact hy ((ValuationSubring.valuation_le_one_iff _ _).1 hle)
        have hyv : (X.w j).2.1.valuation y⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv1
        have h2 := hUnif.2 y⁻¹ hyv
        rw [map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at h2
        exact hy0 h2
      have hne : Wv ≠ ⊤ := by
        intro htop
        have hin : (M.red (X.w j).1 (X.ta j))⁻¹ ∈ Wv := by rw [htop]; exact ValuationSubring.mem_top _
        rw [hWv, ValuationSubring.mem_comap, map_inv₀] at hin
        have hle := (Pl.1.valuation_le_one_iff _).2 hin
        rw [map_inv₀] at hle
        have hlt : Pl.1.valuation (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) < 1 := by
          have h := hta0
          simpa [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] using h
        have h6 : Pl.1.valuation (algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))) ≠ 0 := by
          rw [ne_eq, map_eq_zero, map_eq_zero]; exact hta_ne
        exact absurd hlt (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h6)).1 hle))
      let Wp : HPlace κ (M.Fb (X.w j).1) := ⟨Wv, hWk Pl, hne⟩
      have hch : M.ch (X.w j) = M.t⁻¹ := LtL_D1_PtA.chart_eq_inv_of_reduction_not_mem ((X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩)
      have hSm : M.SameChartValues (X.w j) ⟨(X.w j).1, Wp⟩ := by
        intro a ha0
        have ha : a ∈ IntegralOverChart b M.t⁻¹ := hch ▸ ha0
        have haV : a ∈ M.V (X.w j).1 := LtL_D1_PtA.nm hM1 ha _
        have hac0 : ∀ n < (0 : ℤ), S.C.co (X.ex a) j n = 0 := ((X.xp.2.2 a).2.2.2 j).2.1.1 (fun Pp hOv => by
          obtain ⟨c, hc, -⟩ := hOv a ha0
          exact LtL_D1_PtA.mem_of_val hc)
        have hac : ∀ n < (0 : ℤ), ‖S.C.co (X.ex a) j n‖ < 1 := fun n hn => by rw [hac0 n hn, norm_zero]; exact zero_lt_one
        have h0n : ‖S.C.co (X.ex a) j 0‖ ≤ 1 := ((X.xp.2.2 a).2.2.2 j).1.1 haV 0
        obtain ⟨c0, hc0⟩ := exists_base_eq_of_norm_le_one b _ h0n (by obtain ⟨k', hk'⟩ := (X.xp.2.2 a).2.1; exact ⟨k', hk' j 0⟩)
        refine ⟨b.r c0, ?_, ?_⟩
        · exact (((X.xp.2.2 a).2.2.2 j).2.2 haV c0).2 ⟨by rw [hc0, sub_self, norm_zero]; exact zero_lt_one, hac⟩
        · have hv := hval0 a haV hac
          rw [← hc0, hrd] at hv
          show Wv.valuation (M.red _ a - algebraMap κ _ (b.r c0)) < 1
          apply valuation_comap_lt_one
          rw [map_sub, hcompat]
          exact hv
      have heq : (⟨(X.w j).1, Wp⟩ : M.SpecialFibrePlace) = ⟨(X.w j).1, (X.w j).2⟩ := (hGd.1 _ hSm).trans (Sigma.eta _).symm
      have hWp : Wp = (X.w j).2 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      exact congrArg Subtype.val hWp
    obtain ⟨W', -, huniq⟩ := (hW1 (X.w j).2).1
    exact (huniq Q' (key0 Q' hQ')).trans (huniq _ (key0 _ hQ)).symm
  · have htaval : (∑' n : ℕ, U.rd (S.C.co (X.ex (X.ta j)) j n) * z ^ n) = z := by
      rw [tsum_eq_single 1]
      · simp [hta, hrd1]
      · intro n hn
        rw [hta, Pi.single_apply, if_neg (by exact_mod_cast hn), hrd0, zero_mul]
    have keyA : ∀ Pl : HPlace B (U.L (X.w j).1), (∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
        Val Pl (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * z ^ n)) →
        ∀ w : M.Fb (X.w j).1, algebraMap _ (U.L (X.w j).1) w ∈ Pl.1 := by
      intro Pl hP
      by_contra hne
      push Not at hne
      obtain ⟨w, hw⟩ := hne
      set Wv := Pl.1.comap (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1)) with hWv
      have hne' : Wv ≠ ⊤ := fun h => hw (by
        have hm : w ∈ Wv := by rw [h]; exact ValuationSubring.mem_top _
        exact hm)
      let Wp : HPlace κ (M.Fb (X.w j).1) := ⟨Wv, hWk Pl, hne'⟩
      have hvta : Val Pl (algebraMap _ _ (M.red (X.w j).1 (X.ta j))) z := by
        have h := hP _ htaV htac
        rwa [htaval] at h
      have hmem : M.red (X.w j).1 (X.ta j) ∈ Wp.1 := by
        show _ ∈ Wv
        rw [hWv, ValuationSubring.mem_comap]
        exact (Pl.1.valuation_le_one_iff _).1 (val_valuation_le_one hvta)
      obtain ⟨c, hc⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one Wp (hdegF Wp) hmem
      have hvc : Val Pl (algebraMap _ _ (M.red (X.w j).1 (X.ta j))) (algebraMap κ B c) := by
        show Pl.1.valuation (_ - algebraMap B _ (algebraMap κ B c)) < 1
        rw [← hcompat, ← map_sub]
        exact PadicSections.G.PlaceComapCount.lt_one_comap Pl.1 _ _ hc
      have hzc := eq_of_val_of_val hvta hvc
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero] at hzc
        exact hz0 hzc
      have hn := norm_algebraMap_eq_one_of_isIntegral (T := B) hκbar c hc0
      rw [← hzc] at hn
      linarith
    have keyB : ∀ Pl : HPlace B (U.L (X.w j).1), (∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
        Val Pl (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * z ^ n)) →
        ∃ ι : M.Fb (X.w j).1 →ₐ[κ] B, ∀ w, Val Pl (algebraMap _ _ w) (ι w) := by
      intro Pl hP
      have hex : ∀ w : M.Fb (X.w j).1, ∃ c : B, Val Pl (algebraMap _ _ w) c := fun w =>
        PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one Pl (hdegL Pl) (keyA Pl hP w)
      choose g hg using hex
      have hg1 : Val Pl (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) 1) 1 := by
        rw [map_one, ← map_one (algebraMap B (U.L (X.w j).1))]; exact val_algebraMap₂ Pl 1
      have hg0 : Val Pl (algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) 0) 0 := by
        rw [map_zero, ← map_zero (algebraMap B (U.L (X.w j).1))]; exact val_algebraMap₂ Pl 0
      refine ⟨{ toFun := g
                map_one' := eq_of_val_of_val (hg 1) hg1
                map_mul' := fun x y => eq_of_val_of_val (hg (x * y)) (by rw [map_mul]; exact val_mul_at_place₂ (hg x) (hg y))
                map_zero' := eq_of_val_of_val (hg 0) hg0
                map_add' := fun x y => eq_of_val_of_val (hg (x + y)) (by rw [map_add]; exact val_add_at_place (hg x) (hg y))
                commutes' := fun c => eq_of_val_of_val (hg _) (by rw [hcompat]; exact val_algebraMap₂ Pl _) }, hg⟩
    obtain ⟨ι, hιQ'⟩ := keyB Q' hQ'
    have hO : ∀ w ∈ (X.w j).2.1, Val (U.Q j z) (algebraMap _ _ w) (ι w) := by
      intro w hw
      obtain ⟨⟨x, hxV⟩, hxw⟩ := (M.rd (X.w j).1).2.2.1 w
      have hred : M.red (X.w j).1 x = w := by unfold GaussModel.red; rw [dif_pos hxV]; exact hxw
      rw [← hred] at hw ⊢
      obtain ⟨c', hc'⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one (X.w j).2 (hdegF _) hw
      obtain ⟨c0, rfl⟩ := hrs c'
      have hcond := ((((X.xp.2.2 x).2.2.2 j).2.2 hxV c0).1 hc').2
      rw [eq_of_val_of_val (hιQ' _) (hQ' x hxV hcond)]
      exact hQ x hxV hcond
    have hall : ∀ w, Val (U.Q j z) (algebraMap _ _ w) (ι w) := by
      intro w
      rcases (X.w j).2.1.mem_or_inv_mem w with hw | hw
      · exact hO w hw
      · by_cases hw0 : w = 0
        · exact hO w (hw0 ▸ (X.w j).2.1.zero_mem)
        have h1 := hO _ hw
        have hι0 : ι w⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero ι).2 hw0)
        have h2 : Val (U.Q j z) 1 1 := by
          rw [← map_one (algebraMap B (U.L (X.w j).1))]; exact val_algebraMap₂ _ 1
        have h3 := PadicSections.V.isValue_div h2 h1 hι0
        rwa [map_inv₀, map_inv₀, one_div, one_div, inv_inv, inv_inv] at h3
    obtain ⟨Q0, -, hu⟩ := hι ι
    exact (hu Q' hιQ').trans (hu _ hall).symm
end PadicSections.G.LocalCurveModels
