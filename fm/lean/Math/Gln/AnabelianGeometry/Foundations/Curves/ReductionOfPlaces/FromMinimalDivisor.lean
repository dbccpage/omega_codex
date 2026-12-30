import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem RPlaceG_notMemG {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (hF : IsFunField K L) {W : HPlace K L} {r : L} {Dr : HDiv K L} (hD : IsDivOf K L r Dr)
    (hW : Dr W < 0) : r ∉ W.1 := by
  intro hr
  obtain ⟨t, ht⟩ := (CBaseT_base K L hF).2.1 W
  have hv := hD W t ht
  have hpos := valuation_pos_of_isUnif₄ ht
  rw [← W.1.valuation_le_one_iff, hv] at hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Dr W = -((n + 1 : ℕ) : ℤ) := ⟨(-(Dr W) - 1).toNat, by omega⟩
  rw [hn, zpow_neg, zpow_natCast] at hr
  have hlt : W.1.valuation t ^ (n + 1) < 1 := pow_lt_one₀ zero_le ht.1 (Nat.succ_ne_zero n)
  have := (one_lt_inv₀ (pow_pos hpos _)).2 hlt
  exact absurd hr (not_le.2 this)

theorem RPlaceG_keyG (hEx : RPlaceK_ExistG) (hGen : MinimalDivisorIsPoleDivisor) (hUp : MinimalDivisorDegreeUpperBound)
    (hLo : MinimalDivisorDegreeLowerBound) (hAdd : MinimalDivisorAdditivity) (hDim : RCore0_DimRed.{0})
    (hDD : RCore0_DegDrop.{0}) (hPI : PadicSections.O.PoleDegreeEqFieldDegree.{0}) : RPlaceCut_KeyG := by
  intro E _ O F _ _ Fb _ _ hc G hG V
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  have h1 : ∀ W : HPlace (IsLocalRing.ResidueField O) Fb, W.deg = 1 :=
    placesDegreeOneOverAlgClosed_holds _ Fb G.isFunField_reduction
  set N1 : ℕ := (3 * G.genus + 1).toNat + 1 with hyp221
  have hN1 : 3 * G.genus + 1 ≤ (N1 : ℤ) := by omega
  have hN1p : 1 ≤ N1 := by omega
  choose X hX using hEx E O F Fb hc G hG V
  have hdeg : ∀ N, N1 ≤ N → HDiv.deg (X N) = N := fun N hN =>
    le_antisymm (hUp hDD hPI E O F Fb hc G hG V N (X N) (hX N))
      (hLo hDim E O F Fb hc G hG V N (X N) (hX N) (by omega))
  have hadd : ∀ N M, N1 ≤ N → N1 ≤ M → X (N + M) = X N + X M := fun N M hN hM =>
    hAdd E O F Fb hc G hG V N M _ _ _ (hX N) (hX M) (hX (N + M)) (hdeg N hN) (hdeg M hM)
      (hdeg (N + M) (by omega))
  have hmul : ∀ j N, N1 ≤ N → X ((j + 1) * N) = (j + 1) • X N := by
    intro j N hN
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (j + 1 + 1) * N = (j + 1) * N + N := by ring
      rw [e, hadd _ _ (le_trans hN (Nat.le_mul_of_pos_left N (Nat.succ_pos j))) hN, ih]
      exact (succ_nsmul _ _).symm
  have ea := hmul N1 N1 le_rfl
  have hsub : N1 - 1 + 1 = N1 := by omega
  have eb := hmul (N1 - 1) (N1 + 1) (by omega)
  rw [hsub] at eb
  have e1 : (N1 + 1) • X N1 = N1 • X (N1 + 1) := by rw [← ea, ← eb, mul_comm]
  set a := X N1 with ha
  set b := X (N1 + 1) with hb
  have hpt : ∀ W, ((N1 : ℤ) + 1) * a W = (N1 : ℤ) * b W := fun W => by
    have := congrArg (fun D => D W) e1
    simpa [Finsupp.smul_apply, nsmul_eq_mul] using this
  set c := b - a with hcdef
  have hca : ∀ W, a W = (N1 : ℤ) * c W := fun W => by
    have := hpt W; simp only [c, Finsupp.sub_apply]; linarith
  have hcn : ∀ W, 0 ≤ c W := fun W => by
    have h0 := (hX N1).1 W
    rw [← ha, hca W] at h0
    by_contra hneg
    have : (N1 : ℤ) * c W < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hN1p) (by omega)
    linarith
  have hcd : HDiv.deg c = 1 := by
    rw [hcdef, CPMove_deg_sub, hb, ha, hdeg _ (by omega), hdeg _ le_rfl]; push_cast; ring
  obtain ⟨W0, hW0⟩ := RPlaceK_singleG h1 c hcn hcd
  have hXN : ∀ N, N1 ≤ N → X N = PlaceMultipleDivisor₂ W0 N := by
    intro N hN
    have eN := hmul (N1 - 1) N hN
    rw [hsub] at eN
    have eM := hmul (N - 1) N1 le_rfl
    have hs2 : N - 1 + 1 = N := by omega
    rw [hs2, mul_comm] at eM
    ext W
    have := congrArg (fun D => D W) (eN.symm.trans eM)
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    rw [← ha, hca W, hW0] at this
    unfold PlaceMultipleDivisor₂
    have hN1z : (N1 : ℤ) ≠ 0 := by exact_mod_cast (show N1 ≠ 0 by omega)
    apply mul_left_cancel₀ hN1z
    rw [this]
    by_cases hW : W = W0
    · subst hW; simp; ring
    · simp [Finsupp.single_eq_of_ne hW]
  refine ⟨W0, N1, fun N hN f hf hfA => ?_, ?_⟩
  · rw [← hXN N hN]
    apply (hX N).2.1
    exact Submodule.subset_span ⟨f, ⟨hf, hfA⟩, rfl⟩
  · obtain ⟨f, hf, hfA, Dr, hDr, hDrX⟩ := hGen E O F Fb hc G hG V N1 a (hX N1)
    refine ⟨f, hf, hfA, ?_⟩
    have haW : a W0 = N1 := by rw [hca W0, hW0]; simp
    have hmem : W0 ∈ a.support := by rw [Finsupp.mem_support_iff, haW]; omega
    apply RPlaceG_notMemG G.isFunField_reduction hDr
    rw [(hDrX W0).1 hmem, haW]; omega

theorem reductionOfPlaces_of_minimalDivisor (hEx : RPlaceK_ExistG) (hGen : MinimalDivisorIsPoleDivisor) (hUp : MinimalDivisorDegreeUpperBound)
    (hLo : MinimalDivisorDegreeLowerBound) (hAdd : MinimalDivisorAdditivity) (hDim : RCore0_DimRed.{0})
    (hDD : RCore0_DegDrop.{0}) (hPI : PadicSections.O.PoleDegreeEqFieldDegree.{0}) : Api_RedPlace5G.{0} :=
  reductionOfPlaces_of_regularity (RPlaceG_keyG hEx hGen hUp hLo hAdd hDim hDD hPI) regularOffPlaceMemRiemannRoch_holds riemannRochRegularOffPlace_holds
    riemannRochPowerMono_holds placesDegreeOneOverAlgClosed_holds

end K
end G
end PadicSections
