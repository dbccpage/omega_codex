import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.KummerTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.BoundedRepresentatives
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.PicardTorsionCount

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem mdeg_one_eq_zero (hK : IsAlgClosed K) (hF : IsFunField K F) (j : ℕ)
    [FiniteDimensional F (FrattiniLayerField K F E l j S)] : layerDegree₂ K F E l j S 1 = 0 := by
  letI := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S)
  have hFM : IsFunField K (FrattiniLayerField K F E l j S) := isFunField_intermediateField hK hF _
  obtain ⟨g, hg⟩ := genus_intermediateField (K := K) hK hF (FrattiniLayerField K F E l j S)
  unfold layerDegree₂
  rw [dif_pos (FrattiniLayerField K F E l j S).one_mem]
  have h1 : (⟨1, (FrattiniLayerField K F E l j S).one_mem⟩ : FrattiniLayerField K F E l j S) = algebraMap K _ 1 := by
    rw [map_one]; rfl
  rw [h1]
  exact (fdegFacts_of_deg_poleDivisor K _ (g : ℤ) (fdeg_eq_deg_poleDivisor K _ (g : ℤ)) hK hFM hg).1 1

theorem frattiniLayer_bounded_representatives (hK1 : TowerGaloisKummerGenerated) (hK4 : KummerRootOrderDvdIntermediate) (hK : IsAlgClosed K) (hF : IsFunField K F)
    (hEc : IsAlgClosed E) (hA : Algebra.IsAlgebraic F E) (hl : l.Prime) (hlK : (l : K) ≠ 0)
    (hS : S.Finite) (j : ℕ) [FiniteDimensional F (FrattiniLayerField K F E l j S)] {g s : ℕ}
    (hg : letI := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S); IsGenus K (FrattiniLayerField K F E l j S) g)
    (hPic : letI := intermediateConstantsAlgebra (K := K) (FrattiniLayerField K F E l j S)
      Finite (Pic0Tors K (FrattiniLayerField K F E l j S) l) ∧ Nat.card (Pic0Tors K (FrattiniLayerField K F E l j S) l) ≤ l ^ (2 * g))
    (hOv : (intermediatePlacesOver S (FrattiniLayerField K F E l j S)).Finite) (hs : (intermediatePlacesOver S (FrattiniLayerField K F E l j S)).ncard ≤ s) :
    ∃ r : ℕ, r ≤ l ^ (2 * g + s) ∧ ∃ ys : Fin r → twT K F E l S,
      (∀ t, ys t ^ l ∈ FrattiniLayerField K F E l j S ∧ layerDegree₂ K F E l j S (ys t ^ l) ≤ l * (g + s)) ∧
      FrattiniLayerField K F E l (j + 1) S = adjoinKummerRoots (FrattiniLayerField K F E l j S) ys := by
  classical
  set M := FrattiniLayerField K F E l j S with hMdef
  letI kM := intermediateConstantsAlgebra (K := K) M
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hFM : IsFunField K M := isFunField_intermediateField hK hF M
  obtain ⟨-, hU, hD, -, -, -, -⟩ := PadicSections.V.CBaseT_base K M hFM
  set SM : Finset (HPlace K M) := hOv.toFinset with hSM
  have hSMc : SM.card ≤ s := by rw [hSM, ← Set.ncard_eq_toFinset_card _ hOv]; exact hs
  set U := twU K M SM l with hUdef
  set P := (twPow M l).subgroupOf U with hPdef
  obtain ⟨hQfin, hQcard⟩ := card_units_mod_powers_le_pow SM g l ⟨hK, hFM, hg, hl.one_lt.le, hlK⟩ hPic
  haveI := hQfin
  set r := Nat.card (U ⧸ P) with hr
  have hrle : r ≤ l ^ (2 * g + s) :=
    hQcard.trans (Nat.pow_le_pow_right hl.pos (by omega))
  let e : (U ⧸ P) ≃ Fin r := Finite.equivFin _
  let Ex : (U ⧸ P) → Prop := fun q => ∃ y : twT K F E l S, ∃ u : U,
    (((u : Mˣ) : M) : twT K F E l S) = y ^ l ∧ (QuotientGroup.mk u : U ⧸ P) = q ∧
      layerDegree₂ K F E l j S (y ^ l) ≤ l * (g + s)
  let ys : Fin r → twT K F E l S := fun t =>
    if h : Ex (e.symm t) then Classical.choose h else 1
  have hys : ∀ t, ys t ^ l ∈ M ∧ layerDegree₂ K F E l j S (ys t ^ l) ≤ l * (g + s) := by
    intro t
    by_cases h : Ex (e.symm t)
    · have hy : ys t = Classical.choose h := dif_pos h
      obtain ⟨u, hu, -, hdeg⟩ := Classical.choose_spec h
      rw [hy, ← hu]
      refine ⟨((u : Mˣ) : M).2, ?_⟩
      rw [hu]; exact hdeg
    · have hy : ys t = 1 := dif_neg h
      rw [hy, one_pow, mdeg_one_eq_zero hK hF j]
      exact ⟨M.one_mem, Nat.zero_le _⟩
  refine ⟨r, hrle, ys, hys, ?_⟩
  have hK1j := ((hK1 K F E l S hK hF hEc hA hl hlK hS).2 j)
  rw [hK1j]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hyl
    change y ^ l ∈ M at hyl
    by_cases hy0 : y = 0
    · rw [hy0]; exact (adjoinKummerRoots M ys).zero_mem
    set a : M := ⟨y ^ l, hyl⟩ with ha
    have ha0 : a ≠ 0 := fun h => hy0 (pow_eq_zero_iff hl.ne_zero |>.1 (congrArg Subtype.val h))
    set f : Mˣ := Units.mk0 a ha0 with hfdef
    have hfT : (((f : Mˣ) : M) : twT K F E l S) = y ^ l := rfl
    obtain ⟨Df, hDf⟩ := hD (f : M) f.ne_zero
    have hfU : f ∈ U := ⟨Df, hDf, fun W hW =>
      hK4 K F E l S hK hF hEc hA hl hlK hS M ‹_› y a rfl ha0 Df hDf W
        (fun h => hW (hOv.mem_toFinset.2 h))⟩
    obtain ⟨h, hhdeg⟩ := exists_functionDegree_mul_pow_le hK hFM hg hl.pos SM f hfU
    have hhU : h ^ l ∈ U :=
      (unitDivisor_memU hU hD).2 (fun V _ => dvd_unitDivisor_of_nth_power hU hD ⟨h, rfl⟩ V)
    set q : U ⧸ P := QuotientGroup.mk (⟨f, hfU⟩ : U) with hq
    have hcoe : ((((f * h ^ l : Mˣ) : M)) : twT K F E l S) = (y * ((h : M) : twT K F E l S)) ^ l := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, IntermediateField.coe_mul,
        IntermediateField.coe_pow, hfT, mul_pow]
    have hmem : (y * ((h : M) : twT K F E l S)) ^ l ∈ M := by
      rw [← hcoe]; exact ((f * h ^ l : Mˣ) : M).2
    have hEx : Ex q := by
      refine ⟨y * ((h : M) : twT K F E l S), ⟨f * h ^ l, U.mul_mem hfU hhU⟩, hcoe, ?_, ?_⟩
      · rw [hq, QuotientGroup.eq, Subgroup.mem_subgroupOf]
        refine ⟨h⁻¹, ?_⟩
        simp only [powMonoidHom_apply, Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_pow]
      · unfold layerDegree₂
        rw [dif_pos hmem]
        have hel : (⟨(y * ((h : M) : twT K F E l S)) ^ l, hmem⟩ : M) = (f : M) * (h : M) ^ l := by
          apply Subtype.ext
          show (y * ((h : M) : twT K F E l S)) ^ l = _
          rw [← hcoe, Units.val_mul, Units.val_pow_eq_pow_val]
        rw [hel]
        exact hhdeg.trans (Nat.mul_le_mul_left _ (by omega))
    set t := e q with ht
    have he : e.symm t = q := e.symm_apply_apply q
    have hEx' : Ex (e.symm t) := he ▸ hEx
    have hyt : ys t = Classical.choose hEx' := dif_pos hEx'
    obtain ⟨u, hu, hmk, -⟩ := Classical.choose_spec hEx'
    rw [← hyt] at hu
    rw [he, hq, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hmk
    obtain ⟨w, hw⟩ := hmk
    simp only [powMonoidHom_apply, Subgroup.coe_mul, Subgroup.coe_inv] at hw
    have hfw : (f : Mˣ) = (u : Mˣ) * w ^ l := by rw [hw, mul_inv_cancel_left]
    have hfwT : y ^ l = ys t ^ l * ((w : M) : twT K F E l S) ^ l := by
      rw [← hfT, hfw, Units.val_mul, Units.val_pow_eq_pow_val, IntermediateField.coe_mul,
        IntermediateField.coe_pow, hu]
    have hyq0 : ys t ≠ 0 := by
      intro h0
      have : (((u : Mˣ) : M) : twT K F E l S) = 0 := by rw [hu, h0, zero_pow hl.ne_zero]
      exact (u : Mˣ).ne_zero (Subtype.ext this)
    have hw0 : ((w : M) : twT K F E l S) ≠ 0 := fun h0 => w.ne_zero (Subtype.ext h0)
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hK hlK
    set ι := (algebraMap F (twT K F E l S)).comp (algebraMap K F)
    have hζT := hζ.map_of_injective ι.injective
    have hd0 : ys t * ((w : M) : twT K F E l S) ≠ 0 := mul_ne_zero hyq0 hw0
    have hpow : (y / (ys t * ((w : M) : twT K F E l S))) ^ l = 1 := by
      rw [div_pow, mul_pow, ← hfwT, div_self (pow_ne_zero _ hy0)]
    obtain ⟨i, -, hi⟩ := hζT.eq_pow_of_pow_eq_one hpow
    have hyeq : y = ι ζ ^ i * (ys t * ((w : M) : twT K F E l S)) := by
      rw [hi, div_mul_cancel₀ _ hd0]
    rw [hyeq]
    refine (adjoinKummerRoots M ys).mul_mem (pow_mem (show ι ζ ∈ adjoinKummerRoots M ys from
      (adjoinKummerRoots M ys).algebraMap_mem (algebraMap K F ζ)) i) ((adjoinKummerRoots M ys).mul_mem
        (mem_adjoinKummerRoots M ys t) (le_adjoinKummerRoots M ys (w : M).2))
  · rw [IntermediateField.adjoin_le_iff]
    refine Set.union_subset (fun x hx => IntermediateField.subset_adjoin F _ ?_) ?_
    · show x ^ l ∈ M
      exact pow_mem hx l
    · rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin F _ (hys t).1

end UltralimitFunctionField
end G
end PadicSections
