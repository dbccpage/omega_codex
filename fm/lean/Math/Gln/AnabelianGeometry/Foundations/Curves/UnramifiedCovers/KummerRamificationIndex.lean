import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.KummerFibres
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree

noncomputable section

namespace PadicSections
namespace G
namespace KummerTowerIndexOne

open B V K

section Le
variable {k L F' : Type} [Field k] [Field L] [Field F'] [Algebra k L] [Algebra k F']
  [Algebra L F'] [IsScalarTower k L F']

theorem le_iff (hfd : FiniteDimensional L F') (W : HPlace k F') (x y : L) :
    (KummerCoverPlaceMap.res hfd W).1.valuation x ≤ (KummerCoverPlaceMap.res hfd W).1.valuation y ↔
      W.1.valuation (algebraMap L F' x) ≤ W.1.valuation (algebraMap L F' y) := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero_iff _ (algebraMap L F').injective).symm
  · have h1 : 0 < (KummerCoverPlaceMap.res hfd W).1.valuation y := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hy
    have hy' : algebraMap L F' y ≠ 0 := (map_ne_zero _).2 hy
    have h2 : 0 < W.1.valuation (algebraMap L F' y) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hy'
    rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← map_div₀,
      KummerCoverPlaceMap.res_mem]

theorem lt_iff (hfd : FiniteDimensional L F') (W : HPlace k F') (x y : L) :
    (KummerCoverPlaceMap.res hfd W).1.valuation x < (KummerCoverPlaceMap.res hfd W).1.valuation y ↔
      W.1.valuation (algebraMap L F' x) < W.1.valuation (algebraMap L F' y) := by
  rw [← not_le, ← not_le, le_iff]

end Le

theorem gen_top (K E : Type) [Field K] [Field E] [Algebra K E] (α : E) :
    IntermediateField.adjoin K {IntermediateField.AdjoinSimple.gen K α} = ⊤ := by
  apply IntermediateField.map_injective (IntermediateField.val (IntermediateField.adjoin K ({α} : Set E)))
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, trivial, rfl⟩
  · rintro ⟨y, -, rfl⟩
    exact y.2

section Main
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F']

theorem eq_one_iff {L : Type} [Field L] [Algebra k L] [Algebra L F'] [IsScalarTower k L F']
    (hfd : FiniteDimensional L F') (W : HPlace k F') (x : L) :
    (KummerCoverPlaceMap.res hfd W).1.valuation x = 1 ↔ W.1.valuation (algebraMap L F' x) = 1 := by
  have h1 := le_iff hfd W x 1
  have h2 := le_iff hfd W 1 x
  rw [map_one, map_one] at h1 h2
  constructor
  · intro h; exact le_antisymm (h1.1 h.le) (h2.1 h.ge)
  · intro h; exact le_antisymm (h1.2 h.le) (h2.2 h.ge)

def Claim (hfd : FiniteDimensional F F') (L : IntermediateField F F') : Prop :=
  ∀ (W : HPlace k F') (t : F), IsUnif (KummerCoverPlaceMap.res hfd W) t → ∀ a ∈ L,
    W.1.valuation a < 1 → W.1.valuation a ≤ W.1.valuation (algebraMap F F' t)

theorem claim_bot (hfd : FiniteDimensional F F') : Claim (k := k) hfd ⊥ := by
  intro W t ht a ha hlt
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.1 ha
  have h1 : (KummerCoverPlaceMap.res hfd W).1.valuation x < (KummerCoverPlaceMap.res hfd W).1.valuation 1 :=
    (lt_iff hfd W x 1).2 (by simpa using hlt)
  have h2 := ht.2 x (by simpa using h1)
  exact (le_iff hfd W x t).1 h2

instance towerMid (L : IntermediateField F F') (E : IntermediateField L F') :
    IsScalarTower k L E :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by
    change algebraMap k F' x = algebraMap L F' (algebraMap k L x)
    rw [← IsScalarTower.algebraMap_apply])

theorem claim_step [IsAlgClosed k] (hF : IsFunField k F) (hfd : FiniteDimensional F F') {n : ℕ}
    (hn : 1 ≤ n) (hnk : (n : k) ≠ 0) (L : IntermediateField F F') (hL : Claim (k := k) hfd L)
    {r : F'} {f : F} {D : HDiv k F} (hf0 : f ≠ 0) (hfD : IsDivOf k F f (n • D))
    (hr : r ^ n = algebraMap F F' f) :
    Claim (k := k) hfd ((IntermediateField.adjoin L ({r} : Set F')).restrictScalars F) := by
  intro W t ht a ha hlt
  set E := IntermediateField.adjoin L ({r} : Set F') with hE
  have hfdL : FiniteDimensional L F' := inferInstance
  have hfdE : FiniteDimensional E F' := inferInstance
  have hFL : IsFunField k L := isFunField_of_finiteDimensional₅ hF
  have hint : IsIntegral L r := Algebra.IsIntegral.isIntegral r
  have hLE : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hint
  have hFE : IsFunField k E := isFunField_of_finiteDimensional₅ hFL
  set V := KummerCoverPlaceMap.res hfdL W with hV
  set tL : L := algebraMap F L t with htL
  have hcoe : ∀ z : F, algebraMap L F' (algebraMap F L z) = algebraMap F F' z := fun z => rfl
  have htW : W.1.valuation (algebraMap F F' t) < 1 := by
    have := (lt_iff hfd W t 1).1 (by simpa using ht.1)
    simpa using this
  have htV : IsUnif V tL := by
    refine ⟨?_, fun b hb => ?_⟩
    · have := (lt_iff hfdL W tL 1).2 (by rw [map_one, hcoe]; exact htW)
      simpa using this
    · have hb' : W.1.valuation (algebraMap L F' b) < 1 := by
        have := (lt_iff hfdL W b 1).1 (by simpa using hb)
        simpa using this
      exact (le_iff hfdL W b tL).2 (hL W t ht b b.2 hb')
  obtain ⟨DL, hDL⟩ := (CBaseT_base k L hFL).2.2.1 (algebraMap F L f)
    ((map_ne_zero _).2 hf0)
  have ht0 := Voc_unif_ne_zero _ ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  set m : ℤ := (n • D) (KummerCoverPlaceMap.res hfd W) with hm
  have hu : (KummerCoverPlaceMap.res hfd W).1.valuation (f / t ^ m) = 1 := by
    rw [map_div₀, map_zpow₀, hfD _ t ht, div_self (zpow_ne_zero _ ht0)]
  have hu' : V.1.valuation (algebraMap F L (f / t ^ m)) = 1 :=
    (eq_one_iff hfdL W _).2 (by rw [hcoe]; exact (eq_one_iff hfd W _).1 hu)
  have htV0 := Voc_unif_ne_zero _ htV
  have hvf : V.1.valuation (algebraMap F L f) = V.1.valuation tL ^ m := by
    have h := hu'
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀] at h
    rw [div_eq_one_iff_eq (zpow_ne_zero _ htV0)] at h
    exact h
  have hDV : DL V = m := by
    have h1 := (hDL V tL htV).symm.trans hvf
    exact zpow_right_injective₀ (zero_lt_iff.2 htV0) htV.1.ne h1
  have hdvd : (n : ℤ) ∣ DL V := by
    rw [hDV, hm, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  let C : KummerCover k L n (algebraMap F L f) :=
    { E := E
      y := IntermediateField.AdjoinSimple.gen L r
      pow := Subtype.ext (by simpa using hr)
      gen := gen_top L F' r
      ff := hFE }
  set WE : HPlace k E := KummerCoverPlaceMap.res hfdE W with hWE
  have hover : FunctionFieldPlaceLiesOver (E := C.E) WE V := by
    unfold FunctionFieldPlaceLiesOver
    ext b
    rw [ValuationSubring.mem_comap]
    change algebraMap L E b ∈ (KummerCoverPlaceMap.res hfdE W).1 ↔ b ∈ (KummerCoverPlaceMap.res hfdL W).1
    rw [← KummerCoverPlaceMap.res_mem, ← KummerCoverPlaceMap.res_mem]
    rfl
  have hunif := kummerUnramified_of kummerCoverDegree_holds k L hFL n (algebraMap F L f) DL V hnk hn hDL hdvd C
    WE hover tL htV
  have haE : a ∈ E := ha
  set a' : E := ⟨a, haE⟩
  have hlt' : WE.1.valuation a' < 1 := by
    have := (lt_iff hfdE W a' 1).2 (by simpa using hlt)
    simpa using this
  have h1 := hunif.2 a' hlt'
  have h2 := (le_iff hfdE W a' (algebraMap L E tL)).1 h1
  exact h2

end Main

end KummerTowerIndexOne
end G
end PadicSections
