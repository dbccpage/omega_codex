import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.UnramifiedConverse
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsInTower
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

theorem uset_iff {K M : Type} [Field K] [IsAlgClosed K] [Field M] [Algebra K M]
    (hM : IsFunField K M) (SH : Set (HPlace K M)) (l : ℕ) (u : Mˣ) :
    u ∈ twUSet K M SH (l ^ 1) ↔
      ∀ V : HPlace K M, V ∉ SH → ∃ h : M, h ≠ 0 ∧ V.1.valuation (u : M) = V.1.valuation h ^ l := by
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base K M hM
  constructor
  · rintro ⟨D, hD, hdv⟩ V hV
    obtain ⟨n, hn⟩ := hdv V hV
    obtain ⟨t, ht⟩ := hunif V
    have ht0 : t ≠ 0 := fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero])
    refine ⟨t ^ n, zpow_ne_zero _ ht0, ?_⟩
    rw [hD V t ht, hn, map_zpow₀, pow_one, ← zpow_natCast, ← zpow_mul, mul_comm]
  · intro hv
    obtain ⟨D, hD⟩ := hdiv (u : M) u.ne_zero
    refine ⟨D, hD, fun V hV => ?_⟩
    obtain ⟨h, h0, hvh⟩ := hv V hV
    obtain ⟨Dh, hDh⟩ := hdiv h h0
    obtain ⟨t, ht⟩ := hunif V
    have hpos : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
    have e : V.1.valuation t ^ D V = V.1.valuation t ^ (Dh V * l) := by
      rw [← hD V t ht, hvh, hDh V t ht, ← zpow_natCast, ← zpow_mul]
    have := (zpow_right_strictAnti₀ hpos ht.1).injective e
    rw [pow_one, this]
    exact Dvd.intro_left _ rfl


theorem root_mem_tower_iff_orderDvdOffPlaces (K F E : Type) [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] (l : ℕ)
    (S : Set (HPlace K F)) (hK : IsAlgClosed K) (hF : IsFunField K F) (hE : IsAlgClosed E)
    (hAlg : Algebra.IsAlgebraic F E) (hl : l.Prime) (hlK : (l : K) ≠ 0) (j : ℕ) (z : E)
    (x : FrattiniLayerField K F E l j S) (hx : ((x : twT K F E l S) : E) = z ^ l) (hz : z ≠ 0)
    (hfd : FiniteDimensional F (FrattiniLayerField K F E l j S)) :
    (z ∈ twT K F E l S ↔ OrderDvdOffPlaces K F E l j S x) := by
  classical
  haveI := hK
  haveI : IsGalois F (twT K F E l S) := isGalois_proLTower K F E l S
  have hc : IsClosed ((FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j : Subgroup _) : Set (towerGaloisGroup₂ K F E l S)) := by
    cases j with
    | zero => rw [FrattiniFrame.frattiniSeries₂]; exact isClosed_univ
    | succ j => rw [FrattiniFrame.frattiniSeries₂]; exact Subgroup.isClosed_topologicalClosure _
  have hH : IsOpen ((FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j : Subgroup _) : Set (towerGaloisGroup₂ K F E l S)) := by
    have e := InfiniteGalois.fixingSubgroup_fixedField
      (⟨FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j, hc⟩ : ClosedSubgroup (towerGaloisGroup₂ K F E l S))
    haveI : FiniteDimensional F (IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) := hfd
    have ho := IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.fixedField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j))
    rw [e] at ho
    exact ho
  letI := layerConstantAlgebra (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)
  letI := layerAmbientAlgebra (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)
  have hB : twBase K F E l := ⟨hK, hF, hE, hAlg, hl, hlK⟩
  have hLay := twLayer K F E l S hB _ hH
  have hM : IsFunField K (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) := isFunField_openLayer hK hF _ hH
  have hST : IsScalarTower F (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hHasAlgebraicEntries : Algebra.IsAlgebraic (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E :=
    @Algebra.IsAlgebraic.tower_top F (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E _ _ _ _ _ _ hST hAlg
  have hx0 : (x : towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) ≠ 0 := by
    intro h0
    apply hz
    have h1 : ((x : twT K F E l S) : E) = 0 := by rw [show x = 0 from h0]; rfl
    rw [h1] at hx
    exact pow_eq_zero_iff hl.ne_zero |>.mp hx.symm
  set u : (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j))ˣ := Units.mk0 x hx0 with hudef
  have hu : z ^ (l ^ 1) = algebraMap (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E (u : _) := by
    rw [pow_one]; exact hx.symm
  have hconv := uset_iff hM (layerPlaces₂ (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) l u
  have hDvd : OrderDvdOffPlaces K F E l j S x ↔ ∀ V : HPlace K (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)),
      V ∉ layerPlaces₂ (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j) →
        ∃ h : towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j), h ≠ 0 ∧
          V.1.valuation (u : _) = V.1.valuation h ^ l := by
    constructor
    · intro hd V hV
      exact hd V.1 V.2.2 V.2.1 (fun ⟨V0, h0, e⟩ => hV ⟨V0, h0, e⟩)
    · intro hd W hW hWK hov
      exact hd ⟨W, hWK, hW⟩ (fun ⟨V0, h0, e⟩ => hov ⟨V0, h0, e⟩)
  rw [hDvd, ← hconv]
  constructor
  · intro hzT
    exact mem_kummerUnits_of_root_mem_tower towerUnramifiedOutside_holds hK hE hHasAlgebraicEntries hM _ hl hlK 1 u z hu ((hLay z).2 hzT)
  · intro hu'
    obtain ⟨y0, hy0T, hy0⟩ := exists_root_mem_tower_of_mem_kummerUnits hK hE hM _ hl hlK 1 u hu'
    apply (hLay z).1
    have hy00 : y0 ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy0
      exact u.ne_zero ((algebraMap _ E).injective (by rw [← hy0, map_zero]))
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hK hlK
    have hζE : IsPrimitiveRoot (algebraMap (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E
        (algebraMap K (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) ζ)) l :=
      (hζ.map_of_injective (algebraMap K _).injective).map_of_injective
        (algebraMap (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E).injective
    have h1 : (z / y0) ^ l = 1 := by
      rw [div_pow]
      have e1 := hu; have e2 := hy0
      rw [pow_one] at e1 e2
      rw [e1, e2, div_self]
      rw [← e2]; exact pow_ne_zero _ hy00
    haveI : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨i, -, hi⟩ := hζE.eq_pow_of_pow_eq_one h1
    have hzy : z = y0 * (algebraMap (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) E
        (algebraMap K (towerLayerField (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ K F E l S) l j)) ζ)) ^ i := by
      rw [hi]; field_simp
    rw [hzy]
    exact mul_mem hy0T (pow_mem (IntermediateField.algebraMap_mem _ _) _)

end UltralimitFunctionField
end G
end PadicSections
