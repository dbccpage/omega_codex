import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.BaseChange.Classes
import Gln.AnabelianGeometry.Foundations.Curves.Curves.QuarticCoverPlaces.PlaceAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.LocalUnits
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.ChartAtInfinity

noncomputable section

open Polynomial

namespace PadicSections
namespace J

universe u

section
variable {Om Om' F F' : Type u} [Field Om] [Field Om'] [Field F] [Algebra Om F] [Field F']
  [Algebra Om' F'] {j : Om →+* Om'} {φ : F →+* F'}

theorem place_comap_valuation_le_iff (V' : B.HPlace Om' F') (a b : F) :
    (V'.1.comap φ).valuation a ≤ (V'.1.comap φ).valuation b ↔
      V'.1.valuation (φ a) ≤ V'.1.valuation (φ b) := by
  have e : ((V'.1.comap φ).valuation).IsEquiv (V'.1.valuation.comap φ) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply,
      ValuationSubring.valuation_le_one_iff]
    exact ValuationSubring.mem_comap
  simpa using e a b

theorem place_comap_valuation_lt_one_iff (V' : B.HPlace Om' F') (a : F) :
    (V'.1.comap φ).valuation a < 1 ↔ V'.1.valuation (φ a) < 1 := by
  have := place_comap_valuation_le_iff (φ := φ) V' 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem place_comap_ne_top₃ (V' : B.HPlace Om' F') {z : F} (hz : z ≠ 0)
    (h : V'.1.valuation (φ z) < 1) : V'.1.comap φ ≠ ⊤ := by
  intro hT
  have h1 : z⁻¹ ∈ V'.1.comap φ := hT ▸ ValuationSubring.mem_top _
  rw [ValuationSubring.mem_comap, map_inv₀, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at h1
  have h0 : V'.1.valuation (φ z) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero φ).2 hz
  exact absurd h (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1))

theorem uniformizers_valuation_eq {K L : Type u} [Field K] [Field L] [Algebra K L] {V : B.HPlace K L}
    {s s' : L} (hs : B.IsUnif V s) (hs' : B.IsUnif V s') : V.1.valuation s = V.1.valuation s' :=
  le_antisymm (hs'.2 s hs.1) (hs.2 s' hs'.1)

def PlacePreimage₂ (hc : ∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c)) (V' : B.HPlace Om' F')
    (hT : V'.1.comap φ ≠ ⊤) : B.HPlace Om F :=
  ⟨V'.1.comap φ, fun c => by rw [ValuationSubring.mem_comap, hc]; exact V'.2.1 _, hT⟩

theorem valuation_map_eq_uniformizer_zpow {W : B.HPlace Om F} {V' : B.HPlace Om' F'} (hW : V'.1.comap φ = W.1) {t : F}
    {t' : F'} (ht1 : B.IsUnif V' (φ t)) (ht' : B.IsUnif V' t') {h : F} {n : ℤ}
    (hh : W.1.valuation h = W.1.valuation t ^ n) :
    V'.1.valuation (φ h) = V'.1.valuation t' ^ n := by
  have e : ∀ a b : F, W.1.valuation a ≤ W.1.valuation b ↔
      V'.1.valuation (φ a) ≤ V'.1.valuation (φ b) := fun a b => by
    rw [← hW]; exact place_comap_valuation_le_iff V' a b
  rw [← map_zpow₀] at hh
  have h1 : V'.1.valuation (φ h) = V'.1.valuation (φ (t ^ n)) :=
    le_antisymm ((e _ _).1 hh.le) ((e _ _).1 hh.ge)
  rw [h1, map_zpow₀, map_zpow₀, uniformizers_valuation_eq ht1 ht']

variable {f : Om[X]} (C : K.KCurve Om F f) (C' : K.KCurve Om' F' (f.map j))

theorem at_iff_at_map (hc : ∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c))
    (hx : φ C.x = C'.x) (hy : φ C.y = C'.y) {W : B.HPlace Om F} {V' : B.HPlace Om' F'}
    (hW : V'.1.comap φ = W.1) (a b : Om) : C.IsFirstChartPoint W a b ↔ C'.IsFirstChartPoint V' (j a) (j b) := by
  have e1 : ∀ z, W.1.valuation z < 1 ↔ V'.1.valuation (φ z) < 1 := fun z => by
    rw [← hW]; exact place_comap_valuation_lt_one_iff V' z
  unfold K.KCurve.IsFirstChartPoint
  rw [e1, e1, map_sub φ, map_sub φ, hx, hy, hc, hc]

theorem at2_iff (hc : ∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c))
    (hx : φ C.x = C'.x) (hy : φ C.y = C'.y) {W : B.HPlace Om F} {V' : B.HPlace Om' F'}
    (hW : V'.1.comap φ = W.1) (g : ℕ) (u w : Om) :
    C.IsSecondChartPoint g W u w ↔ C'.IsSecondChartPoint g V' (j u) (j w) := by
  have e1 : ∀ z, W.1.valuation z < 1 ↔ V'.1.valuation (φ z) < 1 := fun z => by
    rw [← hW]; exact place_comap_valuation_lt_one_iff V' z
  unfold K.KCurve.IsSecondChartPoint
  rw [e1, e1, map_sub φ, map_sub φ, map_inv₀ φ, map_div₀ φ, map_pow φ, hx, hy, hc, hc]

theorem exists_place_comap_eq₇ [IsAlgClosed Om] (hPt : K.PlaceAtSomeChartPoint.{u}) (hOn : K.PlacePointOnCurve.{u}) (hU : K.CurvePointPlaceUnique.{u})
    (hc : ∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c))
    (hx : φ C.x = C'.x) (hy : φ C.y = C'.y) {g : ℕ} (hs : K.KSmooth f g) (V : B.HPlace Om F) :
    ∃ V' : B.HPlace Om' F', V'.1.comap φ = V.1 := by
  have hs' := smooth_map_of_smooth j hs
  rcases hPt Om F f g C hs V with ⟨a, b, hab⟩ | ⟨w, hw⟩
  · have hb := (hOn Om F f g C hs V).1 a b hab
    obtain ⟨V', hV'⟩ := K.s4PlaceS_proof Om' F' (f.map j) g C' hs' (j a) (j b) (by
      rw [← map_pow, hb, coe_aeval_eq_eval, eval_map, eval₂_hom])
    have hz : V'.1.valuation (φ (C.x - algebraMap Om F a)) < 1 := by
      rw [map_sub φ, hx, hc]; exact hV'.1
    have hT := place_comap_ne_top₃ V' (K.x_sub_algebraMap_ne_zero C a) hz
    refine ⟨V', ?_⟩
    have h1 : C.IsFirstChartPoint (PlacePreimage₂ hc V' hT) a b := (at_iff_at_map C C' hc hx hy rfl a b).2 hV'
    have := (hU Om F f g C hs _ V).1 a b h1 hab
    rw [← this]; rfl
  · have hb := (hOn Om F f g C hs V).2 w hw
    obtain ⟨V', hV'⟩ := K.s4PlaceS2_proof Om' F' (f.map j) g C' hs' (j w) (by
      rw [← map_pow, hb, coeff_map])
    have hz : V'.1.valuation (φ (C.x⁻¹ - algebraMap Om F 0)) < 1 := by
      rw [map_sub φ, map_inv₀ φ, hx, hc, map_zero]; exact hV'.1
    have hne : C.x⁻¹ - algebraMap Om F 0 ≠ 0 := by
      rw [map_zero, sub_zero]; exact inv_ne_zero (K.octic_x_ne_zero C)
    have hT := place_comap_ne_top₃ V' hne hz
    refine ⟨V', ?_⟩
    have h1 : C.IsSecondChartPoint g (PlacePreimage₂ hc V' hT) 0 w :=
      (at2_iff C C' hc hx hy rfl g 0 w).2 (by rw [map_zero]; exact hV')
    have := (hU Om F f g C hs _ V).2 w h1 hw
    rw [← this]; rfl

theorem mapDomain_mem_principal_of_baseChange [IsAlgClosed Om] [IsAlgClosed Om'] (hPt : K.PlaceAtSomeChartPoint.{u}) (hU : K.CurvePointPlaceUnique.{u})
    (hUn : K.HyperellipticUniformizers.{u}) (hc : ∀ c, φ (algebraMap Om F c) = algebraMap Om' F' (j c))
    (hx : φ C.x = C'.x) (hy : φ C.y = C'.y) {g : ℕ} (hs : K.KSmooth f g)
    {τ : B.HPlace Om F → B.HPlace Om' F'} (hτ : ∀ V, (τ V).1.comap φ = V.1)
    (hτi : Function.Injective τ) {D : B.HDiv Om F} (hD : D ∈ B.Prin Om F) :
    Finsupp.mapDomain τ D ∈ B.Prin Om' F' := by
  have hs' := smooth_map_of_smooth j hs
  obtain ⟨h, hh0, hh⟩ := hD
  refine ⟨φ h, (map_ne_zero φ).2 hh0, fun V' t' ht' => ?_⟩
  by_cases hT : V'.1.comap φ = ⊤
  · have hn : V' ∉ Set.range τ := by
      rintro ⟨V, rfl⟩; exact V.2.2 ((hτ V).symm.trans hT)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hn, zpow_zero]
    have m1 : φ h ∈ V'.1 := by
      rw [← ValuationSubring.mem_comap, hT]; exact ValuationSubring.mem_top _
    have m2 : φ h⁻¹ ∈ V'.1 := by
      rw [← ValuationSubring.mem_comap, hT]; exact ValuationSubring.mem_top _
    rw [← ValuationSubring.valuation_le_one_iff] at m1 m2
    rw [map_inv₀ φ, map_inv₀] at m2
    have h0 : V'.1.valuation (φ h) ≠ 0 := by
      rw [Ne, Valuation.zero_iff]; exact (map_ne_zero φ).2 hh0
    exact le_antisymm m1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 m2)
  · obtain ⟨W, hW⟩ : ∃ W : B.HPlace Om F, V'.1.comap φ = W.1 := ⟨PlacePreimage₂ hc V' hT, rfl⟩
    have hDV : ∀ V'' : B.HPlace Om' F', V' = τ W → Finsupp.mapDomain τ D V' = D W := by
      intro _ hv; rw [hv]; exact Finsupp.mapDomain_apply_of_injective hτi D W
    rcases hPt Om F f g C hs W with ⟨a, b, hab⟩ | ⟨w, hw⟩
    · have hA := (at_iff_at_map C C' hc hx hy hW a b).1 hab
      have hA2 := (at_iff_at_map C C' hc hx hy (hτ W) a b).1 hab
      have hv : V' = τ W := (hU Om' F' (f.map j) g C' hs' V' (τ W)).1 _ _ hA hA2
      rw [hDV V' hv]
      by_cases hb : b = 0
      · subst hb
        have hA0 : C'.IsFirstChartPoint V' (j a) 0 := by rw [map_zero] at hA; exact hA
        have ht1 : B.IsUnif V' (φ C.y) := by
          rw [hy]; exact (hUn Om' F' (f.map j) g C' hs' V').2.1 (j a) hA0
        exact valuation_map_eq_uniformizer_zpow hW ht1 ht' (hh W C.y ((hUn Om F f g C hs W).2.1 a hab))
      · have ht1 : B.IsUnif V' (φ (C.x - algebraMap Om F a)) := by
          rw [map_sub φ, hx, hc]
          exact (hUn Om' F' (f.map j) g C' hs' V').1 (j a) (j b) hA ((map_ne_zero j).2 hb)
        exact valuation_map_eq_uniformizer_zpow hW ht1 ht' (hh W _ ((hUn Om F f g C hs W).1 a b hab hb))
    · have hA := (at2_iff C C' hc hx hy hW g 0 w).1 hw
      have hA2 := (at2_iff C C' hc hx hy (hτ W) g 0 w).1 hw
      rw [map_zero] at hA hA2
      have hv : V' = τ W := (hU Om' F' (f.map j) g C' hs' V' (τ W)).2 _ hA hA2
      rw [hDV V' hv]
      by_cases hw0 : w = 0
      · subst hw0
        rw [map_zero] at hA
        have ht1 : B.IsUnif V' (φ (C.y / C.x ^ (g + 1))) := by
          rw [map_div₀ φ, map_pow φ, hx, hy]; exact (hUn Om' F' (f.map j) g C' hs' V').2.2.2 hA
        exact valuation_map_eq_uniformizer_zpow hW ht1 ht' (hh W _ ((hUn Om F f g C hs W).2.2.2 hw))
      · have ht1 : B.IsUnif V' (φ C.x⁻¹) := by
          rw [map_inv₀ φ, hx]
          exact (hUn Om' F' (f.map j) g C' hs' V').2.2.1 (j w) hA ((map_ne_zero j).2 hw0)
        exact valuation_map_eq_uniformizer_zpow hW ht1 ht' (hh W _ ((hUn Om F f g C hs W).2.2.1 w hw hw0))

end

theorem exists_class_map_of_embedding (hPt : K.PlaceAtSomeChartPoint.{u}) (hOn : K.PlacePointOnCurve.{u}) (hU : K.CurvePointPlaceUnique.{u})
    (hUn : K.HyperellipticUniformizers.{u}) : ClassMapOfEmbedding.{u} := by
  intro Om Om' F F' _ _ _ _ _ _ _ _ j f g C C' hs φ hc hx hy
  choose τ hτ using exists_place_comap_eq₇ C C' hPt hOn hU hc hx hy hs
  have hτi : Function.Injective τ := fun V W h =>
    Subtype.ext ((hτ V).symm.trans ((congrArg (fun X : B.HPlace Om' F' => X.1.comap φ) h).trans
      (hτ W)))
  let bcD : B.HDiv Om F →+ B.HDiv Om' F' := Finsupp.mapDomain.addMonoidHom τ
  refine ⟨τ, QuotientAddGroup.map _ _ bcD (fun D hD => mapDomain_mem_principal_of_baseChange C C' hPt hU hUn hc hx hy hs
    hτ hτi hD), hτ, fun V a b h => (at_iff_at_map C C' hc hx hy (hτ V) a b).1 h,
    fun V w h => ?_, fun V => ?_⟩
  · have := (at2_iff C C' hc hx hy (hτ V) g 0 w).1 h
    rwa [map_zero] at this
  · change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    simp [bcD, Finsupp.mapDomain_single]

end J
end PadicSections

end
