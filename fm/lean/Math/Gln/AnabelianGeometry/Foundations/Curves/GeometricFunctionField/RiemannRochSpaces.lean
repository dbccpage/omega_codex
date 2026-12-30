import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import Gln.AnabelianGeometry.Foundations.Curves.GeometricFunctionField.LinearIndependence

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def GeometricCurveProperties : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c g pi => B.IsGenus k L g ∧ (∀ x, B.IsUnif x (algebraMap K L (pi (c.bl x) : K))) ∧ (∀ v, {x | c.bl x = v}.ncard = v.deg) ∧
  (∀ x y, c.bl x = c.bl y ↔ ∃ n : ℕ, c.fr^[n] x = y) ∧ ∀ (D : B.HDiv ka K) (D' : B.HDiv k L), (∀ x, D' x = D (c.bl x)) →
    B.LSp D' = Submodule.span k (algebraMap K L '' (B.LSp D : Set K))

def UniformizerStaysUniformizer : Prop := ForAllGeometricCurves fun _ K _ L _ _ _ _ _ _ _ _ c _ pi => ∀ x, B.IsUnif x (algebraMap K L (pi (c.bl x) : K))
def FibreCardEqDegree : Prop := ForAllGeometricCurves fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ => ∀ v, {x | c.bl x = v}.ncard = v.deg
def FibreIsFrobeniusOrbit : Prop := ForAllGeometricCurves fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ => ∀ x y, c.bl x = c.bl y → ∃ n : ℕ, c.fr^[n] x = y
def SectionsDescendToBase : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (D : B.HDiv ka K) (D' : B.HDiv k L), (∀ x, D' x = D (c.bl x)) →
    B.LSp D' ≤ Submodule.span k (algebraMap K L '' (B.LSp D : Set K))

theorem pow_mem_valuationSubring_iff_of_ne_zero {E : Type} [Field E] (W : ValuationSubring E) {n : ℕ} (hn : n ≠ 0) (a : E) :
    a ^ n ∈ W ↔ a ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hn

theorem geometricCurve_below_frobenius {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hOK : c.IsGeometricCurve g K0 om) (x : B.HPlace k L) : c.bl (c.fr x) = c.bl x := by
  have hφ := hOK.2.2.2.1
  have hx := hOK.2.2.2.2.1
  apply Subtype.ext
  rw [(hx (c.fr x)).2.1, (hx x).1, (hx x).2.1]
  ext f
  simp only [ValuationSubring.mem_comap]
  change c.φ (algebraMap K L f) ∈ x.1 ↔ _
  rw [hφ f]
  exact pow_mem_valuationSubring_iff_of_ne_zero x.1 Nat.card_pos.ne' _

theorem below_iterate_frobenius {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L) {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hOK : c.IsGeometricCurve g K0 om) (x : B.HPlace k L) (n : ℕ) :
    c.bl (c.fr^[n] x) = c.bl x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', geometricCurve_below_frobenius c hOK, ih]

theorem valuation_le_iff_div_mem₄ {E : Type} [Field E] (W : ValuationSubring E) {a b : E} (hb : b ≠ 0) :
    W.valuation a ≤ W.valuation b ↔ a / b ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem valuation_algebraMap_le_zpow_iff_comap {K L : Type} [Field K] [Field L] [Algebra K L] (X : ValuationSubring L) (f t : K) (ht : t ≠ 0)
    (n : ℤ) : X.valuation (algebraMap K L f) ≤ X.valuation (algebraMap K L t) ^ n ↔
      (X.comap (algebraMap K L)).valuation f ≤ (X.comap (algebraMap K L)).valuation t ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀, valuation_le_iff_div_mem₄ _ ((map_ne_zero (algebraMap K L)).2 (zpow_ne_zero n ht)),
    valuation_le_iff_div_mem₄ _ (zpow_ne_zero _ ht), ValuationSubring.mem_comap, map_div₀]

theorem valuation_uniformizer_eq_valuation_uniformizer {F0 E : Type} [Field F0] [Field E] [Algebra F0 E] {x : B.HPlace F0 E} {s s' : E}
    (h : B.IsUnif x s) (h' : B.IsUnif x s') : x.1.valuation s = x.1.valuation s' :=
  le_antisymm (h'.2 s h.1) (h.2 s' h'.1)

theorem inRiemannRoch_algebraMap_pullback {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra k L] [Algebra K L] (bl : B.HPlace k L → B.HPlace ka K) (hbl : ∀ x, (bl x).1 = x.1.comap (algebraMap K L))
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ x, B.IsUnif x (algebraMap K L (pi (bl x) : K))) (D : B.HDiv ka K) (D' : B.HDiv k L)
    (hD : ∀ x, D' x = D (bl x)) (f : K) (hf : B.InL D f) : B.InL D' (algebraMap K L f) := by
  intro x s hs
  rw [← valuation_uniformizer_eq_valuation_uniformizer (hu x) hs, hD, valuation_algebraMap_le_zpow_iff_comap x.1 f _ (pi (bl x)).ne_zero, ← hbl]
  exact hf (bl x) _ (hpi (bl x))

theorem span_image_riemannRochSpace_le {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] [Field L]
    [Algebra k L] [Algebra K L] (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a))
    (bl : B.HPlace k L → B.HPlace ka K) (hbl : ∀ x, (bl x).1 = x.1.comap (algebraMap K L))
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ x, B.IsUnif x (algebraMap K L (pi (bl x) : K))) (D : B.HDiv ka K) (D' : B.HDiv k L)
    (hD : ∀ x, D' x = D (bl x)) :
    Submodule.span k (algebraMap K L '' (B.LSp D : Set K)) ≤ B.LSp D' := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  induction hf using Submodule.span_induction with
  | mem f h => exact Submodule.subset_span (inRiemannRoch_algebraMap_pullback bl hbl pi hpi hu D D' hD f h)
  | zero => simp
  | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : algebraMap K L (r • a) = algebraMap ka k r • algebraMap K L a := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem geometricCurveProperties_of_fibre_of_sections (hu : UniformizerStaysUniformizer) (hf : FibreCardEqDegree) (ho : FibreIsFrobeniusOrbit) (hl : SectionsDescendToBase) : GeometricCurveProperties := by
  intro ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hOK
  have hbl : ∀ x, (c.bl x).1 = x.1.comap (algebraMap K L) := fun x => (hOK.2.2.2.2.1 x).2.1
  have hU := hu ka K k L c g K0 om pi hK hW hpi hOK
  refine ⟨hOK.2.2.2.2.2.2.1.1, hU, hf ka K k L c g K0 om pi hK hW hpi hOK,
    fun x y => ⟨ho ka K k L c g K0 om pi hK hW hpi hOK x y, ?_⟩, fun D D' hD =>
      le_antisymm (hl ka K k L c g K0 om pi hK hW hpi hOK D D' hD) (span_image_riemannRochSpace_le hOK.2.1 c.bl hbl pi hpi hU D D' hD)⟩
  rintro ⟨n, rfl⟩
  exact (below_iterate_frobenius c hOK x n).symm

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
