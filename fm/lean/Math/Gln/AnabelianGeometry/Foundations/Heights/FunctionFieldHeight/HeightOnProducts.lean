import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ParallelogramLaw

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem key_isHeight_height (hE : HtE) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (τ : Ω) (hτ : Transcendental k τ) (z : T.M) (hz : IsAlgebraicOverSimpleExtension k T τ z) :
    IsHt k T τ z (ht k T τ z) := by
  have hex := (hE p K k Ω hp hU h T hT τ hτ z hz).1
  unfold ht
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem heightAdditiveOnProducts_of (hC0 : C0) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hSp0 : RingHomExtendsToSpecialization) (hDv : Dv)
    (productStatement₂ : ThetaProductStatement) (hPj : PolarDivisorStatement) (hS5 : S5) : HeightAdditiveOnProducts := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' τ hτ y y' hy hy'
  have hE := height_existsUnique_of hC0 hS0a hS0b hS0c hSp0 hPj hDv
  have hTT := productStatement₂ p K k Ω hp hU h h' T T' hT hT'
  have hY := Ov_prod_mk T T' hT hT' τ y y' hy hy'
  exact isHeight_prod_eq_add hC0 hS0a hPj hS5 hp hU T T' hT hT' τ hτ y y' hy hy' _ _ _
    (key_isHeight_height hE hp hU _ hTT τ hτ _ hY) (key_isHeight_height hE hp hU T hT τ hτ y hy)
    (key_isHeight_height hE hp hU T' hT' τ hτ y' hy') hTT

end PadicSections.G.ZarhinThetaJacobians
