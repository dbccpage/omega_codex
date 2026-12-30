import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.SeparationModuloLattice

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cubicThetaProduct_const {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (b₀ : T.M) :
    T.ThetaTranslateProduct (fun _ : Fin 3 => b₀) = fun Y => T.ϑ (Y + b₀) ^ 3 := by
  funext Y; simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_const]

theorem cubicThetaProduct_ratios_regular (hS0a : S0a) (hS0b : S0b) (hC0 : C0) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {b₀ : T.M} (hb : T.IsFixedOverSubfield (k0 K k Ω) b₀)
    (B : Fin 3 → T.M) (hB : ∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) (hs : ∑ i, B i = 3 • b₀) :
    T.IsRationalPeriodicFunction (k0 K k Ω) (fun Y => T.ϑ (Y + b₀) ^ 3) (fun Y => T.ThetaTranslateProduct B Y / T.ϑ (Y + b₀) ^ 3) ∧
    T.IsRationalPeriodicFunction (k0 K k Ω) (T.ThetaTranslateProduct B) (fun Y => T.ϑ (Y + b₀) ^ 3 / T.ThetaTranslateProduct B Y) := by
  have hcl := (hC0 p K k Ω hp hU).1
  have hA : T.IsFixedOverSubfield (k0 K k Ω) (3 • b₀) := thetaPoint_fixed_nsmul 3 hb
  have hsA := (hS0a p K k Ω hp hU h T hT _ hcl).1
  have h1 : T.ThetaTranslateProduct B ∈ T.Sec (k0 K k Ω) 3 (3 • b₀) := by
    have := hsA 3 B (by norm_num) hB; rwa [hs] at this
  have h0 : T.ThetaTranslateProduct (fun _ : Fin 3 => b₀) ∈ T.Sec (k0 K k Ω) 3 (3 • b₀) := by
    have := hsA 3 (fun _ => b₀) (by norm_num) (fun _ => hb)
    simpa [Finset.sum_const] using this
  rw [cubicThetaProduct_const] at h0
  have hb1 := hS0b p K k Ω hp hU h T hT _ hcl 3 (3 • b₀) _ (by norm_num) hA h1
  have hb0 := hS0b p K k Ω hp hU h T hT _ hcl 3 (3 • b₀) _ (by norm_num) hA h0
  exact ⟨hb1.2.2.2 _ h0, hb0.2.2.2 _ h1⟩

end PadicSections.G.Mv
