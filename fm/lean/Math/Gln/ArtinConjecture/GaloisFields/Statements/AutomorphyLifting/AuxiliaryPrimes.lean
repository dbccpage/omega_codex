import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
set_option autoImplicit false
open scoped Pointwise
open DworkFamily.St ArtinGalois.Data Polynomial
namespace ArtinGalois.AutomorphyLiftingGlobalData
section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}
def Claims11 (d : ReflectionTowerDatum d10) : Prop := ∀ g ∈ d.gs, (∀ n,
  (∀ h ∈ DecompositionGroupAt (d.q g n) ⊓ Gal d9.F, ∀ x ∈ d9.K, h x = x) ∧ (qN d9.F (d.q g n) : ZMod (p ^ n)) = 1 ∧
  (∀ f, IsFrob d9.F (d.q g n) f → ∀ i, ‖((d8.r0 f⁻¹).val.charpoly -
      (X - 1) ^ (d3.b + 1) * (X + 1) ^ d3.b).coeff i‖ < 1)) ∧
  (∀ c, d9.IsAdaptedConjugation c → ∃ n0, ∀ n ≥ n0, ∀ σ ∈ Gal d9.F, ∀ f, IsFrob d9.K (σ • d.q g n) f → Good (p := p) d9.K c f) ∧
  ∀ F', Ground d9.F d10.Ω F' → FiniteDimensional ℚ F' → ∃ n0, ∀ n ≥ n0, ∀ h ∈ DecompositionGroupAt (d.q g n) ⊓ Gal d9.F, ∀ σ ∈ Gal d9.F,
    ∀ x ∈ F', h (σ x) = σ x
end
def LimitPrimeGoodness : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (d11 : ReflectionTowerDatum d10), Claims11 d11
end ArtinGalois.AutomorphyLiftingGlobalData
