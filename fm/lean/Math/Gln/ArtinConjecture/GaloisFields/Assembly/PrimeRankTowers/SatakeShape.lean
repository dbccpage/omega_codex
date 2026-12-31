import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.GammaData
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

def MemShape : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (n e : ℕ), BaseField k →
  Tw.N = 2 * n + 1 → ∀ t ∈ Tw.Floor e, ∀ w : RamanujanSelberg.Pl k, w ∉ Tw.S →
    (∀ z ∈ satAt Tw t w, ‖z‖ = 1) ∧ satAt Tw t (conjOf w) = (satAt Tw t w).map (·⁻¹) ∧
    (conjOf w = w → ∃ l : Fin n → ℂ, satAt Tw t w = {1} + ∑ j, {l j, (l j)⁻¹})

def G1trueF : Prop := MemShape → G1true
end ArtinGalois.PW
