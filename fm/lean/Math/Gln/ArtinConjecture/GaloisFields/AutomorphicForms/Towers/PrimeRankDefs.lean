import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.FieldTowers
open DworkFamily.St

def BaseField' (k : Fld) [NumberField k] [IsCMField k] : Prop := AutomorphicTensorProduct.Base k

variable {k : Fld} [NumberField k] [IsCMField k]

structure Tower2 (k : Fld) [NumberField k] [IsCMField k] extends Tower k where
  prime : N.Prime
  gap2 : GapGe l 2
  e0 : N ≤ e₀

namespace Tower2
variable (Tw : Tower2 k)
def Member (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k) : Prop :=
  Polarised Tw.N f ∧ HasWeight Tw.l f ∧ (∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, RamanujanSelberg.Sat w.1 f.φ (t w)) ∧
    (∀ w ∈ Tw.Sd, Elliptic e w f) ∧ ∀ w ∈ Tw.Sf, CondLe Tw.e₀ w f ∧ ArtinGalois.Aut.IsSupercuspidalAt w f.φ
def Floor (e : ℕ) : Set Tw.Dat := {t | ∃ f, Tw.Member e t f}
end Tower2

def H' (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] (hK : k ≤ K) : Prop :=
  ∀ N₀ : ℕ, ∃ N ≥ N₀, N.Prime ∧ ∀ g₀ : ℕ, ∃ Tw : Tower2 k, Tw.N = N ∧ g₀ ≤ Tw.Gap ∧
    ∃ δ > (0 : ℝ), ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ e : ℕ, x ≤ e ∧ (e : ℝ) ≤ 2 * x ∧
      δ * Tw.T e ^ ((Tw.N * (Tw.N + 1) : ℕ) / 4 : ℝ) ≤ {t ∈ Tw.Floor e | WeakBCDat hK t ∧
        ∀ (M : Fld) [NumberField M] (hM : k ≤ M), ALayer k' L M → WeakBCDat hM t}.ncard

def A01' : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] (hS : Setting k k' L K),
  BaseField' k → H' k k' L K (hS.le1.trans hS.le2) →
    ∀ f : RamanujanSelberg.Form K, ArtinGalois.Aut.Sph f.φ → letI := ArtinGalois.alg (hS.le1.trans hS.le2); ∃ B : RamanujanSelberg.RealIsobaricSum k, ArtinGalois.Aut.WeakInd f B

def InducibilityHypothesisPrimeRank (L₀ K₀ : Fld) : Prop := ∀ P : Finset ℕ, ∃ (k k' : Fld) (_ : NumberField k) (_ : IsCMField k)
  (_ : NumberField k') (_ : NumberField ↥(K₀ ⊔ k')) (hS : Setting k k' (L₀ ⊔ k') (K₀ ⊔ k')),
  BaseField' k ∧ IsGalois ℚ k' ∧ (∀ a b : k' ≃ₐ[ℚ] k', a * b = b * a) ∧
  (∀ p ∈ P, p.Prime → SplitsCompletely p k') ∧ H' k k' (L₀ ⊔ k') (K₀ ⊔ k') (hS.le1.trans hS.le2)

def InducibleOfHypothesisPrimeRank : Prop := ∀ (L₀ K₀ : Fld) [NumberField K₀], FiniteDimensional ℚ L₀ → Normal ℚ L₀ → K₀ ≤ L₀ →
  InducibilityHypothesisPrimeRank L₀ K₀ → ArtinGalois.Aut.Inducible K₀
end ArtinGalois.FieldTowers
