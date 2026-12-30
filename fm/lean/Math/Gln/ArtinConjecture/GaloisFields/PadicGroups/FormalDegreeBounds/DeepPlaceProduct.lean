import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.InverseFormalDegree
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

theorem q_nonneg (w : RamanujanSelberg.Pl k) : 0 ≤ RamanujanSelberg.q w := by unfold RamanujanSelberg.q; positivity

theorem T_rpow (Tw : Tower2 k) (e : ℕ) (x : ℝ) :
    Tw.T e ^ x = ∏ v ∈ (PlacesOfRealSubfield Tw).filter (fun v => v.1 ∈ Tw.Sd), RamanujanSelberg.q v.1 ^ ((2 * e : ℝ) * x) := by
  unfold Tower.T
  rw [Finset.prod_pow, prod_Sd, ← pow_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.prod_nonneg fun v _ => q_nonneg v.1),
    Real.finset_prod_rpow _ _ (fun v _ => q_nonneg v.1)]
  congr 1
  push_cast
  ring

theorem prod_two_sided {ι : Type} (s : Finset ι) (b lo hi : ι → ℝ) (h0 : ∀ v ∈ s, 0 ≤ lo v)
    (h : ∀ v ∈ s, lo v ≤ b v ∧ b v ≤ hi v) : ∏ v ∈ s, lo v ≤ ∏ v ∈ s, b v ∧ ∏ v ∈ s, b v ≤ ∏ v ∈ s, hi v := by
  refine ⟨Finset.prod_le_prod₀ h0 fun v hv => (h v hv).1, Finset.prod_le_prod₀ (fun v hv => (h0 v hv).trans (h v hv).1)
    fun v hv => (h v hv).2⟩

end ArtinGaloisProofs.SplitPlacesMass
