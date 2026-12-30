import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.HeatEquation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix ProP.Family Two.Model
open ProP.Count (Mat)
open Complex (I)
open scoped Real

variable {g : ℕ} {Ω : Mat g ℂ}

theorem cocycle_riemannForm (a x : Fin (g + g) → ℂ) :
    cocycle (riemannForm ℤ g) a x = Complex.exp (π * I * (a ⬝ᵥ riemannForm ℂ g *ᵥ x)) := by
  have : (riemannForm ℤ g).map Int.cast = riemannForm ℂ g := by
    simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]
  rw [cocycle, this]

theorem thetaGerm_origin (Ω : Mat g ℂ) (β : Quarter g) :
    thetaGerm Ω 1 0 β = complexWeyl (fun i => (β i : ℕ) / 4) (complexTheta Ω) := by
  ext u
  simp [thetaGerm, complexWeyl, ← Pi.zero_def]

theorem thetaGerm_origin_zero (Ω : Mat g ℂ) (β : Quarter g) : thetaGerm Ω 1 0 β 0 = null Ω β := by
  simp [thetaGerm_origin, complexWeyl, null, coord, theta, complexTheta]

theorem thetaGerm_mem (h : IsPeriodMatrix Ω) (β : Quarter g) :
    thetaGerm Ω 1 0 β ∈ thetaFunctions Ω (riemannForm ℤ g) := by
  refine ⟨fun x => analyticAt_thetaGerm (Ω := fun _ => Ω) h (fun _ _ => analyticAt_const) analyticAt_id ..,
    fun v hv x => by rw [thetaGerm_add h.1 hv, cocycle_riemannForm], fun n x => ?_⟩
  simp only [cocycle_riemannForm, thetaGerm_origin, complexWeyl, complexTheta_eq, ← tsum_mul_left,
    ← Complex.exp_add]
  refine Eq.trans (tsum_congr fun m => ?_) ((Equiv.addRight fun i => 4 * n (Fin.castAdd g i)).tsum_eq _)
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ i : Fin g, (((β (i.castAdd g) : ℕ) + 4 * m i +
    8 * n (i.castAdd g)) * n (i.natAdd g) - n (i.castAdd g) * (β (i.natAdd g) : ℕ)), ?_⟩
  have shift (c) : (fun i => (m i : ℂ)) + topCharacteristic₂ ((x + fun i => (4 * n i : ℂ)) + c) =
      (fun i => ((Equiv.addRight (fun i => 4 * n (Fin.castAdd g i)) m i : ℤ) : ℂ)) + topCharacteristic₂ (x + c) := by
    ext i
    simp [topCharacteristic_apply]
    ring
  simp only [riemannForm_eq, exponent, shift]
  simp only [dotProduct, Int.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, topCharacteristic_apply, bottom_apply, Equiv.coe_addRight, smul_eq_mul]
  push_cast
  ring

theorem thetaForm_eq (s : Quarter g → ℂ) : thetaForm Ω s = fun x => ∑ β, s β * thetaGerm Ω 1 0 β x := by
  ext x
  simp [thetaForm, Fintype.linearCombination_apply]

theorem thetaForm_mem_thetaFunctions (h : IsPeriodMatrix Ω) (s : Quarter g → ℂ) :
    thetaForm Ω s ∈ thetaFunctions Ω (riemannForm ℤ g) :=
  Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (thetaGerm_mem h β)

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
