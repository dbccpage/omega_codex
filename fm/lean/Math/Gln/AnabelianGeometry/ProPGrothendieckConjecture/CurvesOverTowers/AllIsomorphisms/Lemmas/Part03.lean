import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem fixedClassesHaveNoForm_holds : FixedClassesHaveNoForm := by
  intro p _ X hp A e hz ⟨S, fS, fx⟩
  refine ⟨hz, fun t V ρ b c φ L => ?_⟩
  obtain ⟨S', fS', nm⟩ := Nr_Nm hp A
  obtain ⟨U, u⟩ := exists_openSubgroup_res_lift_stabilizer L.2.1.2.2.2.1.2.1.1.1 ((fS.union fS').insert t)
  have key : ∀ σ ∈ U, c = c + ((padicCyclotomicChar σ).1 - 1) * c ∧ ∀ k, σ • φ k = φ k + zC p ((padicCyclotomicChar σ).1 - 1) * φ k := by
    intro σ m
    obtain ⟨g, x, y, rfl⟩ := u σ m
    have n := l2_nat hp L (nm g (Fx_le_Fx_of_subset (fun _ m => .inr (.inr m)) x))
    rw [mem_Fx_iff_forall_apply_eq.1 x t (.inl rfl), y, fx g (Fx_le_Fx_of_subset (fun _ m => .inr (.inl m)) x)] at n
    have a := l2_add hp L L ((X.χ g).1 - 1)
    rw [show e + ((X.χ g).1 - 1) • e = (X.χ g).1 • e by rw [sub_smul, one_smul, add_sub_cancel]] at a
    obtain ⟨h1, h2⟩ := localForm_unique hp n a
    exact ⟨h1, fun k => congrFun h2 k⟩
  constructor
  · have := eq_zero_of_cyclotomicScalar_mul_smul_eq_tate hp U (zC p c) fun σ m _ => by
      rw [galois_smul_zC, ← map_mul]
      exact congrArg _ (by linear_combination -(key σ m).1)
    exact norm_eq_zero.1 ((norm_padicInt_to_padicComplex₂ c).symm.trans (norm_eq_zero.2 this))
  · funext k
    by_contra h
    refine inv_ne_zero h (eq_zero_of_cyclotomicScalar_mul_smul_eq_tate hp U _ fun σ m _ => ?_)
    rw [show σ • (φ k)⁻¹ = (σ • φ k)⁻¹ from map_inv₀ (galoisExtendCompletion σ) _, (key σ m).2 k, map_sub, map_one]
    rw [show φ k + (cyclotomicScalar σ - 1) * φ k = cyclotomicScalar σ * φ k by ring, mul_inv, mul_inv_cancel_left₀ (cyclotomicScalar_ne_zero σ)]
end ProPGrothendieck.CurvesOverTowers
