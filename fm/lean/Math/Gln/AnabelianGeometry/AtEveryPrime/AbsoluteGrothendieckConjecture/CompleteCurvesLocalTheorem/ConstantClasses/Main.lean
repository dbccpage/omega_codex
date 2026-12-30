import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MultiplicityDrop
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.ModuleTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.CosetSeparation

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantClassDimensionBound_of_oneCusp_atEveryPrime (hX : ClosedGroupDataExist₂AtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hO : OneCaseStatementAtEveryPrime p) (hPr : TransportsAndPairsExistAtEveryPrime p) (hT : TransportPreservesMultiplicityAtEveryPrime p)
    (hK : TransportMatrixModCuspsAtEveryPrime p) (hOne : One_Cut_atEveryPrime p) : ConstantClassDimensionBoundAtEveryPrime p := by
  intro X M z x ⟨hfull, _, M0, k, _, hk, hVk⟩ hx hη
  obtain ⟨X1, j, hn, hjc, hji, hjr, hH, hat, hρ⟩ := hO X M.V (isOpen_module_subgroup₂_atEveryPrime M)
  obtain ⟨-, ⟨z0⟩, -, -, h0⟩ := (hX.2.2.2 X).2.2 M0
  obtain ⟨act0, -, -, -, hP0, -⟩ := (h0 z0).2
  by_contra hno
  have key : ∀ f ∈ M0.V, ∃ (a : Fin (M.d + 1) → ℂ_[p]) (b : M.B) (H : Subgroup (padicInertiaSubgroup p)),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ x + ∑ j, z.G.θ j * z.G.io (a j) = z.β b ∧ ∀ τ ∈ H, ∀ j,
        form (z.c j) (M.ab (cosetCocycle₃AtEveryPrime X f τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a j - a j := by
    intro f hf
    have hn1 : ∀ g ∈ M0.V, ∀ w ∈ M.V, g * w * g⁻¹ ∈ M.V := fun g hg w hw => by
      obtain ⟨h1, h2⟩ := (hVk w).1 hw
      refine (hVk _).2 ⟨mul_mem (mul_mem hg h1) (inv_mem hg), ?_⟩
      rw [ab_mul_of_isHom₂ hP0.2.2.1 (mul_mem hg h1) (inv_mem hg), ab_mul_of_isHom₂ hP0.2.2.1 hg h1, ab_inv_of_isHom₂ hP0.2.2.1 hg,
        add_neg_cancel_comm]
      exact h2
    obtain ⟨M1, z1, y, N, g, α, β, yc, hMk, hL, hσ, hu⟩ := exists_isMarkedOneCuspModule_transport_atEveryPrime hX z hfull X1 j hn hjc hji hjr hH hat hρ f
      fun w => ⟨hn1 f hf w, fun h => by simpa [mul_assoc] using hn1 f⁻¹ (inv_mem hf) _ h⟩
    obtain ⟨t, rfl, -⟩ := hPr.1 X X1 M M1 z z1 y N hL
    obtain ⟨hm, he⟩ := hT X X1 M M1 z z1 t x
    obtain ⟨hky, hjk⟩ := (hK X X1 M M1 z z1 t).1 x
    by_cases hq : Eqv z1.β 0 (t.map x)
    · obtain ⟨b, hb⟩ := exists_add_sum_eq_beta_of_eqv_zero_atEveryPrime t hσ hq
      obtain ⟨H', h1, h2⟩ := t.ha
      exact ⟨t.a, b, H', h1, hb, hu ▸ h2⟩
    · have h := hOne X1 M1 z1 (t.map x) g α β yc hMk (by rw [PtAtEveryPrime.Cl, hm]; exact hx)
        (funext fun i => funext fun l => by simpa [hη, hσ, chi] using he hx i l) hq
      simp only [hm, hky, hjk] at h
      exact absurd h hno
  obtain ⟨f, hf, hf1⟩ := hP0.2.2.2.1 fun _ => 1
  obtain ⟨a, b, H1, h1, h2, h3⟩ := key f hf
  obtain ⟨a', b', H2, h1', h2', h3'⟩ := key 1 M0.V.one_mem
  have h4 := ((hVk f).1 (mem_V_of_cosetCocycle_classes_eq_atEveryPrime hX hC z hfull hVk hf x h1 h1' h2 h2' h3 h3')).2 ⟨0, by omega⟩
  rw [hf1] at h4
  exact PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one ((dvd_pow_self _ (by omega)).trans h4))

theorem familyContainsLevel_of_oneCusp_atEveryPrime (hX : ClosedGroupDataExist₂AtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hO : OneCaseStatementAtEveryPrime p) (hPr : TransportsAndPairsExistAtEveryPrime p) (hT : TransportPreservesMultiplicityAtEveryPrime p)
    (hK : TransportMatrixModCuspsAtEveryPrime p) (hS : StepPropertiesAtEveryPrime p) (hOne : One_Cut_atEveryPrime p) : FamilyContainsLevelAtEveryPrime p :=
  familyContainsLevel_of_multiplicityDrops₃_atEveryPrime hC (multiplicityDrops_of_constantClassDimensionBound_atEveryPrime hX hPr hK hC hS (constantClassDimensionBound_of_oneCusp_atEveryPrime hX hC hO hPr hT hK hOne))

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
