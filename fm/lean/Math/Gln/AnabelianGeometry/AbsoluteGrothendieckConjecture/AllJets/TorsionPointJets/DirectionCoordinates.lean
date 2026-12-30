import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.IntegralWeights.JetFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetImplications
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.LatticeMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.T0 (WtF)
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.ClosedSurfaceClasses (Lam)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.Base p} {c : ClosedSurfaceGroupGalois.L0.Cap p B} (M : OneCuspModulePair p c)

def abelianCoordinate (i : Fin (M.d + 1 + M.e)) : c.F → ℂ_[p] := fun z => GaussFieldAbelConverse.zc p (M.ab z i)

theorem form_ab_mem_hm {W : Subgroup c.F} (hW : W ≤ M.V) (b : Fin (M.d + 1 + M.e) → ℂ_[p]) :
    (fun v : W => form b (M.ab v)) ∈ HomsKillingCusps p W := by
  refine ⟨OpenSubgroupModule.OpenSubgroupAbelianisation.ab_form_hom (V := W) (ab := M.ab) (fun i => ⟨(M.pair.2.2.1 i).1.mono hW,
    fun x hx y hy => (M.pair.2.2.1 i).2 x (hW hx) y (hW hy)⟩) b, fun r hr => ?_⟩
  show form b (M.ab r) = 0
  rw [M.abEqZeroOfMemRadical r hr]
  simp [form]

theorem coordinate_mem_hm {W : Subgroup c.F} (hW : W ≤ M.V) (i : Fin (M.d + 1 + M.e)) : (fun v : W => abelianCoordinate M i v) ∈ HomsKillingCusps p W := by
  classical
  have := form_ab_mem_hm M hW (Pi.single i 1)
  simpa [form, Pi.single_apply, abelianCoordinate] using this

theorem form_ab_mem_hw {W : Subgroup c.F} (hW : W ≤ M.V) {w : ℤ} {b : Fin (M.d + 1 + M.e) → ℂ_[p]} (hb : WtF p M.act w b) :
    (fun v : W => form b (M.ab v)) ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p c.ρ W w := by
  obtain ⟨H, ho, hle, -, he⟩ := OpenSubgroupModule.OpenSubgroupAbelianisation.ab_eig M.pair hb
  exact ⟨⟨H, ho, hle.trans M.pair.1, (form_ab_mem_hm M hW b).1, fun σ hσ u h => he σ hσ ⟨u, hW u.2⟩ (hW h)⟩, (form_ab_mem_hm M hW b).2⟩

theorem sum_neg_abelianCoordinate_mul (l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (b : Fin (M.d + 1 + M.e) → ℂ_[p]) :
    ∑ i, -l (abelianCoordinate M i) * b i = -l fun z => form b (M.ab z) := by
  have e : (fun z => form b (M.ab z)) = ∑ i, b i • abelianCoordinate M i := by
    funext z
    simp [form, abelianCoordinate, Finset.sum_apply, mul_comm]
  rw [e, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

theorem direction_condition_abelianCoordinate (hG : DirectionFixedByOpenGroup p) {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hT : IsOneCuspSenDerivative p c T)
    {l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : IsLam p c.ρ l)
    (hy : ∀ V : Subgroup c.F, IsOpenNormalOverN V → ∃ y : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ j : ℕ, PYy p c.ρ T l V y (TotalDegreeBelow j)) :
    Lam p M.cc M.up fun i => -l (abelianCoordinate M i) := by
  obtain ⟨V, hV, hle⟩ := (GeneratorDifferences.generatorsExist_holds p B c _ (wp_C_op M 0)).2
  have hVM : V ≤ M.V := fun v hv => (wp_C_le M 0 (hle hv)).1
  refine ⟨fun j => ?_, ?_⟩
  · have h1 := form_ab_mem_hw M hVM ⟨M.act.G, M.act.G_open, le_rfl, ClosedSurfaceClasses.UnconditionalSenOperator.form_latticeAction_weight_one M.bare.1 j⟩
    rw [sum_neg_abelianCoordinate_mul, (hl V hV.1).2 (0, 1) (by simp) _ ⟨[], [_], rfl, rfl, by simp, by simpa using h1, by simp⟩, neg_zero]
  · obtain ⟨y, hy⟩ := hy V hV.1
    have hH : NilpotentPartScalarOnKernel p c.ρ T l V (TotalAndWeightOneDegreeBelow 3 1) := fun f hf z hz => by
      rw [(hy 3).2 f (quotientBidegreeFunctionals_mono p c.ρ V (fun _ hd => hd.1) hf) z hz.1, rf_apply_abelianisationKernel_eq_zero p c.ρ hf.1 y hz]
    choose H hH1 hH2 using fun j : Fin M.e => hG B c T hT l hl V hV hH _
      (form_ab_mem_hw M hVM ⟨M.act.G, M.act.G_open, le_rfl, ClosedSurfaceClasses.UnconditionalSenOperator.form_latticeAction_weight_zero M.bare.1 j⟩)
    refine ⟨⨅ j, H j, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hH1, fun σ hσ j => ?_⟩
    rw [sum_neg_abelianCoordinate_mul]
    exact (smul_neg σ _).trans (congrArg Neg.neg (hH2 j σ (Subgroup.mem_iInf.1 hσ j) _ fun _ => rfl))
end
end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
