import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeConjugation

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (M' : ModAtEveryPrime X) (U1 : Subgroup (padicAbsGaloisGroup p))

def isAlgebraicFormOnOpenAtEveryPrime (c : Fin M'.h → ℂ_[p]) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
    ∀ v ∈ M'.V, form c (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M'.ab v)
variable {A M' U1}

theorem isAlgebraicFormOnOpen_zero₈_atEveryPrime (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) : isAlgebraicFormOnOpenAtEveryPrime A M' U1 0 :=
  ⟨U1, hU1, le_rfl, fun u _ v _ => by simp only [form_zero_left₂, padicAbsGalois_smul_def, map_zero, mul_zero]⟩

theorem isAlgebraicFormOnOpen_add₈_atEveryPrime (c c' : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) (hc' : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c') :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (c + c') := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨U', hU', hUl', hUe'⟩ := hc'
  refine ⟨U ⊓ U', hU.inter hU', inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  rw [form_add_left₂, form_add_left₂, hUe u (Subgroup.mem_inf.mp hu).1 v hv, hUe' u (Subgroup.mem_inf.mp hu).2 v hv]
  simp only [padicAbsGalois_smul_def, map_add, mul_add]

theorem isAlgebraicFormOnOpen_rat_smul₈_atEveryPrime (q : ℚ) (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 ((q : ℂ_[p]) • c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  refine ⟨U, hU, hUl, fun u hu v hv => ?_⟩
  rw [form_smul_left₂, form_smul_left₂, hUe u hu v hv]
  simp only [padicAbsGalois_smul_def, map_mul, map_ratCast]
  ring

variable (M') in
theorem isHom_form_abelianisation_atEveryPrime (c : Fin M'.h → ℂ_[p]) : isContinuousHomToCp p M'.V fun v : M'.V => form c (M'.ab v) := by
  obtain ⟨hom, -⟩ := isHom_and_surjective_abelianisation_atEveryPrime M'
  refine ⟨?_, fun u v => ?_⟩
  · unfold form
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ continuous_const
    have h1 : Continuous fun v : M'.V => M'.ab v i :=
      (continuousOn_iff_continuous_restrict.mp (hom i).1)
    exact ((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont).comp h1
  · show form c (M'.ab ((u : X.F) * v)) = _
    rw [isHom_apply_mul hom u.2 v.2, latticeForm_add_right]

theorem weight_one_of_isAlgebraicFormOnOpen₆_atEveryPrime (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpenAtEveryPrime A M' U1 c) : M'.FormHasWeight 1 c := by
  obtain ⟨U, hU, -, hUe⟩ := hc
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, ?_, ?_, isHom_form_abelianisation_atEveryPrime M' c, ?_⟩
  · exact (hU.inter A.G1_open).preimage continuous_subtype_val
  · intro τ hτ
    exact (A.mem τ).mpr (Subgroup.mem_inf.mp hτ).2
  · intro σ hσ u hu
    have hG : (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∈ A.G1 := (A.mem _).mp σ.2
    let s : A.G1 := ⟨_, hG⟩
    have hres : A.ρ1 s = X.ρ σ := A.res σ s rfl
    have hs : (s : padicAbsGaloisGroup p) ∈ U := (Subgroup.mem_inf.mp hσ).1
    have e := hUe s hs u u.2
    rw [hres] at e
    show form c (M'.ab (X.ρ σ u)) = _
    rw [e, zpow_one]
    rfl

end

end AbsoluteGrothendieck.W72.Sex
