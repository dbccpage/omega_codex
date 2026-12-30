import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.ReproducingKernelDecay
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.GelfandEigenvalues
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum (GiN ιN SymmetricSpaceGL₂ GeneralLinearDatum₂ fN δN loI)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel Form IsEquivariantForm Frm SqI formSmoothing heckeActionForm)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open AutomorphicCohomology.SmoothingKernelForm
open ArtinGaloisProofs.ReproducedFormModerateGrowth
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem zd (u : GeneralLinearDatum₂ l) {L : Level ℂ (GfN E n)} {ψ : Frm (GiN E n) (GfN E n) (ιN E n) (δN l)}
    {Φ : GiN E n → Matrix (Finset (ιN E n)) (Finset (ιN E n)) ℝ} (hO : OpenLev L)
    (hF : Form u.w u.Γ L ψ) (hq : SqI u.d.g ψ) (hE : EulerPoincareKernel (SymmetricSpaceGL₂ E n) u.d.g.μG Φ) (hs : formSmoothing u.w u.d.g.μG Φ ψ = ψ)
    (p : Finset (ιN E n) × δN l) : ArtinAllFieldsProofs.P3_11.HasUniformSplitDecay (K := E) (n := n + 1) fun x => ψ (u.d.g.e x) p := by
  obtain ⟨hun, J, Jo, Jc, hJ, hχ⟩ := hO
  have := u.d.g.hG
  have inv : ∀ (x : GiN E n × GfN E n), ∀ y ∈ J, ψ (x.1, x.2 * y) = ψ x := fun x y hy => by
    have := hF.1.lev ⟨y, hJ hy⟩ x
    rw [hχ y hy] at this
    simpa using this
  have sm : ∀ y, Continuous fun x => ψ (x, y) := fun y => (hF.2 y).cont
  have cψ : Continuous ψ := cont_frm sm Jo J.one_mem fun x y v hv => inv (x, y) v hv
  let Gg : u.d.g.H → Finset (ιN E n) × δN l → ℂ := fun a => ψ (u.d.g.e a)
  have hc : ∀ p, Continuous fun a => Gg a p := fun p => (continuous_apply p).comp (cψ.comp u.d.g.e.continuous)
  have linv : ∀ γ ∈ u.d.g.Γ, ∀ a, Gg (γ * a) = Gg a := fun γ hγ a => by
    show ψ (u.d.g.e (γ * a)) = _
    rw [map_mul]
    exact hF.1.inv _ ⟨γ, hγ, rfl⟩ _
  have jn : ∀ y ∈ J, ∀ a p, Gg (a * u.d.g.j2 y) p = Gg a p := fun y hy a p => by
    have e : u.d.g.e (a * u.d.g.j2 y) = ((u.d.g.e a).1, (u.d.g.e a).2 * y) := by
      rw [map_mul]
      have : u.d.g.e (u.d.g.j2 y) = (1, y) := u.d.g.e.apply_symm_apply _
      rw [this]
      exact Prod.ext (mul_one _) rfl
    show ψ _ p = ψ _ p
    rw [e, inv _ y hy]
  have jm : ∀ a z, u.d.g.e (a * u.d.g.j1 z) = ((u.d.g.e a).1 * z, (u.d.g.e a).2) := fun a z => by
    rw [map_mul]
    have : u.d.g.e (u.d.g.j1 z) = (z, 1) := u.d.g.e.apply_symm_apply _
    rw [this]
    exact Prod.ext rfl (mul_one _)
  have sq := sq_ent (fun p => (hc p).aestronglyMeasurable) hq
  have hv : ∀ a p, Gg a p = ∑ q, ∫ z, kroneckerKernelEntry u.w Φ p q z * Gg (a * u.d.g.j1 z) q ∂u.d.μG := fun a p => by
    have := smoo_apply_eq_sum_integral u.w hE (c := ψ) sm (u.d.g.e a) p
    rw [hs] at this
    refine this.trans (Finset.sum_congr rfl fun q _ => integral_congr_ae (.of_forall fun z => ?_))
    show _ * ψ _ q = _ * ψ _ q
    rw [jm]
  exact decay hc linv Jo Jc J.one_mem jn sq (continuous_kroneckerKernelEntry u.w hE) (hasCompactSupport_kroneckerKernelEntry u.w hE) hv p
end ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
namespace ArtinAllFieldsProofs.P3_11
open ArtinGalois.ArchimedeanStandardDatum (ForallGeneralLinearData SymmetricSpaceGL₂)
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem zDecay_holds : ArtinAllFieldsProofs.P3_11.ZDecay := by
  unfold ArtinAllFieldsProofs.P3_11.ZDecay
  intro _ _ _ E _ _ n _ _ l u L S ψ Φ hL hF hq hE hs p
  exact ArtinAllFieldsLemmas.SquareIntegrableEntryDecay.zd u (ArtinGaloisProofs.ReproducedFormModerateGrowth.zLev u hL) hF hq hE hs p
end ArtinAllFieldsProofs.P3_11
