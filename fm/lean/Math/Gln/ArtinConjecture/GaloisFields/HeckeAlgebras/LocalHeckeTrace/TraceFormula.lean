import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LiftedOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LevelOperators
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.ParameterUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}
  (eH : TwistedPadicCohomology W0 f cc D.β →+ HcV D U σ D.β) (hsl : ∀ (a : Ql B.p) x, eH (a • x) = B.iC a • eH x)
  (hinj : Function.Injective eH)

include hsl hinj in
theorem trace_selectedPart (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) (hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w)))
    (w : hS.toFinset) (X : Submodule (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)) (hX : X ≤ EigenspacePreimage eH hsl S A)
    (hex : ∀ a, ∃ Ψ, IsTr eH hsl e w a Ψ)
    (hst : ∀ a Ψ, IsTr eH hsl e w a Ψ → ∀ z : EigenspacePreimage eH hsl S A, (z : TwistedPadicCohomology W0 f cc D.β) ∈ X →
      ((Ψ z : EigenspacePreimage eH hsl S A) : TwistedPadicCohomology W0 f cc D.β) ∈ X)
    (a : Module.End ℂ (Fix (σw w) (Uw w))) (Q : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
    (hQ : ∀ z (hz : z ∈ X), eH (Q z) = (phi e w a ⟨eH z, hX hz⟩ : HcV D U σ D.β)) :
    ∃ d : ℕ, Module.finrank (Ql B.p) X = d * Module.finrank ℂ (Fix (σw w) (Uw w)) ∧
      ∃ hs : ∀ z ∈ X, Q z ∈ X, LinearMap.trace (Ql B.p) X (Q.restrict hs) =
        (d : Ql B.p) * B.iC.symm (LinearMap.trace ℂ (Fix (σw w) (Uw w)) a) := by
  have hfG : FiniteDimensional ℂ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) := Module.Finite.equiv e.symm
  let W : Submodule ℂ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) :=
    { carrier := {y | ∃ z, z ∈ X ∧ eH z = (y : HcV D U σ D.β)}
      add_mem' := by
        rintro y y' ⟨z, hz, h⟩ ⟨z', hz', h'⟩
        exact ⟨z + z', add_mem hz hz', by rw [map_add, h, h']; rfl⟩
      zero_mem' := ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
      smul_mem' := by
        rintro l y ⟨z, hz, h⟩
        refine ⟨B.iC.symm l • z, X.smul_mem _ hz, ?_⟩
        rw [hsl, RingEquiv.apply_symm_apply, h]; rfl }
  have hW : ∀ b, ∀ y ∈ W, phi e w b y ∈ W := by
    rintro b y ⟨z, hz, h⟩
    obtain ⟨Ψ, hΨ⟩ := hex b
    refine ⟨(Ψ ⟨z, hX hz⟩ : EigenspacePreimage eH hsl S A), hst b Ψ hΨ ⟨z, hX hz⟩ hz, ?_⟩
    rw [hΨ]
    exact congrArg (fun t => (phi e w b t : HcV D U σ D.β)) (Subtype.ext h)
  let L : Module.End ℂ (Fix (σw w) (Uw w)) →ₗ[ℂ] Module.End ℂ W :=
    { toFun := fun b => (phi e w b).restrict (hW b)
      map_add' := fun b b' => LinearMap.ext fun y => Subtype.ext (by simp [map_add, LinearMap.restrict_apply])
      map_smul' := fun l b => LinearMap.ext fun y => Subtype.ext (by simp [map_smul, LinearMap.restrict_apply]) }
  let Φ : Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ W := AlgHom.ofLinearMap L
    (LinearMap.ext fun y => Subtype.ext (by simp [L, LinearMap.restrict_apply]))
    (fun b b' => LinearMap.ext fun y => Subtype.ext (by simp [L, map_mul, LinearMap.restrict_apply, Module.End.mul_apply]))
  obtain ⟨d, hd, htr⟩ := trace_hom Φ
  let g : X ≃+ W := AddEquiv.ofBijective (show X →+ W from
    { toFun := fun z => (⟨⟨eH z, hX z.2⟩, z, z.2, rfl⟩ : W)
      map_zero' := Subtype.ext (Subtype.ext (map_zero eH))
      map_add' := fun z z' => Subtype.ext (Subtype.ext (map_add eH _ _)) })
    ⟨fun z z' h => Subtype.ext (hinj (congrArg (fun t : W => ((t : GeneralisedHeckeEigenspace₂ D U σ S A D.β) : HcV D U σ D.β)) h)),
      fun y => by
        obtain ⟨z, hz, h⟩ := y.2
        exact ⟨⟨z, hz⟩, Subtype.ext (Subtype.ext h)⟩⟩
  have hg : ∀ (r : Ql B.p) z, g (r • z) = B.iC r • g z := fun r z => Subtype.ext (Subtype.ext (hsl r _))
  obtain ⟨h1, h2⟩ := finrank_trace_eq_of_semilinear B.iC g hg
  refine ⟨d, h1.trans hd, ?_⟩
  have hs : ∀ z ∈ X, Q z ∈ X := by
    intro z hz
    obtain ⟨Ψ, hΨ⟩ := hex a
    rw [show Q z = (Ψ ⟨z, hX hz⟩ : EigenspacePreimage eH hsl S A) from hinj (by rw [hQ z hz, hΨ])]
    exact hst a Ψ hΨ ⟨z, hX hz⟩ hz
  refine ⟨hs, ?_⟩
  rw [h2 (Q.restrict hs) (Φ a) fun x => Subtype.ext (Subtype.ext (hQ x x.2)), htr, map_mul, map_natCast]

def fixEq {x : LocalCorrespondence.LF} {m : ℕ} (τ : LocalCorrespondence.Irr x m) (K : Subgroup (GL (Fin m) x.K)) (s : Set (GL (Fin m) x.K))
    (h : (K : Set (GL (Fin m) x.K)) = s) : ArtinGalois.CohomologicalHeckeSystems.Fix τ K ≃ₗ[ℂ] FixedVectorsOfSet τ s :=
  LinearEquiv.ofEq _ _ (by subst h; unfold ArtinGalois.CohomologicalHeckeSystems.Fix FixedVectorsOfSet; rfl)

end ArtinGaloisProofs.ProductLevelLocalAction
