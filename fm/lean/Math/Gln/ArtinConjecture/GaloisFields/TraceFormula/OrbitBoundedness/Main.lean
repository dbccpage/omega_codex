import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitBoundedness.CoordinateBounds
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.OrbitBound
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitBoundedCoordinates
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SplitOrbitalJointIntegrability

theorem main_st {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
    (hY : SplitOrbitRightCoordinatesBounded (F := F) (k := k)) : OrbBddSt (F := F) (k := k) := by
  intro G Q n r j h2r h1r hrj hjn a₁ a₂ ha₁ ha₂ R
  obtain ⟨R₂, hR₂⟩ := hY G Q n r j h2r h1r hrj hjn a₁ a₂ ha₁ ha₂ R
  let s : Set ((QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j) :=
    {x | ∀ i c, ‖sM Q n r j a₁ a₂ x.1 x.2 i c‖ ≤ R}
  have hg : HasBoundedEntriesOn s (fun x => sM Q n r j a₁ a₂ x.1 x.2) := fun i c => ⟨R, fun x hx => hx i c⟩
  have hy : ∀ t, Bd s (fun x => x.2.2.2.2.1 t) := fun t => ⟨R₂, fun x hx => hR₂ x.1 x.2 hx t⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := core Q h2r h1r hrj hjn a₁ a₂ ha₁ ha₂ s hg hy
  obtain ⟨C1, hC1⟩ := bd_unif (s := s) (fun x => x.1) h1
  obtain ⟨C2, hC2⟩ := bd_unif (s := s) (fun x => x.2.1) h2
  obtain ⟨C3, hC3⟩ := bd_unif (s := s) (fun x => x.2.2.1) h3
  obtain ⟨C4, hC4⟩ := bd_unif (s := s) (fun x => x.2.2.2.1.1) h4
  obtain ⟨C5, hC5⟩ := bd_unif (s := s) (fun x => x.2.2.2.1.2) h5
  obtain ⟨C6, hC6⟩ := bd_unif (s := s) (fun x => x.2.2.2.2.2) h6
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max (max C5 C6) R₂), fun U p hp => ?_⟩
  have hx : (U, p) ∈ s := hp
  refine ⟨fun t => (hC1 _ hx t).trans ?_, fun t => (hC2 _ hx t).trans ?_, fun t => (hC3 _ hx t).trans ?_,
    fun t => (hC4 _ hx t).trans ?_, fun t => (hC5 _ hx t).trans ?_, fun t => (hR₂ U p hp t).trans ?_,
    fun t => (hC6 _ hx t).trans ?_⟩ <;>
  simp only [le_max_iff, le_refl, true_or, or_true]

end ArtinGaloisProofs.OrbitBoundedCoordinates

theorem ArtinGalois.EllipticWhittakerLocal.xOrbBdd2_holds : ArtinGalois.EllipticWhittakerLocal.XOrbBdd2 := by
  unfold ArtinGalois.EllipticWhittakerLocal.XOrbBdd2
  intro F k _ _ _ _ _ hY
  exact ArtinGaloisProofs.OrbitBoundedCoordinates.main_st hY
