import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂

theorem ArtinAllFieldsProofs.Z.X.headAbove_holds : ArtinAllFieldsProofs.Z.X.HeadAbove := by
  unfold ArtinAllFieldsProofs.Z.X.HeadAbove
  intro k K _ _ _ _ _ P hP
  have h : above K P = ⋃ v ∈ P, {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 k) = v} := by
    ext w; simp [above]
  rw [h]
  refine hP.biUnion fun v _ => ?_
  refine Set.Finite.of_finite_image (f := fun w : HeightOneSpectrum (𝓞 K) => w.asIdeal) ?_
    (fun a _ b _ hab => HeightOneSpectrum.ext hab)
  refine (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.isPrime, ⟨?_⟩⟩
  rw [← hw]; rfl
