import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.ContinuousEmbeddingFibres
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesBelow
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.PlaceEmbeddingCount
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

lemma finite_completionContinuousEmbedding {A : Fld} [NumberField A] (v : RamanujanSelberg.Pl A) (p : ℕ) [Fact p.Prime] : Finite (CompletionContinuousEmbedding A v p) :=
  Finite.of_injective _ (cres_injective (p := p) v)

abbrev wu {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (w' : RamanujanSelberg.Pl K') : RamanujanSelberg.Pl K :=
  letI := ArtinGaloisProofs.F8B_loc.alg h; w'.under (𝓞 K)

lemma fd_of {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (hLLC : LocalCorrespondence.LLC) (w' : RamanujanSelberg.Pl K')
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (wu h w')) (LocalCorrespondence.lf w')) (he : EOv h e) :
    letI := e.f.toAlgebra
    FiniteDimensional ((wu h w').adicCompletion K) (w'.adicCompletion K') := by
  letI := ArtinGaloisProofs.F8B_loc.alg h
  obtain ⟨-, hdeg⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hLLC K K' w'
  have hd := (hdeg e he).1
  have h1 : 0 < w'.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos _ _
  have h2 : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos _ _
  have h3 : 0 < e.deg := by rw [hd]; exact Nat.mul_pos h1 h2
  letI := e.f.toAlgebra
  exact Module.finite_of_finrank_pos h3

end ArtinGaloisProofs.PlaceEmbeddingCount

open ArtinGaloisProofs.PlaceEmbeddingCount in
theorem ArtinGalois.Fam.F8f_ord.embCount_holds : ArtinGalois.Fam.F8f_ord.EmbCount := by
  unfold ArtinGalois.Fam.F8f_ord.EmbCount
  intro hLLC p _ K K' _ _ h w w' e hov he
  have hu : wu h w' = w :=
    HeightOneSpectrum.ext (ArtinGaloisProofs.F8B_loc.under_of_liesOver h hov)
  subst hu
  have hfd := fd_of h hLLC w' e he
  letI : NontriviallyNormedField ((wu h w').adicCompletion K) :=
    Valued.toNontriviallyNormedField _ _
  haveI := finite_completionContinuousEmbedding (wu h w') p
  rw [card_ind, card_ind]
  exact card_fib (p := p) e.f e.cont hfd
