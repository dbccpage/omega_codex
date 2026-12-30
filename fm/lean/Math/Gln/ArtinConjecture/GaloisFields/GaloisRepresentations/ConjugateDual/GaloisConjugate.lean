import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.BaseChangeAlongIsomorphism
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41

theorem galConj : ArtinGalois.AutomorphicHeckeAnalysis.GalConj := by
  intro hT hone hnp hpe hip haw k _ _ f
  let c : k →+* k := (IsCMField.complexConj k).toRingEquiv.toRingHom
  have hcc : ∀ z : k, c (c z) = z := fun z => IsCMField.complexConj_apply_apply k z
  have hcp : ∀ v : RamanujanSelberg.Pl k, UnitaryTraceFormula.IsConjugatePlace v (ArtinGalois.PW.conjOf v) := fun v => by
    rw [ArtinGaloisProofs.g1true.conjOf_eq]; exact ArtinGaloisProofs.g1true.isConjugatePlace_cv v
  exact @exists_exactBaseChange_along_iso k k _ _ _ _ c.toAlgebra hT hone hnp haw (fun y => ⟨c y, hcc y⟩) ArtinGalois.PW.conjOf
    (fun w a b hb => by
      have h := hcp (ArtinGalois.PW.conjOf w) a b hb
      rwa [ArtinGaloisProofs.g1true.conjOf_conjOf] at h)
    (ArtinGaloisProofs.g1true.conjOf_conjOf (k := k) |> fun h => Function.Involutive.bijective h) f

end ArtinGaloisProofs.a12_b41
