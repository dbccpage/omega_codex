import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E : Type} [Field E] [NumberField E] (K : Type) [Field K] [NumberField K] [Algebra E K] {p : ℕ} [Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p}

theorem IsQuad.exists_std (q : IsQuad X χ) :
    ∃ κ : Kron p (Module.finrank E K) (above K X.conn) (χ.comp (Units.map (Algebra.norm E (S := K)))), IsStd X κ := by
  obtain ⟨μ, h⟩ := q.exists_katz
  obtain ⟨κ, s⟩ := (h.isSczech q).exists_kron q (h.hasResidue q)
  obtain ⟨κ', r⟩ := κ.exists_res (Module.finBasis E K)
  exact ⟨κ', χ, μ, _, κ, q, h, rfl, rfl, r, s⟩

end ArtinAllFields.Kron
