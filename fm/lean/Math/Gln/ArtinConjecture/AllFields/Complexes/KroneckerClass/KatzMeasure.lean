import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Residue
noncomputable section
namespace ArtinAllFields.Kron
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p}

theorem exists_quad (rank : Module.finrank ℚ E = 2) (split : X.mixed = ∅) (b : X.b = 1) : ∃ χ, IsQuad X χ := KroneckerKatzMeasure.exists_quad rank split b

theorem IsQuad.exists_katz (q : IsQuad X χ) : ∃ μ, IsKatz X μ := KroneckerKatzMeasure.exists_katz q

theorem IsKatz.isSczech (q : IsQuad X χ) (h : IsKatz X μ) : IsSczechRelation X.conn χ μ := KroneckerKatzMeasure.isSczech q h

theorem IsKatz.hasResidue (q : IsQuad X χ) (h : IsKatz X μ) : HasResidue X.conn μ p := KroneckerKatzMeasure.hasResidue q h

end ArtinAllFields.Kron
