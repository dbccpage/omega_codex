import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.ConstantOnCosets

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isMultiplicativeKummerCharacter_unique (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
    ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m b be f' →
      ∀ g ∈ GLa l D m b, f g = f' g := by
  intro io _ m b _ be hbe _ f f' hf hf' g hg
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨i, -, hi⟩ := exists_level_ring_containing_finite hR.2.2.1 ((rootsField_finite p l hp hl hpl b (F := D.Om)).insert be) 0
  have hbi : be ∈ D.R i := hi be (Set.mem_insert _ _)
  have hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i := fun z hz => hi z (Set.mem_insert_of_mem _ hz)
  obtain ⟨N1, hN1, hf1⟩ := hf.2.1
  obtain ⟨N2, hN2, hf2⟩ := hf'.2.1
  have hA := almostAll_and (hf.2.2.2 i hbi hFb) (almostAll_and (hf'.2.2.2 i hbi hFb)
    (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b be hbe i hbi hFb))
  have hopen : IsOpen ((N1 ⊓ N2 : Subgroup (GK K)) : Set (GK K)) := by
    rw [Subgroup.coe_inf]; exact hN1.2.1.inter hN2.2.1
  obtain ⟨u, -, ⟨hu1, hu2, -, hu3⟩, ph, n, hF, hgp⟩ := exists_frobenius_mem_coset_open_subgroup p hR.1 hA _ hopen g
  have hph : ph ∈ GLa l D m b := mem_of_inv_mul_mem_of_le hN1.1 hg (Subgroup.mem_inf.mp hgp).1
  obtain ⟨-, z, ⟨hz, hze⟩, -⟩ := hu3 ph hph n hF
  rw [← eq_of_inv_mul_mem_of_multiplicative hN1.1 hf.1 hf1 hg (Subgroup.mem_inf.mp hgp).1,
    ← eq_of_inv_mul_mem_of_multiplicative hN2.1 hf'.1 hf2 hg (Subgroup.mem_inf.mp hgp).2,
    hu1 ph hph n hF z hz hze, hu2 ph hph n hF z hz hze]

end G
end PadicSections
