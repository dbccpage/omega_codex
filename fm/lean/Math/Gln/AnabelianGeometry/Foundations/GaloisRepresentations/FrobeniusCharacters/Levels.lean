import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Monotone

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isMultiplicativeKummerCharacter_pow_eq_of_level (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : Datum K)
    (hR : DensityEvaluationRootConditions p l D) :
    ∀ io, IsEquivariantConstantEmbedding p D io → ∀ m b m' b', 1 ≤ b → m ≤ m' → b ≤ b' → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 →
    ∀ f f' : GK K → Cl K, IsFiniteOrderGaloisCharacter p l D io m b be f → IsFiniteOrderGaloisCharacter p l D io m' b' be f' →
      ∀ g ∈ GLa l D m' b', f' g ^ ((Qb l D b' - 1) / (Qb l D b - 1)) = f g := by
  intro io hio m b m' b' _ hm hbb be hbe _ f f' hf hf' g hg
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  have hO := hR.2.1
  have hbe' : be ∈ LevelCompositumField l D m' b' := compositum_mono hO hm hbb hbe
  obtain ⟨i, -, hi⟩ := exists_level_ring_containing_finite hR.2.2.1 ((rootsField_finite p l hp hl hpl b' (F := D.Om)).insert be) 0
  have hbi : be ∈ D.R i := hi be (Set.mem_insert _ _)
  have hFb' : ∀ z ∈ rootsField D.Om l b', z ∈ D.R i := fun z hz => hi z (Set.mem_insert_of_mem _ hz)
  have hFb : ∀ z ∈ rootsField D.Om l b, z ∈ D.R i := fun z hz => hFb' z (rootsField_le_of_level_le D.Om l hbb hz)
  obtain ⟨N1, hN1, hf1⟩ := hf.2.1
  obtain ⟨N2, hN2, hf2⟩ := hf'.2.1
  have hA := almostAll_and (hf.2.2.2 i hbi hFb) (almostAll_and (hf'.2.2.2 i hbi hFb')
    (almostAll_and (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b be hbe i hbi hFb)
      (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m' b' be hbe' i hbi hFb')))
  have hopen : IsOpen ((N1 ⊓ N2 : Subgroup (GK K)) : Set (GK K)) := by
    rw [Subgroup.coe_inf]; exact hN1.2.1.inter hN2.2.1
  obtain ⟨u, -, ⟨hu1, hu2, ⟨G, hz1⟩, ⟨-, hz2⟩⟩, ph, n, hF, hgp⟩ := exists_frobenius_mem_coset_open_subgroup p hR.1 hA _ hopen g
  have hanti := galoisSubgroup_antitone hO hm hbb
  have hph' : ph ∈ GLa l D m' b' := mem_of_inv_mul_mem_of_le hN2.1 hg (Subgroup.mem_inf.mp hgp).2
  have hph : ph ∈ GLa l D m b := hanti hph'
  obtain ⟨hd, z, ⟨hz, hze⟩, -⟩ := hz1 ph hph n hF
  obtain ⟨hd', z', ⟨hz', hz'e⟩, -⟩ := hz2 ph hph' n hF
  rw [← eq_of_inv_mul_mem_of_multiplicative hN1.1 hf.1 hf1 (hanti hg) (Subgroup.mem_inf.mp hgp).1,
    ← eq_of_inv_mul_mem_of_multiplicative hN2.1 hf'.1 hf2 hg (Subgroup.mem_inf.mp hgp).2,
    hu1 ph hph n hF z hz hze, hu2 ph hph' n hF z' hz' hz'e,
    ← constEmbedding_pow hio (rootsField_mem_constants p D l hp hl hpl b') hz']
  congr 1
  have hpos : ∀ c, 0 < Qb l D c - 1 := by
    intro c
    have : Finite (rootsField D.Om l c) := (rootsField_finite p l hp hl hpl c (F := D.Om)).to_subtype
    have : 1 < Qb l D c := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    omega
  apply evaluationClauseAt_ev_injOn G _ hFb' ((rootsField D.Om l b').pow_mem hz' _) (rootsField_le_of_level_le D.Om l hbb hz)
  rw [evaluationClauseAt_ev_pow G (hFb' z' hz'), hz'e, hze, ← pow_mul]
  congr 1
  exact div_mul_div_eq_div_of_dvd_of_dvd (card_rootsField_sub_one_dvd p l hp hl hpl hbb (F := D.Om)) hd' (hpos b) (hpos b')

end G
end PadicSections
