import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.UnramifiedCongruence
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FixedTorsionSystemVanishes

noncomputable section

namespace PadicSections
namespace G

open HE

def FrobeniusFixingFiniteExtension : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K], B.IsFunField ka K → ∀ (E : IntermediateField K (Cl K)),
    FiniteDimensional K E → ∃ s ∈ E.fixingSubgroup, ∃ d : ℕ, 1 ≤ d ∧
      ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ d)

theorem equivariantCharSystemTrivial_of_kummerPicard (hB : KummerPicardCorrespondence) (hb : CharSystemRestrictionInjective) (hFr : FrobeniusFixingFiniteExtension) : EquivariantCharSystemTrivial := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK U hU Xi hXi heq hin
  have hch := charP_closure_of_charP_base (K := K) p ka
  obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) (U : Set (GK K))).1
    (hU.mem_nhds U.one_mem)
  obtain ⟨s, hsE, d, hd1, hd⟩ := hFr p hp ka K hK E hEfin
  have hL := closureConstantField_le (p := p) E
  obtain ⟨hkb, hF, Φ, hΦ1, hΦ2, hΦ3⟩ := hB p hp ka K hK (ConstantExtensionByBasis p E) hL
    (algebraMap_mem_constantExtensionField E) ⟨FiniteExtensionBasisImage E, finiteExtensionBasisImage_fin E, rfl⟩
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨σ, hσ, hσΦ⟩ := hΦ3 s (map_mem_constantExtensionField_iff E hsE)
  have hgU : ∀ g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E), g ∈ U := fun g hg =>
    hEU (mem_fixingSubgroup_of_mem_geometricGroup E hg)
  have hgb : ∀ g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E), g ∈ barPart (K := K) p ⊤ := fun g hg =>
    ⟨Subgroup.mem_top g, fun x hx => hg x (hL (kSet_subset_closureConstantField hx))⟩
  have hUr : ∀ c, IsUnramifiedGeometricCharacter (l ^ c) (ConstantExtensionByBasis p E) (Xi c) := by
    intro c
    obtain ⟨h1, h2, ⟨N, hN, h3⟩⟩ := hXi c
    refine ⟨fun g hg g' hg' => h1 g (hgU g hg) (hgb g hg) g' (hgU g' hg') (hgb g' hg'),
      fun g hg => (h2 g (hgU g hg) (hgb g hg)).1, ⟨N, hN, fun g hgN hg => h3 g hgN (hgU g hg)
        (hgb g hg)⟩, fun w hw g hg hi => hin c w hw g (hgU g hg) (hgb g hg) hi⟩
  have hn : ∀ c, 1 ≤ l ^ c ∧ ¬ p ∣ l ^ c := fun c =>
    ⟨Nat.one_le_pow _ _ hl.pos, fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1
      (hp.dvd_of_dvd_pow h))⟩
  have hΦ0 : ∀ c, Φ (l ^ c) (fun _ => 1) = 0 := by
    intro c
    have := (hΦ1 (l ^ c) (hn c).1 (hn c).2).2.1 _ _ (isUnramifiedGeometricCharacter_one _ _) (isUnramifiedGeometricCharacter_one _ _)
    simp only [mul_one] at this
    exact left_eq_add.1 this
  have hfix := fixedTorsionSystemVanishes_holds l hl (ClosureConstantField (K := K) p) (ConstantExtensionByBasis p E) hkb hF (p ^ d) σ
    ⟨d, hd1, by rw [ringChar_closureConstantField (K := K) hp]⟩
    (inducedAut_on_constants hL hp s d hd σ hσ (inducedFrobeniusAut_alg hL))
    (inducedAut_finite_orbit hL s σ hσ (fun x hx => exists_pow_apply_eq_of_mem_constantExtensionField E s hsE d hd hx))
    (fun c => Φ (l ^ c) (Xi c))
    (fun c => (hΦ1 (l ^ c) (hn c).1 (hn c).2).1 (Xi c) (hUr c))
    (by
      intro c
      have hU1 := hUr (c + 1)
      rw [pow_succ] at hU1
      have h2 := hΦ2 (l ^ c) l (hn c).1 hl.one_lt.le (by rw [← pow_succ]; exact (hn (c + 1)).2)
        (Xi (c + 1)) hU1
      rw [← pow_succ] at h2
      rw [← h2]
      have hag : ∀ g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E), Xi (c + 1) g ^ l = Xi c g := fun g hg =>
        ((hXi c).2.1 g (hgU g hg) (hgb g hg)).2
      exact ((hΦ1 (l ^ c) (hn c).1 (hn c).2).2.2.1 _ _ (isUnramifiedGeometricCharacter_congr (hUr c) hag)
        (hUr c)).2 hag)
    (by
      intro c
      have hsU : s⁻¹ ∈ U := inv_mem (hEU hsE)
      have hag : ∀ g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E), s (Xi c (s⁻¹ * g * s)) = Xi c g := by
        intro g hg
        have := heq c s⁻¹ hsU g (hgU g hg) (hgb g hg)
        rw [inv_inv] at this
        rw [this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [← hσΦ (l ^ c) (hn c).1 (hn c).2 (Xi c) (hUr c)]
      exact ((hΦ1 (l ^ c) (hn c).1 (hn c).2).2.2.1 _ _ (isUnramifiedGeometricCharacter_congr (hUr c) hag)
        (hUr c)).2 hag)
  have hgeo1 : ∀ c, ∀ g ∈ GeometricGroupOfSubfield (ConstantExtensionByBasis p E), Xi c g = 1 := by
    intro c
    have h0 : Φ (l ^ c) (Xi c) = Φ (l ^ c) (fun _ => 1) := by rw [hfix c, hΦ0 c]
    exact ((hΦ1 (l ^ c) (hn c).1 (hn c).2).2.2.1 _ _ (hUr c) (isUnramifiedGeometricCharacter_one _ _)).1 h0
  exact hb p l hl K U E.fixingSubgroup (IntermediateField.fixingSubgroup_isOpen E)
    (fun g hg => hEU hg) Xi hXi
    (fun c g hg hgb' => hgeo1 c g (mem_geometricGroup_of_mem_fixingSubgroup E hg hgb'.2))

end G
end PadicSections

end
