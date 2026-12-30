import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
set_option autoImplicit false
open scoped NumberField Pointwise
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem character_unramified_almost_everywhere {Mf : Fld} (fd : FiniteDimensional ℚ Mf) {ψ : Rep p 1} (hψ : IsRep Mf ψ) :
    RegularReciprocity.St.IsUnramifiedAlmostEverywhere Mf ψ := by
  set χ := RegularReciprocity.ConjugateIrreducibilityLemmas.rankOneCharacter ψ with hχ
  have hom : ∀ a ∈ Gal Mf, ∀ b ∈ Gal Mf, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    simp only [hχ, RegularReciprocity.ConjugateIrreducibilityLemmas.rankOneCharacter, hψ.1 a ha b hb, map_mul]
  have hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal Mf) := by
    have e : (fun g => (χ g : Ql p)) = fun g => (ψ g).val.det := by
      funext g; simp [hχ, RegularReciprocity.ConjugateIrreducibilityLemmas.rankOneCharacter]
    rw [e]
    exact (continuous_id.matrix_det).comp_continuousOn hψ.2
  have n1 := RegularReciprocity.CyclotomicCharIntegral.character_norm_eq_one (F := Mf) hom le_rfl (fun g hg => mul_mem hg hg) hc
  set θ := RegularReciprocity.CyclotomicCharIntegral.chO (Gal Mf) χ n1 with hθ
  have hval : ∀ g ∈ Gal Mf, ((θ g : AutomorphyLiftingStatement.Ol p) : Ql p) = χ g := by
    intro g hg
    simp [hθ, RegularReciprocity.CyclotomicCharIntegral.chO, hg]
  have a1 : TensorProductLifting.IsCh (Gal Mf) θ := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · apply Units.ext; apply Subtype.ext
      rw [Units.val_mul, Subring.coe_mul, hval _ (mul_mem ha hb), hval a ha, hval b hb, hom a ha b hb, Units.val_mul]
    · exact hc.congr fun g hg => hval g hg
  obtain ⟨N, fN, hN⟩ := WeilDeligneTheory.chrFin (m := 1) Nat.one_pos p Mf θ fd (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 a1)
  obtain ⟨B0, hB⟩ := ((RegularReciprocity.basic.frob N fN).2.1)
  refine ⟨insert p B0, fun Q hQ off g hg => ?_⟩
  have hgN : g ∈ Gal N := (hB Q hQ (fun q hq => off q (Finset.mem_insert_of_mem hq))).1 hg.1
  have t := hN Q hQ (off p (Finset.mem_insert_self _ _) Fact.out) g ⟨hg.1, hgN⟩
  have h1 : χ g = 1 := by
    apply Units.ext
    rw [← hval g hg.2, t]
    rfl
  rw [← RegularReciprocity.ConjugateIrreducibilityLemmas.chRep_chOf_eq_self ψ]
  show Matrix.GeneralLinearGroup.scalar (Fin 1) (χ g) = 1
  rw [h1, map_one]

end ArtinGaloisProofs.StepWeightsRepresentation
