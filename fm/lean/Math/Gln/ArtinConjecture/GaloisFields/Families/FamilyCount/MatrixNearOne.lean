import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CongruenceEigenvector
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistedRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

section ko
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

set_option maxHeartbeats 800000 in
theorem mem_maximalCompact_of_close_to_one {v : RamanujanSelberg.Pl F} (g : GL (Fin n) (v.adicCompletion F))
    (hg : ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) < 1) :
    g ∈ RamanujanSelberg.KO v n := by
  have hint : ∀ i j, Valued.v (g.val i j) ≤ 1 := by
    intro i j
    have h1 := hg i j
    have : g.val i j = (g.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) +
        (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by ring
    rw [this]
    refine (Valuation.map_add _ _ _).trans (max_le h1.le ?_)
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, map_zero]; exact zero_le'
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun i j => ⟨g.val i j, hint i j⟩
  have hM : (v.adicCompletionIntegers F).subtype.mapMatrix M = g.val := by
    refine Matrix.ext fun i j => rfl
  have hres : (IsLocalRing.residue (v.adicCompletionIntegers F)).mapMatrix M = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hsub : (M i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, integers_isUnit_iff (x := LocalCorrespondence.lf v)]
      intro h1
      have h2 : Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) = 1 := by
        have : ((M i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j :
            v.adicCompletionIntegers F) : v.adicCompletion F) =
            g.val i j - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
          by_cases hij : i = j
          · subst hij; simp [M]
          · simp [M, Matrix.one_apply_ne hij]
        rw [← this]; exact h1
      exact absurd (hg i j) (by rw [h2]; exact lt_irrefl _)
    have := (IsLocalRing.residue_eq_zero_iff _).2 hsub
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hdet : IsUnit M.det := by
    by_contra hnu
    have h0 : IsLocalRing.residue (v.adicCompletionIntegers F) M.det = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hnu
    rw [RingHom.map_det, hres, Matrix.det_one] at h0
    exact one_ne_zero h0
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hdet
  refine ⟨hMu.unit, Units.ext ?_⟩
  show (v.adicCompletionIntegers F).subtype.mapMatrix M = g.val
  exact hM

end ko

end ArtinGaloisProofs.FamilyCount
