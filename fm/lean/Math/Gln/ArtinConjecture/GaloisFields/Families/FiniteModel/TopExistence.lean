import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetSumOperator

theorem ArtinGalois.Fam.topExN_holds : ArtinGalois.Fam.TopExN := by
  intro _ _ _ _ B D c W0 n j cc w k _ _
  have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w.1 := w.2
  obtain ⟨ψ, hψ⟩ := exists_isDoubleCosetOperatorOnReps (U := LevelSubgroup D n cc) (ρ := coefficientModuleRep D c W0 n (aFree D c n j) cc)
    (Good := fun t => ∃ π, IsUnif π ∧ IsLocAt D w.1 (Matrix.diagonal fun i => if i.val < k.val + 1 then π else 1) t)
    (SupportedAtPlaceSubgroup D w.1) (coefficientModuleRep_triv hw c W0 _ cc) (fun t ⟨_, _, ht⟩ => mem_supportedAtPlaceSubgroup_iff.2 ht.2)
    (fun t t' ⟨π, hπ, ht⟩ ⟨π', hπ', ht'⟩ => ratio_mem hw (fun π (i : Fin D.N) => if i.val < k.val + 1 then π else 1)
      (fun π π' h h' i => by
        by_cases hi : i.val < k.val + 1
        · simp only [hi, if_true]; exact ⟨unif_ne h, unif_ratio h h'⟩
        · simp [hi])
      hπ hπ' ht ht')
  exact ⟨ψ, fun π hπ t ht => hψ t ⟨π, hπ, ht⟩⟩
