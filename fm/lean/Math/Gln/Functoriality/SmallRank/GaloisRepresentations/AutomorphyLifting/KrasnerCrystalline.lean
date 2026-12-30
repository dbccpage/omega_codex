import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.AnyResidueField
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.OddRankTwo
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
section

open NumberField DworkFamily.St

namespace AutomorphyLifting.KrasnerCrystalline
variable {l n : ℕ} [Fact l.Prime]

theorem krasner1 (F : Fld) [FiniteDimensional ℚ F] {P : Ideal Zb} {j : Qb →+* Ql l} (hj : Ind j P)
    (r : AbsGaloisRat → GL (Fin n) (LiftingStatements.LadicAlgClValuationRing l)) {H : Subgroup (Γ l)} (c : IsCrystallineRep H (pullbackToLocalGalois j (LiftingStatements.gen r))) :
    ∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j', Ind j' P → IsCrystallineRep (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j' (LiftingStatements.gen r)) := by
  obtain ⟨k, a, b, c'⟩ := PadicHodge.exists_finite_cris_of_crys_pullL (k := F) (ρ := r) (H := H) (PadicHodge.local_admissibility_laws l) hj c
  exact ⟨k, a, b, c'.2⟩

theorem exInd {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : ∃ j : Qb →+* Ql l, Ind j P :=
  (PadicHodge.trans l).ex P hP hl

theorem krasner (F : Fld) [FiniteDimensional ℚ F] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (r : AbsGaloisRat → GL (Fin n) (LiftingStatements.LadicAlgClValuationRing l))
    (c : ∀ j : Qb →+* Ql l, Ind j P → ∃ H : Subgroup (Γ l), IsCrystallineRep H (pullbackToLocalGalois j (LiftingStatements.gen r))) :
    ∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j', Ind j' P → IsCrystallineRep (localGaloisSubgroup j' F' P) (pullbackToLocalGalois j' (LiftingStatements.gen r)) := by
  obtain ⟨j, hj⟩ := exInd hP hl
  obtain ⟨H, c⟩ := c j hj
  exact krasner1 F hj r c
end AutomorphyLifting.KrasnerCrystalline
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.D
variable {p : ℕ} [Fact p.Prime]

theorem hasSL2_of {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (h : FontaineMazurTotallyReal.BigImage F r) : G.FontaineMazurStatements.ImageContainsSL2 F (red r) := by
  obtain ⟨i, Y, hY⟩ := h
  refine ⟨Y, fun s d e => ?_⟩
  have ex : ∀ a b, ∃ x, i x = s.val a b := fun a b => (bot_le : ⊥ ≤ i.fieldRange) (e a b)
  choose x hx using ex
  have hm : (Matrix.of x).map i = s.val := Matrix.ext hx
  have d' : (Matrix.of x).det = 1 := i.injective (by rw [RingHom.map_det, map_one]; simpa [RingHom.mapMatrix_apply, hm] using d)
  obtain ⟨g, hg, e'⟩ := hY ⟨Matrix.of x, d'⟩
  refine ⟨g, hg, ?_⟩
  have e2 : ∀ A : GL (Fin 2) (ladicResidueField p), Y⁻¹ * (Y * A * Y⁻¹) * Y = A := fun A => by group
  rw [e', e2]
  exact Units.ext hm

theorem fontaineMazurTotallyReal_of (h : G.FontaineMazurStatements.FontaineMazurAnyResidueField) : FontaineMazurTotallyReal.FontaineMazurOddRankTwo := by
  intro p u _ F _ _ r hp hu hpu hrep hunr hodd hdet hfin hpc norms_le_uniformBound ι
  have g : G.FontaineMazurStatements.IsGeometricParallelWeight u F r := ⟨hrep, hunr, hodd, by
    obtain ⟨χ, m, m0, -, hm, e⟩ := hdet
    exact ⟨m, m0, fun g hg => by rw [e g hg, ← Units.val_pow_eq_pow_val, hm g hg, Units.val_one]⟩, hfin,
    fun P hP hl => by
      obtain ⟨F', le, fd, c⟩ := AutomorphyLifting.KrasnerCrystalline.krasner F hP hl r fun j hj => by
        obtain ⟨H, -, c⟩ := (hpc P hP hl j hj).1
        exact ⟨H, c⟩
      exact ⟨⟨F', le, fd, c⟩, fun j hj => ⟨PrimeFieldDeRhamLemmas.deRham_of_crystalline_restrict le hrep hj (c j hj), (hpc P hP hl j hj).2⟩⟩⟩
  exact h p u F ι r hp hu hpu g (hasSL2_of norms_le_uniformBound)

end TotallyRealModularity.D
end
end
