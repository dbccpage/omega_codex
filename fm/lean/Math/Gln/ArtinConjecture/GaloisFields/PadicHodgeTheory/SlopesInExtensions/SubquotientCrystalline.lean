import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.CharpolyMultiplicative
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.HodgeTateSubadditive
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open PadicHodge

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions
variable {p : ℕ} [Fact p.Prime]

theorem sub_crys {k n : ℕ} {H : Subgroup (Γ p)} {V : LRep p (k + n)} {U₁ : LRep p k} {U₂ : LRep p n}
    (hV : ∀ g ∈ H, ∃ c, (V g).val = bd (U₁ g).val c 0 (U₂ g).val) (hc : Crys H V) : Crys H U₁ ∧ Crys H U₂ := by
  let e := finSumFinEquiv (m := k) (n := n)
  let ι : Matrix (Fin (k + n)) (Fin k) (Qp p) := Matrix.of fun a j => if a = e (Sum.inl j) then 1 else 0
  let l : Matrix (Fin k) (Fin (k + n)) (Qp p) := Matrix.of fun j a => if a = e (Sum.inl j) then 1 else 0
  let q : Matrix (Fin n) (Fin (k + n)) (Qp p) := Matrix.of fun j a => if a = e (Sum.inr j) then 1 else 0
  let s : Matrix (Fin (k + n)) (Fin n) (Qp p) := Matrix.of fun a j => if a = e (Sum.inr j) then 1 else 0
  have cw : PerfectRingCohomology.IsCrystallineWithWeights H V Set.univ := ⟨hc, fun _ _ _ => trivial⟩
  have h1 : l * ι = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    by_cases hij : i = j
    · subst hij; simp [l, ι, Matrix.one_apply, e.injective.eq_iff]
    · simp [l, ι, Matrix.one_apply, e.injective.eq_iff, hij, Ne.symm hij]
  have h2 : q * s = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    by_cases hij : i = j
    · subst hij; simp [q, s, Matrix.one_apply, e.injective.eq_iff]
    · simp [q, s, Matrix.one_apply, e.injective.eq_iff, hij, Ne.symm hij]
  refine ⟨(PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep h1 (fun g hg => ?_) cw).1, (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient h2 (fun g hg => ?_) cw).1⟩
  · obtain ⟨c, hc⟩ := hV g hg
    rw [hc]
    ext a j
    obtain ⟨t, rfl⟩ := e.surjective a
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    rcases t with t | t <;> simp [bd, ι, Matrix.reindex_apply, e.injective.eq_iff, Fintype.sum_sum_type, e]
  · obtain ⟨c, hc⟩ := hV g hg
    rw [hc]
    ext j a
    obtain ⟨t, rfl⟩ := e.surjective a
    rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type]
    rcases t with t | t <;> simp [bd, q, Matrix.reindex_apply, e.injective.eq_iff, Fintype.sum_sum_type, e]

end ArtinGaloisProofs.SlopesInExtensions
