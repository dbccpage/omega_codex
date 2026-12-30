import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.IdeleTopClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Defs
noncomputable section
namespace ArtinAllFields.Zeta
open NumberField ArtinAllFields.Cx RankOneMeasure
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem zetaOne_formula (X : Side p K) : ∃ u : ℤˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (κ : X.KroneckerData R) (S : Set (Pl K))
    (la : (Af K)ˣ → R), IsLev p S → IsNilpotent (p : R) → IsClassFn S la → ∀ (ι : Type) [Fintype ι] (a : ι → (Af K)ˣ),
    (∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / cl X.P (a i))) →
    Units.torsionOrder K * zetaOne κ S la =
      (u : ℤ) * ∑ i, integ (unitCube (κ.c _) (fundUnit K)) ((shell S (a i)).indicator fun y => weight X la (glue S (a i) y)) := by
  refine (top_classes X).imp fun u hu R _ _ κ S la lev nil h ι _ a ha => ?_
  obtain ⟨n, h⟩ := (eventually_deep X lev nil h).exists
  rw [h.zetaOne, ← nsmul_eq_mul, tp, hu R S lev.finite n _ _ h.isLab (h.isCoc κ) ι (fun i => a i), zsmul_eq_mul, unitCube_eq X.P]
  · simp only [integ_shell (Kron.IsDist.kuhn (v := corner K) fun s _ => isDist_univ_ek (κ.cocycle J1) s) lev.finite h.inv, Kron.kuhn_const_mul]
  · refine QuotientGroup.mk_surjective.forall.2 fun x => (existsUnique_congr fun i => ?_).1 (ha (cl X.P x))
    refine (exists_congr fun γ => ?_).trans (scl_surjective.comp inv_surjective).exists.symm
    have (y : (Af K)ˣ) : IsSUnit ∅ (cl X.P y) ↔ y ∈ lvl 0 ∅ :=
      ⟨fun h => by simpa using cl_mem (n := 0) (S := ∅) (x := cl X.P y) (fun v => ⟨h v (by simp), by simp⟩) X.P, fun h v _ => (cl_mem h _ v).1⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_div, QuotientGroup.eq, ← this]
    simp [io, ← mul_div_assoc, mul_comm]

end ArtinAllFields.Zeta
