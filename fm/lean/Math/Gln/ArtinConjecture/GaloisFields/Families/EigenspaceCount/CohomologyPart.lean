import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalParts
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.SemilinearEigenclasses
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.OnCohomology
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU)
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}

theorem selectedPart_mem_maxGenEigenspace {i : ℕ} {x : TwistedPadicCohomology W0 f cc i} (hx : x ∈ UnitPartEigenspace o i) (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    x ∈ (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))).maxGenEigenspace (f (T D c n w (j.val + 1))) := by
  simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf] at hx
  exact hx.2 w j

theorem map_GE {i : ℕ} (e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i) (he : ∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x)
    (eT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x))
    {S : Set (RamanujanSelberg.Pl D.K)} (hS : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → w ∈ S) {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
    (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ S → ∀ k, 0 < k → k ≤ D.N → ev D w.1 k (A w.1) = B.iC (f (T D c n w k)))
    {x : TwistedPadicCohomology W0 f cc i} (hx : x ∈ UnitPartEigenspace o i) : e x ∈ GeneralisedHeckeEigenspace₂ D U' σ S A i := by
  refine mem_GE fun w hw j ϖ hϖ t ht φ hφ => ?_
  have hw' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun h => hw (hS w h)
  obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 (selectedPart_mem_maxGenEigenspace o hx ⟨w, hw'⟩ j)
  refine ⟨k, ?_⟩
  rw [semi_pow B.iC.toRingHom e he (cohomologyEndomorphism i (cochainMapOfHom D (o.T ⟨w, hw'⟩ j))) _
    (fun y => eT ⟨w, hw'⟩ j ϖ t φ hϖ ht hφ y) (f (T D c n ⟨w, hw'⟩ (j.val + 1))) _
    (hA ⟨w, hw'⟩ hw (j.val + 1) (Nat.succ_pos _) j.isLt) k x, hk, map_zero]

theorem exists_loc (w : RamanujanSelberg.Pl D.K) (j : ℕ) (ϖ : (w.adicCompletion D.K)ˣ) : ∃ t, IsLoc D w j ϖ t := by
  refine ⟨ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (diagGL w (fun a => if a.val < j then (ϖ : w.adicCompletion D.K) else 1) fun a => ?_),
    fun a b u => ?_⟩
  · split
    exacts [ϖ.ne_zero, one_ne_zero]
  · by_cases hu : u = w
    · subst hu
      show (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc u D.N _)).val a b = _
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
      show Matrix.diagonal _ a b = _
      rw [Matrix.diagonal_apply]
      by_cases hj : a.val < j
      · rw [if_pos hj, dif_pos ⟨rfl, hj⟩]
      · rw [if_neg hj, dif_neg fun h => hj h.2]
    · show (atW D u (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N _)).val a b = _
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu, Units.val_one, Matrix.one_apply, dif_neg fun h => hu h.1]

theorem of_GE {i : ℕ} (e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i) (hinj : Function.Injective e)
    (he : ∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x)
    (eT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x))
    {S : Set (RamanujanSelberg.Pl D.K)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S) (hS : ∀ w, w ∈ S ↔ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
    (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ S → ∀ k, 0 < k → k ≤ D.N → ev D w.1 k (A w.1) = B.iC (f (T D c n w k)))
    {x : TwistedPadicCohomology W0 f cc i} (hx : e x ∈ GeneralisedHeckeEigenspace₂ D U' σ S A i) (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    x ∈ (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))).maxGenEigenspace (f (T D c n w (j.val + 1))) := by
  have hw : w.1 ∉ S := fun h => w.2 ((hS _).1 h)
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif w.1
  obtain ⟨t, ht⟩ := exists_loc w.1 (j.val + 1) ϖ
  obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw S hL t
  simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hx
  have hk := hx w.1 hw ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ϖ hϖ t ht φ hφ
  rw [Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab => ?_)] at hk
  · obtain ⟨k, hk⟩ := hk
    rw [LinearMap.mem_ker, semi_pow B.iC.toRingHom e he (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))) _
      (fun y => eT w j ϖ t φ hϖ ht hφ y) (f (T D c n w (j.val + 1))) _
      (hA w hw (j.val + 1) (Nat.succ_pos _) j.isLt) k x, ← map_zero e] at hk
    exact Module.End.mem_maxGenEigenspace _ _ _ |>.2 ⟨k, hinj hk⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    intro v hv
    rw [LinearMap.mem_ker, Nat.add_comm a d, pow_add, Module.End.mul_apply, LinearMap.mem_ker.1 hv, map_zero]

end ArtinGaloisProofs.GenEigenspaceTensorSums
