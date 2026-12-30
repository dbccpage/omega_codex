import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalParts
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} (D : Datum B) (n : ℕ) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
  (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)

structure LocOps where
  tU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, GL (Fin D.N) (w.1.adicCompletion D.K)
  TU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, Fix (σw w.1) (Uw w.1) →ₗ[ℂ] Fix (σw w.1) (Uw w.1)
  hU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w},
    (tU w).val = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) ∧
      ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w.1) (Uw w.1) (tU w) (TU w)
  jR : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → Fin D.r
  hj : ∀ w, PlaceLiesAbove w.1 (D.q (jR w) n)
  emb : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, (D.q (jR w) n).adicCompletion D.F →+* w.1.adicCompletion D.K
  hemb : ∀ w, ∀ x : D.F, emb w (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x
  tP : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ℕ → GL (Fin D.N) (w.1.adicCompletion D.K)
  tM : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ℕ → GL (Fin D.N) (w.1.adicCompletion D.K)
  P : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ℕ → Fix (σw w.1) (Uw w.1) →ₗ[ℂ] Fix (σw w.1) (Uw w.1)
  M : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ℕ → Fix (σw w.1) (Uw w.1) →ₗ[ℂ] Fix (σw w.1) (Uw w.1)
  hP : ∀ w k, (tP w k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < k then
      (if Str D w.1 then emb w (D.unif (jR w) n) else (emb w (D.unif (jR w) n))⁻¹) else 1) ∧
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w.1) (Uw w.1) (tP w k) (P w k)
  hM : ∀ w k, (tM w k).val = Matrix.diagonal (fun a : Fin D.N => if a.val < B.b + 1 + k then
      (if Str D w.1 then emb w (D.unif (jR w) n) else (emb w (D.unif (jR w) n))⁻¹) else 1) ∧
    ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w.1) (Uw w.1) (tM w k) (M w k)

variable {D n σw Uw πU}

theorem exists_locOps (hoc : ∀ w, IsOpen (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧
      IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))))
    (hπ : ∀ w, IsUnif (D := D) (πU w)) : Nonempty (LocOps D n σw Uw πU) := by
  have hR : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, ∃ j : Fin D.r, PlaceLiesAbove w.1 (D.q j n) := fun w => by
    obtain ⟨v, hv, hov⟩ := w.2
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split at hv
    · exact hv.elim
    · obtain ⟨j, rfl⟩ := hv; exact ⟨j, hov⟩
  choose jR hj using hR
  choose emb hemb using fun w => (ArtinGalois.Fam.eUnif_holds B D (jR w) n w.1 (hj w)).1
  have hne : ∀ w, emb w (D.unif (jR w) n) ≠ 0 := fun w => ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne _
  let tU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, GL (Fin D.N) (w.1.adicCompletion D.K) := fun w =>
    diagGL w.1 (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) fun a => by
      have := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ w)
      split
      · exact one_ne_zero
      · split
        exacts [this, inv_ne_zero this]
  let tP : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (_ : ℕ), GL (Fin D.N) (w.1.adicCompletion D.K) := fun w k =>
    diagGL w.1 (fun a : Fin D.N => if a.val < k then
      (if Str D w.1 then emb w (D.unif (jR w) n) else (emb w (D.unif (jR w) n))⁻¹) else 1) fun a => by
      split
      · split
        exacts [hne w, inv_ne_zero (hne w)]
      · exact one_ne_zero
  choose TU hTU using fun w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} =>
    ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σ := σw w.1) (Uw w.1) (hoc w.1).1 (hoc w.1).2 (tU w)
  choose P hP using fun (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) =>
    ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σ := σw w.1) (Uw w.1) (hoc w.1).1 (hoc w.1).2 (tP w k)
  exact ⟨⟨tU, TU, fun w => ⟨rfl, hTU w⟩, jR, hj, emb, hemb, tP, fun w k => tP w (B.b + 1 + k), P,
    fun w k => P w (B.b + 1 + k), fun w k => ⟨rfl, hP w k⟩, fun w k => ⟨rfl, hP w _⟩⟩⟩

abbrev ConditionIndex (D : Datum B) (n : ℕ) (w : RamanujanSelberg.Pl D.K) : Type :=
  PLift (D.LiesAbovePlaceSet₂ D.P w) ⊕ PLift (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) × (Unit ⊕ Fin (B.b + 2) ⊕ Fin (B.b + 1))

def LocOps.T (L : LocOps D n σw Uw πU) (w : RamanujanSelberg.Pl D.K) : ConditionIndex D n w → Module.End ℂ (Fix (σw w) (Uw w))
  | .inl h => L.TU ⟨w, h.down⟩
  | .inr (h, .inl _) => L.P ⟨w, h.down⟩ (B.b + 1)
  | .inr (h, .inr (.inl j)) =>
      B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • L.P ⟨w, h.down⟩ j.val -
        B.iC ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1
  | .inr (h, .inr (.inr j)) =>
      B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • L.M ⟨w, h.down⟩ j.val -
        B.iC (Nat.choose B.b j.val : Ql B.p) • L.P ⟨w, h.down⟩ (B.b + 1)

def condSet (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (w : RamanujanSelberg.Pl D.K) : ConditionIndex D n w → Set ℂ
  | .inl h => {a | ‖B.iC.symm a‖ = ‖lowestWeightEigenvalue (basic D) ⟨w, hp ⟨w, h.down⟩⟩ (πU ⟨w, h.down⟩)‖}
  | .inr (_, .inl _) => {a | ‖B.iC.symm a‖ = 1}
  | .inr (_, .inr _) => {a | ‖B.iC.symm a‖ < 1}

end ArtinGaloisProofs.GenEigenspaceTensorSums
