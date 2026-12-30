import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.ProductOfLocalDimensions
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalFactors
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.Vanishing
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.ImageInCohomology
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.HeckeSubalgebra
import Gln.ArtinConjecture.GaloisFields.Families.SignComparison.AdjacentDegrees
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU)
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}

structure DegreeComparisonClauses (i : ℕ) (e : TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i) : Prop where
  inj : Function.Injective e
  smul : ∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x
  range : Set.range e = (RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) i : Set (HcV D U' σ i))
  eT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) x)
  eU : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hp : (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      (∀ w', w' ≠ w.1 → comp D t w' = 1) →
      comp D t w.1 = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) →
      IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = B.iC (lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)) • e (cohomologyEndomorphism i (cochainMapOfHom D (o.U w)) x)
  eR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) (plus : Bool), (if plus then k ≤ B.b + 1 else k ≤ B.b) →
      ∀ (j : Fin D.r) (m : ℕ), PlaceLiesAbove w.1 (D.q j m) → ∀ (emb : (D.q j m).adicCompletion D.F →+* w.1.adicCompletion D.K),
        (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) →
      ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
        (∀ w', w' ≠ w.1 → comp D t w' = 1) →
        comp D t w.1 = Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
          (if Str D w.1 then emb (D.unif j m) else (emb (D.unif j m))⁻¹) else 1) →
        IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
        ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D (if plus then o.P w k else o.M w k)) x)
  heckeOperator_compat : ∀ (hh : RamifiedHeckeFunction D c W0) (ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsTwistedHeckeOperator W0 f cc hh ψ0 → IsHeckeElementOperator D U' σ (fun a : c.O => B.iC (a : Ql B.p)) hh ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ i (e x) = e (cohomologyEndomorphism i (cochainMapOfHom D ψ0) x)

abbrev badPlacesAtLevel (D : Datum B) (n : ℕ) : Set (RamanujanSelberg.Pl D.K) := {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}

variable {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

section ops
variable (hcc : 1 ≤ cc) (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw (badPlacesAtLevel D n)) (hSf : (badPlacesAtLevel D n).Finite)
  (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
  (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
  (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ badPlacesAtLevel D n → ∀ k, 0 < k → k ≤ D.N → ev D w.1 k (A w.1) = B.iC (f (T D c n w k)))
  (E : ∀ i, TwistedPadicCohomology W0 f cc i →+ HcV D U' σ i) (hE : ∀ i, DegreeComparisonClauses o i (E i))
  {Y1 Y0 : Type} [AddCommGroup Y1] [Module ℂ Y1] [AddCommGroup Y0] [Module ℂ Y0]
  (G1 : Y1 →ₗ[ℂ] HcV D U' σ (D.β + 1)) (G0 : Y0 →ₗ[ℂ] HcV D U' σ D.β)
  (ρ1 : ∀ w : hSf.toFinset, Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ Y1)
  (ρ0 : ∀ w : hSf.toFinset, Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ Y0)
  (hr1 : ∀ v, v ∈ GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A (D.β + 1) ↔ ∃ y, G1 y = v)
  (h1 : ActBy (D.β + 1) hSf G1 ρ1) (h0 : ActBy D.β hSf G0 ρ0)
  (hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w)))

include hcc hL hUw hm hA hE hfd h1 h0 hr1 in
theorem proj_exists (hπ : ∀ w, IsUnif (D := D) (πU w)) (hr0 : ∀ v, v ∈ GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A D.β ↔ ∃ y, G0 y = v)
    (hG1 : GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A (D.β + 1) ≠ ⊥ → Function.Injective G1) (hG0 : Function.Injective G0)
    (hc : ∀ w w' : hSf.toFinset, w ≠ w' → ∀ X X', Commute (ρ0 w X) (ρ0 w' X')) :
    ∃ P ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U' (badPlacesAtLevel D n) A),
      (∀ x ∈ UnitPartEigenspace o (D.β + 1), P.1 (E _ x) = E _ x) ∧
        ∀ z ∈ GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A D.β, ∃ x ∈ UnitPartEigenspace o D.β, E _ x = P.2 z := by
  have hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal := fun w => ArtinGaloisProofs.LevelGaloisStability.p_mem w.2
  obtain ⟨L⟩ := exists_locOps (n := n) (σw := σw) hL.2.2.2.1 hπ
  have hfd' : ∀ w : hSf.toFinset, FiniteDimensional ℂ (Fix (σw w) (Uw w)) := fun w => hfd w
  choose Tg hTg using fun (w : hSf.toFinset) (g : {g : GL (Fin D.N) (w.1.adicCompletion D.K) //
      ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g ∈ LevelSubgroup D n cc}) =>
    ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σ := σw w.1) (Uw w.1) (hL.2.2.2.1 w.1).1 (hL.2.2.2.1 w.1).2 g.1
  obtain ⟨P, hP, hP1, hP0⟩ := exists_proj (V := fun w : hSf.toFinset => Fix (σw w) (Uw w))
    (Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U' (badPlacesAtLevel D n) A)) G1 G0 ρ1 ρ0 hc
    (fun w R => lift_end hL (hSf.mem_toFinset.1 w.2) (σw w) (hfd w) G1 G0 hr1 (ρ1 w) (ρ0 w) (h1 w) (h0 w) R)
    (fun w g => Tg w g - inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g.1) • 1) (fun w k => L.T w.1 k) (fun w k => condSet πU hp w.1 k)
  refine ⟨P, hP, fun x hx => ?_, fun z hz => ?_⟩
  · by_cases hne : GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A (D.β + 1) = ⊥
    · have h : E _ x ∈ GeneralisedHeckeEigenspace₂ D U' σ (badPlacesAtLevel D n) A (D.β + 1) := map_GE o (E _) (hE _).smul (hE _).eT (fun w h => h) hA hx
      rw [hne, Submodule.mem_bot] at h
      rw [h, map_zero]
    · obtain ⟨y, hy, e⟩ := (img_eq o _ hcc hπ hp hSf (fun _ => Iff.rfl) hL hUw hm hA L (E _) (hE _).inj (hE _).smul
        (hE _).range (hE _).eT (hE _).eU (hE _).eR G1 (hG1 hne) hr1 ρ1 h1 Tg hTg _).1 ⟨x, hx, rfl⟩
      rw [← e]
      exact hP1 y hy
  · obtain ⟨y, rfl⟩ := (hr0 z).1 hz
    obtain ⟨y', hy', e⟩ := hP0 y
    obtain ⟨x, hx, e'⟩ := (img_eq o _ hcc hπ hp hSf (fun _ => Iff.rfl) hL hUw hm hA L (E _) (hE _).inj (hE _).smul
      (hE _).range (hE _).eT (hE _).eU (hE _).eR G0 hG0 hr0 ρ0 h0 Tg hTg _).2 ⟨y', hy', rfl⟩
    exact ⟨x, hx, e'.trans e.symm⟩

include hcc hL hUw hm hE hr1 h1 in
theorem exists_intertwining_hecke_pair (hh : RamifiedHeckeFunction D c W0) (ψ0 : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))
    (hψ0 : IsTwistedHeckeOperator W0 f cc hh ψ0) : ∃ P ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U' (badPlacesAtLevel D n) A),
      (∀ x, P.1 (E _ x) = E _ (cohomologyEndomorphism (D.β + 1) (cochainMapOfHom D ψ0) x)) ∧ ∀ x, P.2 (E _ x) = E _ (cohomologyEndomorphism D.β (cochainMapOfHom D ψ0) x) := by
  have hone : ∀ w ∈ badPlacesAtLevel D n, ∀ g φ', IsDoubleCosetHeckeOperator₃ D U' σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) φ' →
      adjacentDegreeEndPair D U' σ φ' ∈ Algebra.adjoin ℂ (EigenspacePreservingHeckePairs D σ U' (badPlacesAtLevel D n) A) := by
    intro w hw' g φ' hφ
    refine Algebra.subset_adjoin ⟨⟨ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g, φ', fun u hu =>
      (comp_one_iff _ u).2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne (fun h : u = w => hu (h ▸ hw')) _), hφ, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := (hr1 x).1 hx
    obtain ⟨Tw, hT⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σ := σw w) (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 g
    exact (hr1 _).2 ⟨_, (h1 ⟨w, hSf.mem_toFinset.2 hw'⟩ g φ' Tw hφ hT y).symm⟩
  have hUc : ∀ w, ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D w → (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = Ucg (D := D) w :=
    fun w hw => localLevel_eq_Ucg_of_mem_sdiff hcc hUw hm hw
  obtain ⟨ψ, hψ, hψA⟩ := exists_operator_adjacentDegreeEndPair_mem_adjoin (A := A) hL
    (fun u hu => (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1 u).2 fun v => by
      by_cases hv : ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D v
      · rw [← SetLike.mem_coe, hUc v hv]; exact (hu v).1 hv
      · rw [(hu v).2 hv]; exact (Uw v).one_mem)
    (fun u hu v => ⟨fun hv => by
        rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_pos (show ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D v from hv), ← hUc v hv]; exact (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1 u).1 hu v,
      fun hv => by rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces, if_neg (show ¬ ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D v from hv)]⟩)
    (fun w ⟨v, hv, hov⟩ => ⟨v, Or.inl hv.1, hov⟩) hone hh
  exact ⟨_, hψA, fun x => (hE _).heckeOperator_compat hh ψ0 ψ hψ0 hψ x, fun x => (hE _).heckeOperator_compat hh ψ0 ψ hψ0 hψ x⟩

end ops

end ArtinGaloisProofs.GaloisOperatorSign
