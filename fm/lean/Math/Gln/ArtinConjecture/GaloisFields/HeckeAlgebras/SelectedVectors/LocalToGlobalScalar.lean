import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeOperatorsLocalGlobal
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.ProductOfLocalDimensions
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalFactors
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SelectedClassScalars
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.GenEigenspaceTensorSums
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : LevelOperatorChoice W0 f cc πU)
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

def localSelectedPart (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) (L : LocOps D n σw Uw πU)
    (hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (w : RamanujanSelberg.Pl D.K) :
    Submodule ℂ (Fix (σw w) (Uw w)) :=
  NebentypusEigenspace f cc w (σw w) (Uw w) ⊓ ⨅ k : ConditionIndex D n w, gp (L.T w k) (condSet πU hp w k)

theorem global_scalar_of_local_scalar (hcc : 1 ≤ cc) (hπ : ∀ w, IsUnif (D := D) (πU w))
    (hp : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, (B.p : 𝓞 D.K) ∈ w.1.asIdeal)
    {S : Set (RamanujanSelberg.Pl D.K)} (hSf : S.Finite) (hS : ∀ w, w ∈ S ↔ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S)
    (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
    {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
    (hA : ∀ (w : PlaceOutsideLevel D n), w.1 ∉ S → ∀ k, 0 < k → k ≤ D.N → ev D w.1 k (A w.1) = B.iC (f (T D c n w k)))
    (hfd : ∀ w, FiniteDimensional ℂ (Fix (σw w) (Uw w))) (L : LocOps D n σw Uw πU)
    (e : TwistedPadicCohomology W0 f cc D.β →+ HcV D U' σ D.β) (hinj : Function.Injective e)
    (he : ∀ (a : Ql B.p) x, e (a • x) = B.iC a • e x)
    (hrange : Set.range e = (RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) D.β : Set (HcV D U' σ D.β)))
    (eT : ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (ϖ : (w.1.adicCompletion D.K)ˣ) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      IsUnif (D := D) (ϖ : w.1.adicCompletion D.K) → IsLoc D w.1 (j.val + 1) ϖ t → IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ D.β (e x) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.T w j)) x))
    (eU : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (hp : (B.p : 𝓞 D.K) ∈ w.1.asIdeal) (t : FiniteAdelicGL₁₁ D)
      (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
      (∀ w', w' ≠ w.1 → comp D t w' = 1) →
      comp D t w.1 = Matrix.diagonal (fun a => if a = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) →
      IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
      ∀ x, CohomologyEndomorphism₂ D U' σ ψ D.β (e x) = B.iC (lowestWeightEigenvalue (basic D) ⟨w.1, hp⟩ (πU w)) • e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.U w)) x))
    (eR : ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (k : ℕ) (plus : Bool), (if plus then k ≤ B.b + 1 else k ≤ B.b) →
      ∀ (j : Fin D.r) (m : ℕ), PlaceLiesAbove w.1 (D.q j m) → ∀ (emb : (D.q j m).adicCompletion D.F →+* w.1.adicCompletion D.K),
        (∀ x : D.F, emb (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) →
      ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)),
        (∀ w', w' ≠ w.1 → comp D t w' = 1) →
        comp D t w.1 = Matrix.diagonal (fun a : Fin D.N => if a.val < (if plus then k else B.b + 1 + k) then
          (if Str D w.1 then emb (D.unif j m) else (emb (D.unif j m))⁻¹) else 1) →
        IsDoubleCosetHeckeOperator₃ D U' σ t ψ →
        ∀ x, CohomologyEndomorphism₂ D U' σ ψ D.β (e x) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (if plus then o.P w k else o.M w k)) x))
    (e2 : GeneralisedHeckeEigenspace₂ D U' σ S A D.β ≃ₗ[ℂ] (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)))
    (he2 : ∀ (w : hSf.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
      (φ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
      (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U' σ t φ →
      ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
        CohomologyEndomorphism₂ D U' σ φ D.β (e2.symm y : HcV D U' σ D.β) =
          (e2.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV D U' σ D.β))
    (w0 : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) :
    (∀ (j : ℕ), j ≤ B.b + 1 → ∀ a : ℂ, (∀ v ∈ localSelectedPart f cc L hp w0.1, L.P w0 j v = a • v) →
      ∀ x ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.P w0 j)) x = B.iC.symm a • x) ∧
    (∀ (j : ℕ), j ≤ B.b → ∀ a : ℂ, (∀ v ∈ localSelectedPart f cc L hp w0.1, L.M w0 j v = a • v) →
      ∀ x ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (o.M w0 j)) x = B.iC.symm a • x) := by
  haveI : ∀ w : hSf.toFinset, FiniteDimensional ℂ (Fix (σw w) (Uw w)) := fun w => hfd w
  choose Tg hTg using fun (w : hSf.toFinset) (g : {g : GL (Fin D.N) (w.1.adicCompletion D.K) //
      ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g ∈ LevelSubgroup D n cc}) =>
    ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σ := σw w.1) (Uw w.1) (hL.2.2.2.1 w.1).1 (hL.2.2.2.1 w.1).2 g.1
  let K : hSf.toFinset → Type := fun w => {g : GL (Fin D.N) (w.1.adicCompletion D.K) //
      ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g ∈ LevelSubgroup D n cc}
  let Lk : ∀ w, K w → Module.End ℂ (Fix (σw w.1) (Uw w.1)) := fun w g => Tg w g - inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g.1) • 1
  let Z : Submodule ℂ (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)) :=
    ⨅ w : hSf.toFinset, ((⨅ k, LinearMap.ker (upd w (Lk w k))) ⊓
      ⨅ k : ConditionIndex D n w.1, gp (upd w (L.T w.1 k)) (condSet πU hp w.1 k))
  let G : (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)) →ₗ[ℂ] HcV D U' σ D.β :=
    (GeneralisedHeckeEigenspace₂ D U' σ S A D.β).subtype ∘ₗ e2.symm.toLinearMap
  have hG : Function.Injective G := (Subtype.val_injective.comp e2.symm.injective)
  have hGs : ∀ (a : ℂ) y, G.toAddMonoidHom (a • y) = (RingEquiv.refl ℂ) a • G.toAddMonoidHom y := fun a y => G.map_smul a y
  have hop : ∀ (w : hSf.toFinset) (g : GL (Fin D.N) (w.1.adicCompletion D.K))
      (Tw : Fix (σw w.1) (Uw w.1) →ₗ[ℂ] Fix (σw w.1) (Uw w.1)), ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw w.1) (Uw w.1) g Tw →
      ∃ φ, IsDoubleCosetHeckeOperator₃ D U' σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g) φ ∧ ∀ y, CohomologyEndomorphism₂ D U' σ φ D.β (G y) = G (upd w Tw y) := by
    intro w g Tw hT
    obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U' Uw S hL (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N g)
    exact ⟨φ, hφ, fun y => he2 w _ g φ Tw (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
      (congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) g)) hφ hT y⟩
  have hS' : ∀ {Z : Set (RamanujanSelberg.Pl D.F)} {w : RamanujanSelberg.Pl D.K}, Z ⊆ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n → D.LiesAbovePlaceSet₂ Z w → w ∈ hSf.toFinset :=
    fun hZ ⟨v, hv, hov⟩ => hSf.mem_toFinset.2 ((hS _).2 ⟨v, hZ hv, hov⟩)
  have hle : ∀ x ∈ UnitPartEigenspace o D.β, e x ∈ GeneralisedHeckeEigenspace₂ D U' σ S A D.β := fun x hx => map_GE o e he eT (fun w hw => (hS w).2 hw) hA hx
  have hfix : ∀ x ∈ UnitPartEigenspace o D.β, ∃ y ∈ Z, e x = G y := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, e x = G y := ⟨e2 ⟨e x, hle x hx⟩, by simp [G]⟩
    obtain ⟨⟨hU, hP⟩, ⟨hPj, hMj⟩, -⟩ := (mem_selectedPart o x).1 hx
    refine ⟨y, ?_, hy⟩
    simp only [Z, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
    refine fun w => ⟨fun g => ?_, fun k => ?_⟩
    · have h : G y ∈ RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) D.β := by
        rw [← hy, ← SetLike.mem_coe, ← hrange]
        exact Set.mem_range_self x
      obtain ⟨φ, hφ, hy'⟩ := hop w g.1 _ (hTg w g)
      simp only [RightTranslationEigenspace, Submodule.mem_iInf] at h
      have := h _ g.2 φ (isRt_of_isHk_of_normalizes (fun x hx => conj_mem hcc hL.1 hUw hm g.2 hx) hφ)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hy'] at this
      apply hG
      rw [map_zero, factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul]
      exact this
    · have key : ∀ (S' : Module.End ℂ (HcV D U' σ D.β)) (T' : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
          (R : Module.End ℂ (Fix (σw w.1) (Uw w.1))) (cst : ℂ) (P : Set (Ql B.p)) (Q : Set ℂ),
          (∀ z, S' (e z) = cst • e (T' z)) → cst ≠ 0 → (∀ z, S' (G z) = G (upd w R z)) →
          (fun a => cst * B.iC a) '' P = Q → x ∈ gp T' P → y ∈ gp (upd w R) Q := by
        intro S' T' R cst P Q h1 hc h2 hPQ hx'
        rw [mem_genEigenspaceSum_iff_map_mem (S := S') he h1 hc hinj, hPQ, hy] at hx'
        rw [mem_genEigenspaceSum_iff_map_mem (e := G.toAddMonoidHom) (S := S') (c := (1 : ℂ)) hGs (fun z => (h2 z).trans (one_smul ℂ _).symm)
            one_ne_zero hG (P := Q)]
        simpa using hx'
      have eP : ∀ (h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1) (j : ℕ), j ≤ B.b + 1 → ∃ φ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ),
          (∀ z, CohomologyEndomorphism₂ D U' σ φ D.β (e z) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w.1, h⟩ j)) z)) ∧
          ∀ z, CohomologyEndomorphism₂ D U' σ φ D.β (G z) = G (upd w (L.P ⟨w.1, h⟩ j) z) := by
        intro h j hj
        obtain ⟨φ, hφ, hy'⟩ := hop w _ _ (L.hP ⟨w.1, h⟩ j).2
        refine ⟨φ, fun z => ?_, hy'⟩
        simpa using eR ⟨w.1, h⟩ j true (by simpa using hj) (L.jR _) n (L.hj _) (L.emb _) (L.hemb _) _ φ
          (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
          ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (by simpa using (L.hP ⟨w.1, h⟩ j).1)) hφ z
      rcases k with h | ⟨h, u | j | j⟩
      · obtain ⟨φ, hφ, hy'⟩ := hop w _ _ (L.hU ⟨w.1, h.down⟩).2
        refine key _ _ _ _ _ _ (eU ⟨w.1, h.down⟩ (hp ⟨w.1, h.down⟩) _ φ
          (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
          ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (L.hU ⟨w.1, h.down⟩).1) hφ) ?_ hy'
          (img_norm_eq ?_) (hU ⟨w.1, h.down⟩)
        · exact (map_ne_zero _).2 (ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ _)))
        · exact ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ _))
      · obtain ⟨φ, h1, h2⟩ := eP h.down (B.b + 1) le_rfl
        exact key _ _ _ 1 _ _ (fun z => (h1 z).trans (one_smul ℂ _).symm) one_ne_zero h2 img_norm_one (hP ⟨w.1, h.down⟩)
      · obtain ⟨φ, h1, h2⟩ := eP h.down j.val (Nat.le_of_lt_succ j.isLt)
        refine key (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
            (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • CohomologyEndomorphism₂ D U' σ φ D.β -
          B.iC ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) _ _ 1 _ _ (fun z => ?_) one_ne_zero
          (fun z => ?_) (img_norm_lt 1) (hPj ⟨w.1, h.down⟩ j)
        · simp only [one_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h1, ← he, ← map_sub]
        · simp only [LocOps.T, factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            h2, map_sub, map_smul]
      · obtain ⟨φ, h1, h2⟩ := eP h.down (B.b + 1) le_rfl
        obtain ⟨ψ, hψ, hy'⟩ := hop w _ _ (L.hM ⟨w.1, h.down⟩ j.val).2
        have h3 : ∀ z, CohomologyEndomorphism₂ D U' σ ψ D.β (e z) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w.1, h.down⟩ j.val)) z) := fun z => by
          simpa using eR ⟨w.1, h.down⟩ j.val false (by simpa using Nat.le_of_lt_succ j.isLt) (L.jR _) n (L.hj _) (L.emb _)
            (L.hemb _) _ ψ (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
            ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (by simpa using (L.hM ⟨w.1, h.down⟩ j.val).1)) hψ z
        refine key (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
            ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • CohomologyEndomorphism₂ D U' σ ψ D.β -
          B.iC (Nat.choose B.b j.val : Ql B.p) • CohomologyEndomorphism₂ D U' σ φ D.β) _ _ 1 _ _ (fun z => ?_) one_ne_zero (fun z => ?_)
          (img_norm_lt 1) (hMj ⟨w.1, h.down⟩ j)
        · simp only [one_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, h3, ← he, ← map_sub]
        · simp only [LocOps.T, factorEnd_sub, factorEnd_smul, LinearMap.sub_apply, LinearMap.smul_apply, h2, hy', map_sub, map_smul]
  let v0 : hSf.toFinset := ⟨w0.1, hS' Set.subset_union_right w0.2⟩
  haveI : Module.Finite ℂ (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun w : hSf.toFinset => Module.finBasis ℂ (Fix (σw w.1) (Uw w.1)))
  have hker : ∀ (R : Module.End ℂ (Fix (σw v0.1) (Uw v0.1))), (∀ v ∈ localSelectedPart f cc L hp v0.1, R v = 0) →
      ∀ y ∈ Z, upd v0 R y = 0 := by
    intro R hR
    let A' : ∀ w : hSf.toFinset, Module.End ℂ (Fix (σw w.1) (Uw w.1)) := Function.update (fun _ => 0) v0 R
    let L' : ∀ w, K w ⊕ Unit → Module.End ℂ (Fix (σw w.1) (Uw w.1)) := fun w => Sum.elim (Lk w) fun _ => A' w
    let Z' : Submodule ℂ (⨂[ℂ] w : hSf.toFinset, Fix (σw w) (Uw w)) :=
      ⨅ w : hSf.toFinset, ((⨅ k, LinearMap.ker (upd w (L' w k))) ⊓
        ⨅ k : ConditionIndex D n w.1, gp (upd w (L.T w.1 k)) (condSet πU hp w.1 k))
    have hle' : Z' ≤ Z := iInf_mono fun w => inf_le_inf_right _ (le_iInf fun k => iInf_le_of_le (Sum.inl k) le_rfl)
    have hfr : Module.finrank ℂ Z = Module.finrank ℂ Z' := by
      refine (finrank_tensor_ker_inf_genEigenspaceSum K (fun w : hSf.toFinset => ConditionIndex D n w.1) Lk (fun w k => L.T w.1 k) (fun w k => condSet πU hp w.1 k)).trans
        (Eq.trans ?_ (finrank_tensor_ker_inf_genEigenspaceSum (fun w => K w ⊕ Unit) (fun w : hSf.toFinset => ConditionIndex D n w.1) L' (fun w k => L.T w.1 k)
          (fun w k => condSet πU hp w.1 k)).symm)
      refine Finset.prod_congr rfl fun w _ => ?_
      refine LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (le_antisymm ?_ ?_))
      · refine le_inf (le_iInf fun k => ?_) inf_le_right
        rcases k with k | u
        · exact inf_le_left.trans (iInf_le _ k)
        · intro v hv
          show A' w v = 0
          by_cases h : w = v0
          · subst h
            rw [show A' v0 = R from Function.update_self _ _ _]
            refine hR v ?_
            rw [nebentypusEigenspace_eq (σw v0.1) hcc hUw hm (Tg v0) (hTg v0)] at hv
            exact hv
          · rw [show A' w = 0 from Function.update_of_ne h _ _]
            rfl
      · exact inf_le_inf_right _ (le_iInf fun k => iInf_le_of_le (Sum.inl k) le_rfl)
    have hZ : Z' = Z := Submodule.eq_of_le_of_finrank_eq hle' hfr.symm
    intro y hy
    rw [← hZ] at hy
    simp only [Z', Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker] at hy
    have := (hy v0).1 (Sum.inr ())
    simpa [L', A'] using this
  have hfin : ∀ (g : GL (Fin D.N) (v0.1.adicCompletion D.K)) (R : Module.End ℂ (Fix (σw v0.1) (Uw v0.1))) (a : ℂ)
      (T' : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β)), ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator (σw v0.1) (Uw v0.1) g R →
      (∀ φ, IsDoubleCosetHeckeOperator₃ D U' σ (ArtinGaloisProofs.DoubleCosetLeftReps.loc v0.1 D.N g) φ → ∀ z, CohomologyEndomorphism₂ D U' σ φ D.β (e z) = e (T' z)) →
      (∀ v ∈ localSelectedPart f cc L hp v0.1, R v = a • v) → ∀ x ∈ UnitPartEigenspace o D.β, T' x = B.iC.symm a • x := by
    intro g R a T' hg hT hR x hx
    obtain ⟨y, hyZ, hy⟩ := hfix x hx
    obtain ⟨φ, hφ, hy'⟩ := hop v0 g R hg
    have h0 := hker (R - a • 1) (fun v hv => by simp [hR v hv]) y hyZ
    rw [factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at h0
    apply hinj
    rw [← hT φ hφ x, he, RingEquiv.apply_symm_apply, hy, hy', h0, map_smul]
  refine ⟨fun j hj a ha => hfin (L.tP w0 j) (L.P w0 j) a _ (L.hP w0 j).2 (fun φ hφ z => ?_) ha,
    fun j hj a ha => hfin (L.tM w0 j) (L.M w0 j) a _ (L.hM w0 j).2 (fun φ hφ z => ?_) ha⟩
  · simpa using eR w0 j true (by simpa using hj) (L.jR _) n (L.hj _) (L.emb _) (L.hemb _) _ φ
      (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
      ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w0.1) _)).trans (by simpa using (L.hP w0 j).1)) hφ z
  · simpa using eR w0 j false (by simpa using hj) (L.jR _) n (L.hj _) (L.emb _) (L.hemb _) _ φ
      (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
      ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w0.1) _)).trans (by simpa using (L.hM w0 j).1)) hφ z

end ArtinGaloisProofs.SelectedClassScalars
