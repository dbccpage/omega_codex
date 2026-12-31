import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CohomologyPart
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.LocalOperatorsBadPlaces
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
  {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

theorem mem_selectedPart {i : ℕ} (x : TwistedPadicCohomology W0 f cc i) : x ∈ UnitPartEigenspace o i ↔
    ((∀ w, x ∈ gp (cohomologyEndomorphism i (cochainMapOfHom D (o.U w))) {a : Ql B.p | ‖a‖ = 1}) ∧
      (∀ w, x ∈ gp (cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))) {a : Ql B.p | ‖a‖ = 1})) ∧
    ((∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 2)),
      x ∈ gp (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w j.val)) -
        ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) {a : Ql B.p | ‖a‖ < 1}) ∧
     (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : Fin (B.b + 1)),
      x ∈ gp (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism i (cochainMapOfHom D (o.M w j.val)) -
        (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism i (cochainMapOfHom D (o.P w (B.b + 1)))) {a : Ql B.p | ‖a‖ < 1})) ∧
    ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), x ∈ (cohomologyEndomorphism i (cochainMapOfHom D (o.T w j))).maxGenEigenspace (f (T D c n w (j.val + 1))) := by
  simp only [UnitPartEigenspace, Submodule.mem_inf, Submodule.mem_iInf, unitPart_eq, nilPart_eq, and_assoc]

theorem count_eq (hcc : 1 ≤ cc) (hπ : ∀ w, IsUnif (D := D) (πU w))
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
          (e2.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV D U' σ D.β)) :
    Module.finrank (Ql B.p) (UnitPartEigenspace o D.β) = ∏ w : hSf.toFinset,
      Module.finrank ℂ ↥(NebentypusEigenspace f cc w.1 (σw w) (Uw w) ⊓ ⨅ k : ConditionIndex D n w.1, gp (L.T w.1 k) (condSet πU hp w.1 k)) := by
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
  have heig : ∀ y, G y ∈ RightTranslationEigenspace D U' (LevelSubgroup D n cc) σ (inverseNebentypusValue f) D.β ↔ ∀ w k, upd w (Lk w k) y = 0 := by
    intro y
    constructor
    · intro h w g
      obtain ⟨φ, hφ, hy⟩ := hop w g.1 _ (hTg w g)
      simp only [RightTranslationEigenspace, Submodule.mem_iInf] at h
      have := h _ g.2 φ (isRt_of_isHk_of_normalizes (fun x hx => conj_mem hcc hL.1 hUw hm g.2 hx) hφ)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hy] at this
      apply hG
      rw [map_zero, factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        map_sub, map_smul]
      exact this
    · intro h
      refine rightTranslationEigenspace_of_loc hcc hL hUw hm hS fun w hw g hg ψ hψ => ?_
      let w' : hSf.toFinset := ⟨w, hSf.mem_toFinset.2 hw⟩
      obtain ⟨φ, hφ, hy⟩ := hop w' g _ (hTg w' ⟨g, hg⟩)
      rw [isRightTranslation_unique hψ (isRt_of_isHk_of_normalizes (fun x hx => conj_mem hcc hL.1 hUw hm hg hx) hφ), hy]
      have := h w' ⟨g, hg⟩
      rw [factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
      rw [this, map_smul]
  have hS' : ∀ {Z : Set (RamanujanSelberg.Pl D.F)} {w : RamanujanSelberg.Pl D.K}, Z ⊆ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n → D.LiesAbovePlaceSet₂ Z w → w ∈ hSf.toFinset :=
    fun hZ ⟨v, hv, hov⟩ => hSf.mem_toFinset.2 ((hS _).2 ⟨v, hZ hv, hov⟩)
  have hPS : D.P ⊆ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n := fun v hv => Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)
  have hRS : D.AuxiliaryPlaceSet₂ n ⊆ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n := Set.subset_union_right
  have hle : ∀ x ∈ UnitPartEigenspace o D.β, e x ∈ GeneralisedHeckeEigenspace₂ D U' σ S A D.β := fun x hx => map_GE o e he eT (fun w hw => (hS w).2 hw) hA hx
  have htr : ∀ (w : hSf.toFinset) (k : ConditionIndex D n w.1), ∀ x y, e x = G y → (y ∈ gp (upd w (L.T w.1 k)) (condSet πU hp w.1 k) ↔
      (match k with
        | .inl h => x ∈ gp (cohomologyEndomorphism D.β (cochainMapOfHom D (o.U ⟨w.1, h.down⟩))) {a : Ql B.p | ‖a‖ = 1}
        | .inr (h, .inl _) => x ∈ gp (cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w.1, h.down⟩ (B.b + 1)))) {a : Ql B.p | ‖a‖ = 1}
        | .inr (h, .inr (.inl j)) =>
          x ∈ gp (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
              (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w.1, h.down⟩ j.val)) -
            ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) {a : Ql B.p | ‖a‖ < 1}
        | .inr (h, .inr (.inr j)) =>
          x ∈ gp (((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
              ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w.1, h.down⟩ j.val)) -
            (Nat.choose B.b j.val : Ql B.p) • cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w.1, h.down⟩ (B.b + 1)))) {a : Ql B.p | ‖a‖ < 1})) := by
    intro w k x y hxy
    have key : ∀ (S' : Module.End ℂ (HcV D U' σ D.β)) (T' : Module.End (Ql B.p) (TwistedPadicCohomology W0 f cc D.β))
        (R : Module.End ℂ (Fix (σw w.1) (Uw w.1))) (cst : ℂ) (P : Set (Ql B.p)) (Q : Set ℂ),
        (∀ z, S' (e z) = cst • e (T' z)) → cst ≠ 0 → (∀ z, S' (G z) = G (upd w R z)) →
        (fun a => cst * B.iC a) '' P = Q → (y ∈ gp (upd w R) Q ↔ x ∈ gp T' P) := by
      intro S' T' R cst P Q h1 hc h2 hPQ
      rw [mem_genEigenspaceSum_iff_map_mem (S := S') he h1 hc hinj, hPQ, hxy,
        mem_genEigenspaceSum_iff_map_mem (e := G.toAddMonoidHom) (S := S') (c := (1 : ℂ)) hGs (fun z => (h2 z).trans (one_smul ℂ _).symm)
          one_ne_zero hG (P := Q)]
      simp
    have eP : ∀ (h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w.1) (j : ℕ), j ≤ B.b + 1 → ∃ φ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ),
        (∀ z, CohomologyEndomorphism₂ D U' σ φ D.β (e z) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.P ⟨w.1, h⟩ j)) z)) ∧
        ∀ z, CohomologyEndomorphism₂ D U' σ φ D.β (G z) = G (upd w (L.P ⟨w.1, h⟩ j) z) := by
      intro h j hj
      obtain ⟨φ, hφ, hy⟩ := hop w _ _ (L.hP ⟨w.1, h⟩ j).2
      refine ⟨φ, fun z => ?_, hy⟩
      simpa using eR ⟨w.1, h⟩ j true (by simpa using hj) (L.jR _) n (L.hj _) (L.emb _) (L.hemb _) _ φ
        (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
        ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (by simpa using (L.hP ⟨w.1, h⟩ j).1)) hφ z
    rcases k with h | ⟨h, u | j | j⟩
    · obtain ⟨φ, hφ, hy⟩ := hop w _ _ (L.hU ⟨w.1, h.down⟩).2
      refine key _ _ _ _ _ _ (eU ⟨w.1, h.down⟩ (hp ⟨w.1, h.down⟩) _ φ
        (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
        ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (L.hU ⟨w.1, h.down⟩).1) hφ) ?_ hy (img_norm_eq ?_)
      · exact (map_ne_zero _).2 (ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ _)))
      · exact ArtinGaloisProofs.CoefficientComparisonOperators.lowestWeightEigenvalue_ne _ _ (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπ _))
    · obtain ⟨φ, h1, h2⟩ := eP h.down (B.b + 1) le_rfl
      exact key _ _ _ 1 _ _ (fun z => (h1 z).trans (one_smul ℂ _).symm) one_ne_zero h2 img_norm_one
    · obtain ⟨φ, h1, h2⟩ := eP h.down j.val (Nat.le_of_lt_succ j.isLt)
      refine key (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          (((j.val * (j.val - 1) / 2 : ℕ) : ℤ) - ((j.val * B.b : ℕ) : ℤ))) • CohomologyEndomorphism₂ D U' σ φ D.β -
        B.iC ((-1 : Ql B.p) ^ j.val * (Nat.choose (B.b + 1) j.val : Ql B.p)) • 1) _ _ 1 _ _ (fun z => ?_) one_ne_zero (fun z => ?_) (img_norm_lt 1)
      · simp only [one_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, h1, ← he, ← map_sub]
      · simp only [LocOps.T, factorEnd_sub, factorEnd_smul, factorEnd_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          h2, map_sub, map_smul]
    · obtain ⟨φ, h1, h2⟩ := eP h.down (B.b + 1) le_rfl
      obtain ⟨ψ, hψ, hy⟩ := hop w _ _ (L.hM ⟨w.1, h.down⟩ j.val).2
      have h3 : ∀ z, CohomologyEndomorphism₂ D U' σ ψ D.β (e z) = e (cohomologyEndomorphism D.β (cochainMapOfHom D (o.M ⟨w.1, h.down⟩ j.val)) z) := fun z => by
        simpa using eR ⟨w.1, h.down⟩ j.val false (by simpa using Nat.le_of_lt_succ j.isLt) (L.jR _) n (L.hj _) (L.emb _)
          (L.hemb _) _ ψ (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _))
          ((congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w.1) _)).trans (by simpa using (L.hM ⟨w.1, h.down⟩ j.val).1)) hψ z
      refine key (B.iC ((-1 : Ql B.p) ^ j.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Ql B.p)
          ((j.val * (j.val + 1) / 2 : ℕ) : ℤ)) • CohomologyEndomorphism₂ D U' σ ψ D.β -
        B.iC (Nat.choose B.b j.val : Ql B.p) • CohomologyEndomorphism₂ D U' σ φ D.β) _ _ 1 _ _ (fun z => ?_) one_ne_zero (fun z => ?_)
        (img_norm_lt 1)
      · simp only [one_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, h3, ← he, ← map_sub]
      · simp only [LocOps.T, factorEnd_sub, factorEnd_smul, LinearMap.sub_apply, LinearMap.smul_apply, h2, hy, map_sub, map_smul]
  have himg : (Z.map G : Set (HcV D U' σ D.β)) = e '' (UnitPartEigenspace o D.β : Set (TwistedPadicCohomology W0 f cc D.β)) := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker] at hy
      have h1 := (heig y).2 fun w k => (hy w).1 k
      rw [← SetLike.mem_coe, ← hrange] at h1
      obtain ⟨x, hx⟩ := h1
      refine ⟨x, (mem_selectedPart o x).2 ⟨⟨fun w => ?_, fun w => ?_⟩, ⟨fun w j => ?_, fun w j => ?_⟩, fun w j => ?_⟩, hx⟩
      · exact (htr ⟨w.1, hS' hPS w.2⟩ (.inl ⟨w.2⟩) x y hx).1 ((hy _).2 _)
      · exact (htr ⟨w.1, hS' hRS w.2⟩ (.inr (⟨w.2⟩, .inl ())) x y hx).1 ((hy _).2 _)
      · exact (htr ⟨w.1, hS' hRS w.2⟩ (.inr (⟨w.2⟩, .inr (.inl j))) x y hx).1 ((hy _).2 _)
      · exact (htr ⟨w.1, hS' hRS w.2⟩ (.inr (⟨w.2⟩, .inr (.inr j))) x y hx).1 ((hy _).2 _)
      · exact of_GE o e hinj he eT hL hS hA (by rw [hx]; exact (e2.symm y).2) w j
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, e x = G y := ⟨e2 ⟨e x, hle x hx⟩, by simp [G]⟩
      obtain ⟨⟨hU, hP⟩, ⟨hPj, hMj⟩, -⟩ := (mem_selectedPart o x).1 hx
      refine ⟨y, ?_, hy.symm⟩
      simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
      refine fun w => ⟨fun k => (heig y).1 ?_ w k, fun k => (htr w k x y hy).2 ?_⟩
      · rw [← hy, ← SetLike.mem_coe, ← hrange]
        exact Set.mem_range_self x
      · rcases k with h | ⟨h, u | j | j⟩
        exacts [hU ⟨w.1, h.down⟩, hP ⟨w.1, h.down⟩, hPj ⟨w.1, h.down⟩ j, hMj ⟨w.1, h.down⟩ j]
  rw [finrank_of_semilinear B.iC e he hinj (UnitPartEigenspace o D.β) (Z.map G) himg,
    ← (Submodule.equivMapOfInjective G hG Z).finrank_eq,
    finrank_tensor_ker_inf_genEigenspaceSum K (fun w => ConditionIndex D n w.1) Lk (fun w k => L.T w.1 k) (fun w k => condSet πU hp w.1 k)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← nebentypusEigenspace_eq (σw w.1) hcc hUw hm (Tg w) (hTg w)]

end ArtinGaloisProofs.GenEigenspaceTensorSums
