import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalLevels
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

abbrev Tens (hS : S.Finite) (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Type :=
  ⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)

def IntertwinesLocalHecke (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw) : Prop :=
  ∀ (w : hS.toFinset) (t : FiniteAdelicGL₁₁ D) (tw : GL (Fin D.N) (w.1.adicCompletion D.K))
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
    (∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) → comp D t w.1 = tw.val → IsDoubleCosetHeckeOperator₃ D U σ t φ →
    IsLocalHeckeOperator (σw w) (Uw w) tw Tw → ∀ y,
      CohomologyEndomorphism₂ D U σ φ D.β (e.symm y : HcV D U σ D.β) =
        (e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w Tw) y) : HcV D U σ D.β)

def updateFactorEnd {ι : Type} [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (w : ι) :
    Module.End ℂ (V w) →ₐ[ℂ] Module.End ℂ (⨂[ℂ] i, V i) :=
  AlgHom.ofLinearMap
    { toFun := fun a => PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w a)
      map_add' := fun a b => PiTensorProduct.map_update_add _ w a b
      map_smul' := fun r a => PiTensorProduct.map_update_smul _ w r a }
    (by
      show PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w LinearMap.id) = _
      rw [Function.update_eq_self w fun i : ι => (LinearMap.id : V i →ₗ[ℂ] V i)]
      exact PiTensorProduct.map_id)
    (fun a b => by
      show PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w (a * b)) =
        PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w a) *
          PiTensorProduct.map (Function.update (fun _ => LinearMap.id) w b)
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      congr 1
      funext i
      rcases eq_or_ne i w with rfl | h
      · simp
      · simp [Function.update_of_ne h])

theorem updateFactorEnd_comm {ι : Type} [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {w w' : ι} (h : w ≠ w') (a : Module.End ℂ (V w)) (b : Module.End ℂ (V w')) :
    Commute (updateFactorEnd w a) (updateFactorEnd w' b) := by
  show PiTensorProduct.map _ * PiTensorProduct.map _ = PiTensorProduct.map _ * PiTensorProduct.map _
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext i
  rcases eq_or_ne i w with rfl | h1
  · simp [Function.update_of_ne h]
  · simp [Function.update_of_ne h1]

def upd (w : hS.toFinset) : Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ (Tens hS σw Uw) :=
  updateFactorEnd (V := fun i : hS.toFinset => Fix (σw i) (Uw i)) w

variable (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw)

def phi (w : hS.toFinset) : Module.End ℂ (Fix (σw w) (Uw w)) →ₐ[ℂ] Module.End ℂ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) :=
  (e.symm.conjAlgEquiv ℂ).toAlgHom.comp (upd w)

theorem phi_apply (w : hS.toFinset) (a : Module.End ℂ (Fix (σw w) (Uw w))) (y : GeneralisedHeckeEigenspace₂ D U σ S A D.β) :
    phi e w a y = e.symm (upd w a (e y)) := rfl

theorem commute_factorEnd {w w' : hS.toFinset} (h : w ≠ w') (a : Module.End ℂ (Fix (σw w) (Uw w)))
    (b : Module.End ℂ (Fix (σw w') (Uw w'))) : Commute (upd w a) (upd w' b) :=
  updateFactorEnd_comm (V := fun i : hS.toFinset => Fix (σw i) (Uw i)) h a b

theorem cohomologyEnd_eq_localOperator (he : IntertwinesLocalHecke e) (w : hS.toFinset) {t : FiniteAdelicGL₁₁ D} {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (h1 : ∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) (hφ : IsDoubleCosetHeckeOperator₃ D U σ t φ)
    {Tw : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)} (hTw : IsLocalHeckeOperator (σw w) (Uw w) (atW D w.1 t) Tw)
    (y : GeneralisedHeckeEigenspace₂ D U σ S A D.β) :
    CohomologyEndomorphism₂ D U σ φ D.β (y : HcV D U σ D.β) = (phi e w Tw y : HcV D U σ D.β) := by
  have h := he w t (atW D w.1 t) φ Tw h1 rfl hφ hTw (e y)
  rwa [LinearEquiv.symm_apply_apply] at h

def Comm (w0 : hS.toFinset) (E : HcV D U σ D.β →ₗ[ℂ] HcV D U σ D.β) : Prop :=
  ∀ (a : Module.End ℂ (Fix (σw w0) (Uw w0))) (y : GeneralisedHeckeEigenspace₂ D U σ S A D.β), ∃ z : GeneralisedHeckeEigenspace₂ D U σ S A D.β,
    E (y : HcV D U σ D.β) = (z : HcV D U σ D.β) ∧ E (phi e w0 a y : HcV D U σ D.β) = (phi e w0 a z : HcV D U σ D.β)

theorem comm_cohomologyEnd_of_isHecke (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) {w w0 : hS.toFinset} (hne : w ≠ w0) {t : FiniteAdelicGL₁₁ D}
    {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (h1 : ∀ w' : RamanujanSelberg.Pl D.K, w' ≠ w.1 → comp D t w' = 1) (hφ : IsDoubleCosetHeckeOperator₃ D U σ t φ) :
    Comm e w0 (CohomologyEndomorphism₂ D U σ φ D.β) := by
  obtain ⟨Tw, hTw⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw w) (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 (atW D w.1 t)
  intro a y
  refine ⟨phi e w Tw y, cohomologyEnd_eq_localOperator e he w h1 hφ hTw y, ?_⟩
  rw [cohomologyEnd_eq_localOperator e he w h1 hφ hTw]
  congr 1
  have h := LinearMap.congr_fun (commute_factorEnd hne Tw a) (e y)
  simp only [phi_apply, LinearEquiv.apply_symm_apply]
  exact congrArg e.symm h

def IsCommutingRightTranslation (w0 : hS.toFinset) (u : FiniteAdelicGL₁₁ D) : Prop :=
  ∃ ψ, IsRightTranslation D U σ u ψ ∧ Comm e w0 (CohomologyEndomorphism₂ D U σ ψ D.β)

theorem isRightTranslation_ext {u : FiniteAdelicGL₁₁ D} {ψ ψ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (h : IsRightTranslation D U σ u ψ)
    (h' : IsRightTranslation D U σ u ψ') : ψ = ψ' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext
    (LinearMap.ext fun F => Subtype.ext (funext fun g => (h F g).trans (h' F g).symm)))

theorem isCommutingRightTranslation_mem (w0 : hS.toFinset) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ U) : IsCommutingRightTranslation e w0 u := by
  refine ⟨𝟙 _, fun F g => (F.2 u hu g).symm, fun a y => ⟨y, ?_, ?_⟩⟩ <;>
  · unfold CohomologyEndomorphism₂; rw [CategoryTheory.Functor.map_id]; rfl

theorem isCommutingRightTranslation_mul (w0 : hS.toFinset) {u v : FiniteAdelicGL₁₁ D} (hu : IsCommutingRightTranslation e w0 u) (hv : IsCommutingRightTranslation e w0 v) : IsCommutingRightTranslation e w0 (u * v) := by
  obtain ⟨ψ, hψ, hc⟩ := hu
  obtain ⟨ψ', hψ', hc'⟩ := hv
  refine ⟨ψ' ≫ ψ, fun F g => ?_, fun a y => ?_⟩
  · refine (hψ (ψ'.hom F) g).trans ((hψ' F (g * u)).trans ?_)
    rw [mul_assoc]
  · obtain ⟨z, h1, h2⟩ := hc' a y
    obtain ⟨z', h3, h4⟩ := hc a z
    have hcmp : CohomologyEndomorphism₂ D U σ (ψ' ≫ ψ) D.β = (CohomologyEndomorphism₂ D U σ ψ D.β).comp (CohomologyEndomorphism₂ D U σ ψ' D.β) := by
      unfold CohomologyEndomorphism₂; rw [CategoryTheory.Functor.map_comp]; rfl
    exact ⟨z', by rw [hcmp, LinearMap.comp_apply, h1, h3], by rw [hcmp, LinearMap.comp_apply, h2, h4]⟩

theorem isRightTranslation_of_isHecke_of_normalises {t : FiniteAdelicGL₁₁ D} (hn : ∀ u ∈ U, t⁻¹ * u * t ∈ U) {φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (hφ : IsDoubleCosetHeckeOperator₃ D U σ t φ) : IsRightTranslation D U σ t φ := by
  have horb : MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) = {(t : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext x
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h => ⟨1, by rw [one_smul, h]⟩⟩
    rintro ⟨u, rfl⟩
    show (((u : FiniteAdelicGL₁₁ D) * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
    rw [QuotientGroup.eq, _root_.mul_inv_rev]
    exact hn _ (U.inv_mem u.2)
  intro F g
  refine (hφ F g).trans ?_
  rw [horb, finsum_mem_singleton]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U t
  rw [show Quotient.out (t : FiniteAdelicGL₁₁ D ⧸ U) = t * (u : FiniteAdelicGL₁₁ D) from hu, ← mul_assoc]
  exact F.2 u u.2 (g * t)

theorem isCommutingRightTranslation_single (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) {w w0 : hS.toFinset} (hne : w ≠ w0)
    (a : GL (Fin D.N) (w.1.adicCompletion D.K)) (hn : ∀ k ∈ Uw w.1, a⁻¹ * k * a ∈ Uw w.1) :
    IsCommutingRightTranslation e w0 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N a) := by
  obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL (ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N a)
  refine ⟨φ, isRightTranslation_of_isHecke_of_normalises (fun u hu => ?_) hφ, comm_cohomologyEnd_of_isHecke e hL he hne (fun w' hw' => ?_) hφ⟩
  · rw [ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1] at hu ⊢
    intro w'
    rw [map_mul, map_mul, map_inv]
    rcases eq_or_ne w' w.1 with rfl | h
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hn _ (hu _)
    · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, inv_one, one_mul, mul_one]; exact hu _
  · rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw', Units.val_one]

theorem isCommutingRightTranslation_all (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) (w0 : hS.toFinset)
    (P : ∀ w : RamanujanSelberg.Pl D.K, GL (Fin D.N) (w.adicCompletion D.K) → Prop)
    (hn : ∀ w a, P w a → ∀ k ∈ Uw w, a⁻¹ * k * a ∈ Uw w) (h0 : ∀ a, P w0.1 a → a ∈ Uw w0.1)
    (hout : ∀ w ∉ S, ∀ a, P w a → a ∈ Uw w) {u : FiniteAdelicGL₁₁ D} (hu : ∀ w, P w (atW D w u)) : IsCommutingRightTranslation e w0 u := by
  have main : ∀ F : Finset hS.toFinset, ∀ u : FiniteAdelicGL₁₁ D, (∀ w, P w (atW D w u) ∨ atW D w u ∈ Uw w) →
      (∀ w : hS.toFinset, w ∉ F → atW D w.1 u ∈ Uw w.1) → IsCommutingRightTranslation e w0 u := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro u hu hF
      refine isCommutingRightTranslation_mem e w0 ((ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1 u).2 fun w => ?_)
      by_cases hw : w ∈ S
      · exact hF ⟨w, hS.mem_toFinset.2 hw⟩ (Finset.notMem_empty _)
      · exact (hu w).elim (hout w hw _) id
    | @insert x F hx ih =>
      intro u hu hF
      by_cases hmem : atW D x.1 u ∈ Uw x.1
      · refine ih u hu fun w hw => ?_
        rcases eq_or_ne w x with rfl | h
        · exact hmem
        · exact hF w (by simp [h, hw])
      · have hP : P x.1 (atW D x.1 u) := (hu x.1).resolve_right hmem
        have hne : x ≠ w0 := fun h => hmem (by subst h; exact h0 _ hP)
        let l : FiniteAdelicGL₁₁ D := ArtinGaloisProofs.DoubleCosetLeftReps.loc x.1 D.N (atW D x.1 u)
        have e1 : u = l * (l⁻¹ * u) := (mul_inv_cancel_left l u).symm
        rw [e1]
        refine isCommutingRightTranslation_mul e w0 (isCommutingRightTranslation_single e hL he hne _ (hn _ _ hP)) (ih _ (fun w => ?_) fun w hw => ?_)
        · rw [map_mul, map_inv]
          rcases eq_or_ne w x.1 with rfl | h
          · right; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, inv_mul_cancel]; exact one_mem _
          · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, inv_one, one_mul]; exact hu w
        · rw [map_mul, map_inv]
          rcases eq_or_ne w x with rfl | h
          · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, inv_mul_cancel]; exact one_mem _
          · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne (fun h' => h (Subtype.ext h')), inv_one, one_mul]
            exact hF w (by simp [h, hw])
  exact main Finset.univ u (fun w => Or.inl (hu w)) fun w hw => absurd (Finset.mem_univ w) hw

end ArtinGaloisProofs.ProductLevelLocalAction
