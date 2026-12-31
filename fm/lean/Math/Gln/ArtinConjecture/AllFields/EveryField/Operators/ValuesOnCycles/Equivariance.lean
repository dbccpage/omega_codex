import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.CutIndependence
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelBoxes.Translation
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.BlockMatrices
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ValuesOnCycles
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist)
open Lc (IsSch)
open ArtinAllFieldsProofs.TestSetAtoms
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.L.Op (Quad)
open EulerCycleRatio.KernelInterpolation (mk sl wildComponentIdele)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b n : ℕ}
  {A : Type} [CommRing A] {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  (𝔰 : Stage Q K F)

def ratAt (v) (g : GeneralLinearOver K N) : GL (Fin N) (𝒦 v) := GeneralLinearGroup.map (𝔰.X.π v) (rat g)

def moveAt (γ : GeneralLinearOver K N × GeneralLinearOver K N) (v) : GL (Fin N) (𝒦 v) ≃ₜ GL (Fin N) (𝒦 v) := (Homeomorph.mulLeft (ratAt 𝔰 v γ.2)).trans (.mulRight (ratAt 𝔰 v γ.1⁻¹))

theorem move_box (γ : GeneralLinearOver K N × GeneralLinearOver K N) (Y U) : move .univ γ '' 𝔰.box Y U = 𝔰.box (move (wild p K)ᶜ γ '' Y) fun v => moveAt 𝔰 γ v '' U v := by
  have bij (T) : Bijective (move T γ) := (KernelFaces.moveHomeo T γ).bijective
  refine Set.ext ((bij .univ).2.forall.2 fun y => ?_)
  rw [(bij _).1.mem_set_image, move_univ']
  refine and_congr ?_ (forall_congr' fun v => ?_)
  · rw [move_tame]; exact (bij _).1.mem_set_image.symm
  rw [Set.exists_mem_image, Matrix.map_mul, Matrix.map_mul]
  exact exists_congr fun g => and_congr_right' ((ratAt 𝔰 v γ.1⁻¹).mul_left_inj.trans (ratAt 𝔰 v γ.2).mul_right_inj).symm

theorem part_wild_princ_det_eq_idl (g : GeneralLinearOver K N) : part (wild p K) (princ g.det) = wildComponentIdele 𝔰 fun v => (ratAt 𝔰 v g).det := Units.ext <|
  EulerCycleRatio.KernelInterpolation.ad_ext 𝔰 (fun u n => by rw [EulerCycleRatio.KernelInterpolation.ev_idl_eq_one_of_not_mem_wild 𝔰 _ n, Lc.ev_part, if_neg n]) fun v => by
    rw [EulerCycleRatio.KernelInterpolation.proj_wildComponentIdele, EulerCycleRatio.KernelInterpolation.π_ev, Lc.ev_part, if_pos (EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v), ← EulerCycleRatio.KernelInterpolation.π_ev, ratAt, rat, GeneralLinearGroup.map_det, GeneralLinearGroup.map_det]; rfl

variable {𝔰} [Fact (7 ≤ p)] [NeZero N] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Witt p) Λ] [Algebra Λ A] (τ : 𝔰.Twist Λ A)

theorem ker_move (γ : GeneralLinearOver K N × GeneralLinearOver K N) (s : List (MatrixSiteVertex k K N)) {Y} (t : IsTest (dom p 𝔰.j K N) Y) :
    τ.χ (γ.1.det / γ.2.det) * ArtinAllFieldsProofs.TestSetAtoms.ker τ N (s.map (MatrixSiteVertex.act γ)) (move .univ γ '' Y) = ArtinAllFieldsProofs.TestSetAtoms.ker τ N s Y := by
  refine EulerCycleRatio.KernelInterpolation.ext_box 𝔰 (m := fun Y => _ * ArtinAllFieldsProofs.TestSetAtoms.ker τ N (s.map (MatrixSiteVertex.act γ)) (move .univ γ '' Y))
    (((ker_dist τ N _).image (KernelFaces.moveHomeo .univ γ) fun _ => MayerVietoris₅.move_mem_dom γ).const_mul (τ.χ (γ.1.det / γ.2.det))) (ker_dist τ N s) t fun Y U t u => ?_
  have u' (v) : IsTest .univ (moveAt 𝔰 γ v '' U v) := (u v).image _ (Set.mapsTo_univ _ _)
  have t' : IsTest (dom p 𝔰.j K N) (move (wild p K)ᶜ γ '' Y) := t.image (KernelFaces.moveHomeo _ γ) fun _ => MayerVietoris₅.move_mem_dom γ
  have H := fsum_action_of_isCc τ.𝔟 τ.s (chi_unit τ) 𝔰 (𝔰.J N s Y) (f := fun v => (moveAt 𝔰 γ v '' U v).indicator fun _ => 1)
    (fun v => have h := IsSch.ite (u' v) (1 : A); ⟨h.1, h.2⟩) γ (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ (formalSum_fam_boxValue τ N s Y u) fun α => congrArg _ <|
      Fintype.prod_congr _ _ fun v => congrArg ((τ.𝔟 v).mu (F v) τ.s (chi τ v) · _) (funext fun x => Set.indicator_image (moveAt 𝔰 γ v).injective))
  rw [← (𝔰.isJ N).sym γ s Y t] at H
  rw [move_box, ker_box τ N _ t' u', ker_box τ N _ t u, boxValue_eq_of_formalSum τ N u' H, ← map_div]
  change (τ.ψ (part (wild p K) (princ (γ.1 / γ.2).det)))⁻¹.val * _ = _
  rw [part_wild_princ_det_eq_idl 𝔰, wildComponentIdele, map_prod]
  exact Units.inv_mul_cancel_left ..

theorem isPre_ker : τ.IsPre (ArtinAllFieldsProofs.TestSetAtoms.ker τ N) where
  nil := ker_deg τ N _ (by simp)
  dist s _ := ker_dist τ N s
  supp s _ _ := ker_supp τ N s
  sym := by rintro _ ⟨γ, rfl⟩ s U _ t; exact ker_move τ γ s t
  deg := ker_deg τ N
  closed s _ _ := ker_closed τ N s
  box s Y U t u := by rw [ker_box τ N s t u]; exact formalSum_fam_boxValue τ N s Y u

end ArtinAllFields.EF.Op.ValuesOnCycles
