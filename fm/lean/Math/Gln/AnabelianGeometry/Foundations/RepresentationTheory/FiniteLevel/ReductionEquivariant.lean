import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.ReducedBasis

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] {j : Fin X.J}
  {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}

theorem levelReduction_smul (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) (c : WittRingOfSource X om) (y : Fin D.r → WittRingOfSource X om) :
    HzkBlvRedD_t D κ (c • y) = (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) c : Wkk X om κ) • HzkBlvRedD_t D κ y :=
  reducedLinearCombination_smul _ c y

theorem levelReductionAction_levelThetaFixedPoints (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    (y : Fin D.r → WittRingOfSource X om) : D.e.Bt κ (HzkBlvRedD_L D κ y) = HzkBlvRedD_L D κ y := by
  unfold HzkBlvRedD_L
  rw [reducedLinearCombination_lin]
  have : (fun i => D.e.Bt κ (D.bt κ i : Mt.L κ)) = fun i => (D.bt κ i : Mt.L κ) :=
    funext fun i => cornerData_idempotent_apply_of_mem_range D hD κ _ (D.bt κ i).2
  rw [this]

theorem exists_eq_p_pow_smul_of_reduction_eq (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (hMt : Mt.IsNonemptyWordModel)
    (κ κ₁ : ℕ) (hκ : κ₁ ≤ κ) (y : Fin D.r → WittRingOfSource X om) (z : Mt.A κ)
    (h : HzkBlvRedD_t D κ y = (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((p : WittRingOfSource X om) ^ κ₁) : Wkk X om κ) • z) :
    ∃ y', y = (p : WittRingOfSource X om) ^ κ₁ • y' := by
  obtain ⟨C, hC⟩ := (hMt.1 κ).2.2
  let P : Mt.A κ →ₗ[Wkk X om κ] Mt.L κ := D.e.Bt κ ∘ₗ Submodule.projectionOnto (Mt.L κ) C hC
  have h1 : P (HzkBlvRedD_t D κ y) = HzkBlvRedD_L D κ y := by
    rw [← levelReduction_coe]
    simp only [P, LinearMap.coe_comp, Function.comp_apply]
    rw [Submodule.projectionOnto_apply_left]
    exact levelReductionAction_levelThetaFixedPoints D hD κ y
  obtain ⟨y'', hy''⟩ := levelReduction_surj D κ ⟨P z, LinearMap.mem_range_self _ _⟩
  have h3 : HzkBlvRedD_L D κ y = HzkBlvRedD_L D κ ((p : WittRingOfSource X om) ^ κ₁ • y'') := by
    unfold HzkBlvRedD_L at hy'' ⊢
    rw [reducedLinearCombination_smul, hy'']
    unfold HzkBlvRedD_L at h1
    rw [← h1, h, map_smul]
  have h4 : HzkBlvRedD_t D κ y = HzkBlvRedD_t D κ ((p : WittRingOfSource X om) ^ κ₁ • y'') := by
    rw [← levelReduction_coe, h3, levelReduction_coe]
  obtain ⟨z', hz'⟩ := levelReduction_eq D κ _ _ h4
  refine ⟨y'' + (p : WittRingOfSource X om) ^ (κ - κ₁) • z', ?_⟩
  rw [hz', smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hκ]

theorem levelReductionAction_galoisSumAction [Fintype G] (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    {n : ℕ} (i : G → Fin n → WittRingOfSource X om) (x : Fin D.r → WittRingOfSource X om) :
    (fun c => HzkBlvRedD_t D κ (repSumAction D.ρ i x c)) = modelSumAction Mt κ ac i (HzkBlvRedD_t D κ x) := by
  funext c
  simp only [repSumAction, modelSumAction, map_sum, levelReduction_smul, levelReduction_rho D hD]

theorem levelReductionAction_alg (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    (f : MonoidAlgebra (WittRingOfSource X om) G) (v : Fin D.r → WittRingOfSource X om) :
    HzkBlvRedD_t D κ (D.ρ.asAlgebraHom f v) =
      f.coeff.sum (fun g w => (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) w : Wkk X om κ) • ac κ g (HzkBlvRedD_t D κ v)) := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    levelReduction_smul, levelReduction_rho D hD]

theorem levelReductionAction_monoidAlgebraMatrixAction (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    {n : ℕ} (ph : Matrix (Fin n) (Fin n) (MonoidAlgebra (WittRingOfSource X om) G)) (m : Fin n → Fin D.r → WittRingOfSource X om) :
    (fun c => HzkBlvRedD_t D κ (monoidAlgebraMatrixAction D.ρ ph m c)) = phM Mt κ ac ph (fun d => HzkBlvRedD_t D κ (m d)) := by
  funext c
  simp only [monoidAlgebraMatrixAction, phM, map_sum, levelReductionAction_alg D hD]

end

end Hzk
end G
end PadicSections
