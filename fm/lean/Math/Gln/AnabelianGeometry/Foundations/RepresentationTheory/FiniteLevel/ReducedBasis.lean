import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.Reduction
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem eq_idempotent_of_cornerMap_matrix_eq_one {W : Type} [CommRing W] {pW : W} {Sg : Type} (Md : Model W pW Sg) (κ : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (e g : Md.L κ →ₗ[PowerQuotientRing W pW κ] Md.L κ)
    (hg : e * g * e = g) (b : Module.Basis ι (PowerQuotientRing W pW κ) (LinearMap.range e))
    (h1 : LinearMap.toMatrix b b (IdempotentCornerMaps.cornerMap Md κ e g e) = 1) : g = e := by
  have hid : IdempotentCornerMaps.cornerMap Md κ e g e = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [h1, LinearMap.toMatrix_id]
  ext y
  have hy : e y ∈ LinearMap.range e := LinearMap.mem_range_self e y
  have h2 := congrArg (fun f => ((f ⟨e y, hy⟩ : LinearMap.range e) : Md.L κ)) hid
  simp only [IdempotentCornerMaps.cornerMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.codRestrict_apply, Module.End.mul_apply, LinearMap.id_apply] at h2
  rw [← hg]
  simp only [Module.End.mul_apply]
  rw [h2]

theorem matrix_map_quotient_eq_one_of_congruent {W : Type} [CommRing W] {pW : W} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M M' : Matrix ι ι W) (K κ : ℕ) (hκ : κ ≤ K) (hM : M - 1 = pW ^ K • M') :
    M.map (Ideal.Quotient.mk (Ideal.span {pW ^ κ})) = 1 := by
  ext i j
  have h := congrFun (congrFun hM i) j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
  have : M i j = (1 : Matrix ι ι W) i j + pW ^ κ * (pW ^ (K - κ) * M' i j) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hκ, ← h]; ring
  rw [Matrix.map_apply, this, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self _), zero_mul, add_zero]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] {j : Fin X.J}

def IdempotentRangeBasisVector (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) : Fin D.r → Mt.A κ :=
  fun i => ((D.bt κ i : Mt.L κ) : Mt.A κ)

def HzkBlvRedD_t (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) : (Fin D.r → WittRingOfSource X om) →+ Mt.A κ :=
  ReducedLinearCombination (pW := (p : WittRingOfSource X om)) (κ := κ) (IdempotentRangeBasisVector D κ)

def HzkBlvRedD_L (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) : (Fin D.r → WittRingOfSource X om) →+ Mt.L κ :=
  ReducedLinearCombination (pW := (p : WittRingOfSource X om)) (κ := κ) (fun i => (D.bt κ i : Mt.L κ))

theorem levelReduction_coe (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) (y : Fin D.r → WittRingOfSource X om) :
    ((HzkBlvRedD_L D κ y : Mt.L κ) : Mt.A κ) = HzkBlvRedD_t D κ y :=
  reducedLinearCombination_lin (Mt.L κ).subtype _ y

theorem levelReduction_rho {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ) (g : G) (y : Fin D.r → WittRingOfSource X om) :
    HzkBlvRedD_t D κ (D.ρ g y) = ac κ g (HzkBlvRedD_t D κ y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19⟩ := hD
  rw [← LinearMap.toMatrix'_mulVec (D.ρ g) y]
  exact (reducedLinearCombination_mat (ac κ g).toLinearMap _ _ _ (fun i => h19 g κ i) y).symm

theorem cornerData_idempotent_apply_of_mem_range {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ) (x : Mt.L κ)
    (hx : x ∈ LinearMap.range (D.e.Bt κ)) : D.e.Bt κ x = x := by
  obtain ⟨-, h2, -⟩ := hD
  have he : D.e.Bt κ * D.e.Bt κ = D.e.Bt κ := congrArg (fun B => B.Bt κ) h2
  obtain ⟨y, rfl⟩ := hx
  exact LinearMap.congr_fun he y

theorem levelReduction_Rt {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ) (a : D.Mo) (y : Fin D.r → WittRingOfSource X om) :
    (D.real a).Bt κ (HzkBlvRedD_L D κ y) = HzkBlvRedD_L D κ ((D.Rt a).mulVec y) := by
  have hfix := cornerData_idempotent_apply_of_mem_range D hD κ
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, h13, -⟩ := hD
  have hBt : D.e.Bt κ * (D.real a).Bt κ * D.e.Bt κ = (D.real a).Bt κ :=
    congrArg (fun B => B.Bt κ) (h9 a).1
  have hF := congrArg (fun M => Matrix.toLin (D.bt κ) (D.bt κ) M) (h13 a κ)
  simp only [Matrix.toLin_toMatrix] at hF
  refine reducedLinearCombination_mat _ _ _ _ (fun i => ?_) y
  have h1 := congrArg (fun f => ((f (D.bt κ i) : LinearMap.range (D.e.Bt κ)) : Mt.L κ)) hF
  simp only [Matrix.toLin_self, Submodule.coe_sum, Submodule.coe_smul, Matrix.map_apply] at h1
  rw [← h1, ← hBt]
  simp only [IdempotentCornerMaps.cornerMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.codRestrict_apply, Module.End.mul_apply]
  rw [hfix _ (D.bt κ i).2]
  exact (hfix _ (LinearMap.mem_range_self _ _)).symm

theorem levelReduction_eq (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) (y y' : Fin D.r → WittRingOfSource X om)
    (h : HzkBlvRedD_t D κ y = HzkBlvRedD_t D κ y') : ∃ z, y = y' + (p : WittRingOfSource X om) ^ κ • z := by
  refine reducedLinearCombination_eq _ ?_ y y' h
  exact (D.bt κ).linearIndependent.map' ((Mt.L κ).subtype ∘ₗ (LinearMap.range (D.e.Bt κ)).subtype)
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp Subtype.val_injective))

theorem levelReduction_surj (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (κ : ℕ) (x : LinearMap.range (D.e.Bt κ)) :
    ∃ y, HzkBlvRedD_L D κ y = (x : Mt.L κ) := by
  obtain ⟨y, hy⟩ := reducedLinearCombination_surj (D.bt κ) x
  exact ⟨y, by rw [← hy]; exact (reducedLinearCombination_lin (LinearMap.range (D.e.Bt κ)).subtype _ y).symm⟩

theorem cover_component_eq_idempotent_of_congr_one {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (K κ : ℕ) (hκ : κ ≤ K) (a : D.Mo)
    (M' : Matrix (Fin D.r) (Fin D.r) (WittRingOfSource X om)) (hM : D.Rt a - 1 = (p : WittRingOfSource X om) ^ K • M') :
    (D.real a).Bt κ = D.e.Bt κ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, h13, -⟩ := hD
  refine eq_idempotent_of_cornerMap_matrix_eq_one Mt κ _ _ (congrArg (fun B => B.Bt κ) (h9 a).1) (D.bt κ) ?_
  rw [h13 a κ]
  exact matrix_map_quotient_eq_one_of_congruent _ M' K κ hκ hM

theorem target_component_eq_idempotent_of_congr_one {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
    {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}
    (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (K κ : ℕ) (hκ : κ ≤ K) (h : D.HH)
    (M' : Matrix (Fin 2) (Fin 2) W0) (hM : (D.pi h : Matrix (Fin 2) (Fin 2) W0) - 1 = (p : W0) ^ K • M') :
    (D.real (D.ia h)).TargetEndomorphism j κ = D.e.TargetEndomorphism j κ := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -, -, -, -, -, h15, -⟩ := hD
  refine eq_idempotent_of_cornerMap_matrix_eq_one Mv κ _ _ (congrArg (fun B => B.TargetEndomorphism j κ) (h9 (D.ia h)).1) (D.bv κ) ?_
  rw [h15 h κ]
  exact matrix_map_quotient_eq_one_of_congruent _ M' K κ hκ hM

end

end Hzk
end G
end PadicSections
