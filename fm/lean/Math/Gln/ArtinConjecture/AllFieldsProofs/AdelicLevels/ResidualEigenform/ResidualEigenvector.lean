import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.ResidualOperators
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.LinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ P : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ}
  {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)} {Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))}
  {g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

namespace PGroupSetting

variable (A : PGroupSetting Z p κ W₀ P w₁ ξ Δ g₀)
include A

def ResidualForms : Submodule (Res p) (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p) where
  carrier := {F | (∀ γ g, F (rationalUnitaryInclusion γ * g) = F g) ∧ ∀ u ∈ A.IntegralLevelSubgroupInH, ∀ g, F (g * u) = A.rho u⁻¹ *ᵥ F g}
  add_mem' {F G} hF hG := ⟨fun γ g => by simp [hF.1, hG.1], fun u hu g => by simp [hF.2 u hu, hG.2 u hu, Matrix.mulVec_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' a F hF := ⟨fun γ g => by simp [hF.1], fun u hu g => by simp [hF.2 u hu, Matrix.mulVec_smul]⟩

theorem fY_mem_RF : A.fY ∈ A.ResidualForms := ⟨A.fY_ratU_mul, fun _ hu g => A.fY_mul_eq_rho_inv_mulVec hu g⟩

theorem finiteDimensional_RF (hFin : HasFinitelyManyLevelClasses Z w₁ (A.hS w₁)) : FiniteDimensional (Res p) A.ResidualForms := by
  obtain ⟨X, hX⟩ := hFin
  let R : A.ResidualForms →ₗ[Res p] (X → Fin dξ → Res p) :=
    { toFun := fun F x => F.1 x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective R fun F G e => Subtype.ext (funext fun g => ?_)
  obtain ⟨γ, x, hx, u, hu, rfl⟩ := hX g
  have hul := A.mem_integralLevelSubgroupInH_of_level hu
  have := congrFun e ⟨x, hx⟩
  rw [mul_assoc, F.2.1, G.2.1, F.2.2 u hul, G.2.2 u hul]
  exact congrArg _ this

theorem Tr_mem (b : HeckeOperatorIndex₄ Z p W₀ w₁) {F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p} (hF : F ∈ A.ResidualForms) : A.Tr b F ∈ A.ResidualForms := by
  refine ⟨fun γ g => ?_, fun u hu g => ?_⟩
  · simp only [Tr, mul_assoc, hF.1]
  · refine A.Tr_equiv b A.IntegralLevelSubgroupInH A.level_LH_le_KA (fun u hu q hq hoff => ⟨hq, ?_⟩) hF.2 hu g
    show cmp Z A.hS w₁ q ∈ A.GeneratedLocalSubgroup
    rw [A.cmp₁_perm b hoff]
    exact hu.2

def ResidualOperatorLinearMap (b : HeckeOperatorIndex₄ Z p W₀ w₁) : A.ResidualForms →ₗ[Res p] A.ResidualForms where
  toFun F := ⟨A.Tr b F.1, A.Tr_mem b F.2⟩
  map_add' F G := Subtype.ext (funext fun g => by simp [Tr, Matrix.mulVec_add, Finset.sum_add_distrib])
  map_smul' a F := Subtype.ext (funext fun g => by simp [Tr, Matrix.mulVec_smul, Finset.smul_sum])

def PGroupAugmentationImage (y : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Submodule (Res p) (Fin dξ → Res p) :=
  ⨆ δ : Δ, LinearMap.range (Matrix.mulVecLin (A.rho (dlt y δ.1)) - LinearMap.id)

theorem sub_mem_pGroupAugmentationImage (y : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (δ : Δ) (x : Fin dξ → Res p) : A.rho (dlt y δ.1) *ᵥ x - x ∈ A.PGroupAugmentationImage y :=
  Submodule.mem_iSup_of_mem δ ⟨x, rfl⟩

theorem orbit (b : HeckeOperatorIndex₄ Z p W₀ w₁) {F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p}
    (hΔ : ∀ (δ : Δ) g, F (rationalUnitaryInclusion δ.1 * g) = F g) (hF : ∀ u ∈ A.IntegralLevelSubgroupInH, ∀ g, F (g * u) = A.rho u⁻¹ *ᵥ F g)
    (hNY : ∀ y, A.IsFixedByPGroup y → F y ∈ A.PGroupAugmentationImage y) {y : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hy : A.IsFixedByPGroup y) : A.Tr b F y ∈ A.PGroupAugmentationImage y := by
  haveI := A.pg.fin
  haveI := Fintype.ofFinite Δ
  obtain ⟨hcc, -, -, -, -⟩ := A.operator_place_conditions b
  have hu : ∀ δ : Δ, dlt y δ.1 ∈ EverywhereIntegralSubgroup Z := fun δ => A.level_LH_le_KA (A.dlt_mem_LH_of_YS hy δ)
  choose σ hσ using fun δ : Δ => perm A.dec (hS := A.hS) hcc b.reps (hu δ)
  choose q hq he hcm hoff using hσ
  have uniq : ∀ (δ : Δ) (c j : b.J), j.1⁻¹ * cmp Z A.hS b.w (dlt y δ.1) * c.1 ∈ SymplecticTransfer.IntegralGLSubgroup b.w (Fin (2 * n + 1)) → σ δ c = j := by
    intro δ c j h
    have h1 : (σ δ c).1⁻¹ * cmp Z A.hS b.w (dlt y δ.1) * c.1 ∈ SymplecticTransfer.IntegralGLSubgroup b.w (Fin (2 * n + 1)) := by
      rw [← hcm δ c]; exact (cmp_mem_integralGLSubgroup Z A.hS _ _).2 (hq δ c _)
    refine Subtype.ext (reps_unique b.reps (σ δ c).2 j.2 ?_)
    convert mul_mem h1 (inv_mem h) using 1
    group
  have σ1 : ∀ c, σ 1 c = c := fun c => uniq 1 c c (by simp [one_mem])
  have σm : ∀ a a' : Δ, ∀ c, σ (a * a') c = σ a (σ a' c) := by
    intro a a' c
    refine uniq _ _ _ ?_
    have h1 := mul_mem ((cmp_mem_integralGLSubgroup Z A.hS _ _).2 (hq a (σ a' c) b.w)) ((cmp_mem_integralGLSubgroup Z A.hS _ _).2 (hq a' c b.w))
    rw [hcm, hcm] at h1
    convert h1 using 1
    rw [Subgroup.coe_mul, map_mul, map_mul]
    group
  letI act : MulAction Δ b.J := { smul := fun δ c => σ δ c, one_smul := σ1, mul_smul := σm }
  let jj : b.J → FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := fun c => unitaryElementAtSplitPlace Z b.w (A.hS b.w) c.1
  let a : b.J → (Fin dξ → Res p) ⧸ A.PGroupAugmentationImage y := fun c =>
    (A.PGroupAugmentationImage y).mkQ (A.residualTerm b (jj c) *ᵥ F (y * jj c))
  have hqK : ∀ (δ : Δ) (c : b.J), q δ c ∈ A.IntegralLevelSubgroupInH := by
    intro δ c
    refine ⟨hq δ c, ?_⟩
    show cmp Z A.hS w₁ (q δ c) ∈ A.GeneratedLocalSubgroup
    rw [A.cmp₁_perm b (hoff δ c)]
    exact (A.dlt_mem_LH_of_YS hy δ).2
  have hinv : ∀ (δ : Δ) (c : b.J), a (δ • c) = a c := by
    intro δ c
    show a (σ δ c) = a c
    have e1 : y * jj (σ δ c) = rationalUnitaryInclusion δ.1 * (y * jj c * (q δ c)⁻¹) := by
      have : jj (σ δ c) = dlt y δ.1 * jj c * (q δ c)⁻¹ := by
        show unitaryElementAtSplitPlace Z b.w (A.hS b.w) (σ δ c).1 = _
        rw [he δ c]; group
      rw [this, conjRationalPoint_apply]
      group
    have e2 : A.residualTerm b (jj (σ δ c)) *ᵥ F (y * jj (σ δ c)) =
        A.rho (dlt y δ.1) *ᵥ (A.residualTerm b (jj c) *ᵥ F (y * jj c)) := by
      rw [e1, hΔ, hF _ (inv_mem (hqK δ c)), inv_inv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← A.residualTerm_mul_right b (A.term_int b (σ δ c).2) (A.mem_KP_of_mem_LH (hqK δ c)), ← he δ c,
        A.residualTerm_mul_left b (A.term_int b c.2) (level_KA_le_KP (hu δ))]
    show (A.PGroupAugmentationImage y).mkQ _ = (A.PGroupAugmentationImage y).mkQ _
    rw [e2, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact A.sub_mem_pGroupAugmentationImage y δ _
  have hfix : ∀ c : b.J, (∀ δ : Δ, δ • c = c) → a c = 0 := by
    intro c hc
    have hd : ∀ δ : Δ, dlt (y * jj c) δ.1 = q δ c := by
      intro δ
      have := he δ c
      rw [show σ δ c = c from hc δ] at this
      rw [dlt_mul_right_eq_conj]
      show (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c.1)⁻¹ * dlt y δ.1 * unitaryElementAtSplitPlace Z b.w (A.hS b.w) c.1 = _
      rw [mul_assoc, this]; group
    have hY : A.IsFixedByPGroup (y * jj c) := fun δ => by
      rw [hd δ]
      exact ⟨hq δ c, by rw [A.cmp₁_perm b (hoff δ c)]; exact (hy δ).2⟩
    show (A.PGroupAugmentationImage y).mkQ _ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    suffices A.PGroupAugmentationImage (y * jj c) ≤ (A.PGroupAugmentationImage y).comap (Matrix.mulVecLin (A.residualTerm b (jj c))) from this (hNY _ hY)
    refine iSup_le fun δ => ?_
    rintro _ ⟨x, rfl⟩
    show A.residualTerm b (jj c) *ᵥ (A.rho (dlt (y * jj c) δ.1) *ᵥ x - x) ∈ A.PGroupAugmentationImage y
    have hj : jj c * q δ c = dlt y δ.1 * jj c := by
      have := he δ c
      rw [show σ δ c = c from hc δ] at this
      exact this.symm
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hd δ, ← A.residualTerm_mul_right b (A.term_int b c.2) (level_KA_le_KP (hq δ c)), hj,
      A.residualTerm_mul_left b (A.term_int b c.2) (level_KA_le_KP (hu δ)), ← Matrix.mulVec_mulVec]
    exact A.sub_mem_pGroupAugmentationImage y δ _
  have hsum : ∑ c, a c = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : b.J => ∀ δ : Δ, δ • c = c),
      Finset.sum_eq_zero (fun c hc => hfix c (Finset.mem_filter.1 hc).2), zero_add]
    have clo : ∀ (δ : Δ) (c : b.J), (∃ e : Δ, e • c ≠ c) → ∃ e : Δ, e • (δ • c) ≠ δ • c := by
      intro δ c hc
      by_contra! hall
      have hδ : δ • c = c := by
        have := hall δ⁻¹
        rwa [inv_smul_smul, eq_comm] at this
      obtain ⟨e, he⟩ := hc
      exact he (by simpa [hδ] using hall e)
    letI : MulAction Δ {c : b.J // ∃ e : Δ, e • c ≠ c} :=
      { smul := fun δ c => ⟨δ • c.1, clo δ c.1 c.2⟩
        one_smul := fun c => Subtype.ext (one_smul Δ c.1)
        mul_smul := fun d d' c => Subtype.ext (mul_smul d d' c.1) }
    rw [Finset.sum_subtype (Finset.univ.filter fun c : b.J => ¬∀ δ : Δ, δ • c = c) (p := fun c => ∃ e : Δ, e • c ≠ c)
      (fun c => by simp)]
    exact sum_moved (K := Res p) A.pg.pGroup₂ (fun c : {c : b.J // ∃ e : Δ, e • c ≠ c} => a c.1)
      (fun δ c => hinv δ c.1) (fun c => c.2.imp fun δ h e => h (congrArg Subtype.val e))
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, Tr, ← Finset.sum_coe_sort b.J, map_sum]
  exact hsum

theorem res_eig (hFin : HasFinitelyManyLevelClasses Z w₁ (A.hS w₁))
    (hComm : ∀ a b : HeckeOperatorIndex₄ Z p W₀ w₁, ∀ F ∈ A.ResidualForms, A.Tr a (A.Tr b F) = A.Tr b (A.Tr a F)) :
    ∃ F ∈ A.ResidualForms, F ≠ 0 ∧ ∀ b, A.Tr b F = rd (A.cv b) • F := by
  haveI := A.finiteDimensional_RF hFin
  let S : HeckeOperatorIndex₄ Z p W₀ w₁ → A.ResidualForms →ₗ[Res p] A.ResidualForms := fun b => A.ResidualOperatorLinearMap b - rd (A.cv b) • LinearMap.id
  let Φ : A.ResidualForms →ₗ[Res p] Res p :=
    { toFun := fun F => rdV A.M.φ ⬝ᵥ F.1 g₀
      map_add' := fun F G => dotProduct_add _ _ _
      map_smul' := fun a F => by simp [dotProduct_smul] }
  let X : Submodule (Res p) A.ResidualForms :=
    { carrier := {F | ∃ a : Res p, ∀ y, A.IsFixedByPGroup y → F.1 y - a • A.psi y ∈ A.PGroupAugmentationImage y}
      add_mem' := by
        rintro F G ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, fun y hy => ?_⟩
        convert add_mem (ha y hy) (hb y hy) using 1
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]; abel
      zero_mem' := ⟨0, fun y _ => by simp⟩
      smul_mem' := by
        rintro c F ⟨a, ha⟩
        refine ⟨c * a, fun y hy => ?_⟩
        convert (A.PGroupAugmentationImage y).smul_mem c (ha y hy) using 1
        simp [smul_sub, smul_smul] }
  have key : ∀ (b : HeckeOperatorIndex₄ Z p W₀ w₁) (F : A.ResidualForms) (a : Res p), (∀ y, A.IsFixedByPGroup y → F.1 y - a • A.psi y ∈ A.PGroupAugmentationImage y) →
      ∀ y, A.IsFixedByPGroup y → (S b F).1 y ∈ A.PGroupAugmentationImage y := by
    intro b F a ha y hy
    set G : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p := fun g => F.1 g - a • A.psi g with hG
    have h1 := A.orbit b (F := G)
      (fun δ g => by simp only [hG, F.2.1, A.psi_cen (A.cen_mem δ.2)])
      (fun u hu g => by simp only [hG, F.2.2 u hu, A.psi_equiv (A.mem_KP_of_mem_LH hu), Matrix.mulVec_sub, Matrix.mulVec_smul])
      ha hy
    have e : (S b F).1 y = A.Tr b G y - rd (A.cv b) • G y := by
      have eT : A.Tr b G y = A.Tr b F.1 y - a • A.Tr b A.psi y := by
        simp [hG, Tr, Matrix.mulVec_sub, Matrix.mulVec_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      show A.Tr b F.1 y - rd (A.cv b) • F.1 y = _
      rw [eT, A.Tr_psi b y]
      simp only [hG, smul_sub, smul_smul, mul_comm a]
      abel
    rw [e]
    exact sub_mem h1 ((A.PGroupAugmentationImage y).smul_mem _ (ha y hy))
  have hcomm : ∀ a b x, S a (S b x) = S b (S a x) := fun a b x => by
    have hc : A.ResidualOperatorLinearMap a (A.ResidualOperatorLinearMap b x) = A.ResidualOperatorLinearMap b (A.ResidualOperatorLinearMap a x) := Subtype.ext (hComm a b x.1 x.2)
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, smul_sub, hc,
      smul_smul, mul_comm (rd (A.cv a))]
    abel
  have hΦY : ∀ x ∈ A.PGroupAugmentationImage g₀, rdV A.M.φ ⬝ᵥ x = 0 := by
    let L : (Fin dξ → Res p) →ₗ[Res p] Res p :=
      { toFun := fun x => rdV A.M.φ ⬝ᵥ x
        map_add' := fun x y => dotProduct_add _ _ _
        map_smul' := fun c x => by simp [dotProduct_smul] }
    suffices A.PGroupAugmentationImage g₀ ≤ LinearMap.ker L from fun x hx => this hx
    refine iSup_le fun δ => ?_
    rintro _ ⟨x, rfl⟩
    show rdV A.M.φ ⬝ᵥ (A.rho (dlt g₀ δ.1) *ᵥ x - x) = 0
    rw [dotProduct_sub, Matrix.dotProduct_mulVec,
      A.rho_covec (A.of_cen (A.cen_mem δ.2)) (level_KA_le_KP (A.dlt_basePoint_mem_KA δ.2)), sub_self]
  have hS0 : ∀ b, ∀ x ∈ X, ∀ y, A.IsFixedByPGroup y → (S b x).1 y ∈ A.PGroupAugmentationImage y := by
    rintro b x ⟨a, ha⟩
    exact key b x a ha
  obtain ⟨h, -, hne, hker⟩ := common_kernel S hcomm Φ X
    (fun b x hx => ⟨0, fun y hy => by simpa using hS0 b x hx y hy⟩)
    (fun b x hx => hΦY _ (hS0 b x hx g₀ A.YS_basePoint))
    ⟨⟨A.fY, A.fY_mem_RF⟩, ⟨1, fun y hy => by simp [A.fY_eq_psi_of_YS hy]⟩, by
      show rdV A.M.φ ⬝ᵥ A.fY g₀ ≠ 0
      rw [A.fY_eq_psi_of_YS A.YS_basePoint, A.psi_g₀]
      have h1 : rdV A.M.φ ⬝ᵥ rdV A.M.v = rd (A.M.φ ⬝ᵥ A.M.v) := by
        simp only [dotProduct, rdV]
        rw [reduction_sum₂ _ _ fun i _ => by rw [norm_mul]; exact mul_le_one₀ (A.M.φ_le i) (norm_nonneg _) (A.M.v_le i)]
        exact Finset.sum_congr rfl fun i _ => (reduction_mul₅ (A.M.φ_le i) (A.M.v_le i)).symm
      rw [h1, A.M.φv, reduction_one₄]
      exact one_ne_zero⟩
  exact ⟨h.1, h.2, fun e => hne (Subtype.ext e), fun b => by
    have := congrArg Subtype.val (hker b)
    exact sub_eq_zero.1 this⟩

end PGroupSetting
end ArtinAllFieldsProofs.ResidualEigenfunction
