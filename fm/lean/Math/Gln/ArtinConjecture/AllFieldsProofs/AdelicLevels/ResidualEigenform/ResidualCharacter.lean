import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Basic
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

structure PGroupSetting (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) [Fact p.Prime] (κ : ℕ) (W₀ P : Finset (Pl k)) (w₁ : Pl k) {dξ : ℕ}
    (ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)) (Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)))
    (g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) extends EigenformSetting Z p κ W₀ P w₁ ξ where
  pg : RationalAbelianPGroupData Z p Δ g₀
  free : RationalPointsActFreely Z w₁ (hS w₁)

variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ P : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ}
  {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)} {Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))}
  {g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

def dlt (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) where
  toFun δ := g⁻¹ * rationalUnitaryInclusion δ * g
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; group

theorem conjRationalPoint_apply (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (δ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : dlt g δ = g⁻¹ * rationalUnitaryInclusion δ * g := rfl

theorem dlt_mul_right_eq_conj (g u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (δ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : dlt (g * u) δ = u⁻¹ * dlt g δ * u := by
  simp only [conjRationalPoint_apply]; group

theorem conjRationalPoint_mul_of_commute {γ δ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (h : γ * δ = δ * γ) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : dlt (rationalUnitaryInclusion γ * g) δ = dlt g δ := by
  have e : rationalUnitaryInclusion γ * rationalUnitaryInclusion δ = (rationalUnitaryInclusion δ * rationalUnitaryInclusion γ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := by rw [← map_mul, ← map_mul, h]
  simp only [conjRationalPoint_apply]
  rw [mul_inv_rev]
  calc g⁻¹ * (rationalUnitaryInclusion γ)⁻¹ * rationalUnitaryInclusion δ * (rationalUnitaryInclusion γ * g) = g⁻¹ * ((rationalUnitaryInclusion γ)⁻¹ * (rationalUnitaryInclusion δ * rationalUnitaryInclusion γ)) * g := by group
    _ = g⁻¹ * rationalUnitaryInclusion δ * g := by rw [← e, inv_mul_cancel_left]

namespace PGroupSetting

variable (A : PGroupSetting Z p κ W₀ P w₁ ξ Δ g₀)
include A

def psi (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Fin dξ → Res p :=
  A.rho ((Classical.choose_spec (A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g))).choose)⁻¹ *ᵥ rdV A.M.v

theorem psi_eq {g β u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hβ : Up Z P β) (hu : u ∈ IntegralAbovePSubgroup Z p) (e : g = g₀ * β * u) :
    A.psi g = A.rho u⁻¹ *ᵥ rdV A.M.v := by
  set β₀ := Classical.choose (A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g))
  obtain ⟨hβ₀, hu₀, e₀⟩ := (Classical.choose_spec (A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g))).choose_spec
  set u₀ := (Classical.choose_spec (A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g))).choose
  show A.rho u₀⁻¹ *ᵥ _ = _
  have he : β * u = β₀ * u₀ := by rw [← e₀, e]; group
  have e1 : u * u₀⁻¹ = β⁻¹ * β₀ := by
    calc u * u₀⁻¹ = β⁻¹ * (β * u) * u₀⁻¹ := by group
      _ = β⁻¹ * β₀ := by rw [he]; group
  have hK : u * u₀⁻¹ ∈ IntegralAbovePSubgroup Z p := mul_mem hu (inv_mem (level_KA_le_KP hu₀))
  have hU : Up Z P (u * u₀⁻¹) := e1 ▸ A.up_mul (A.up_inv hβ) hβ₀
  have e2 : A.rho u⁻¹ * A.rho (u * u₀⁻¹) = A.rho u₀⁻¹ := by
    rw [← A.rho_mul (inv_mem hu) hK, inv_mul_cancel_left]
  rw [← e2, ← Matrix.mulVec_mulVec, A.rho_vec hU hK]

theorem psi_equiv {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ IntegralAbovePSubgroup Z p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    A.psi (g * u) = A.rho u⁻¹ *ᵥ A.psi g := by
  obtain ⟨β, u₀, hβ, hu₀, e⟩ := A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g)
  have e' : g = g₀ * β * u₀ := by rw [mul_assoc, ← e, mul_inv_cancel_left]
  rw [A.psi_eq hβ (level_KA_le_KP hu₀) e', A.psi_eq hβ (mul_mem (level_KA_le_KP hu₀) hu) (by rw [e']; group), mul_inv_rev,
    A.rho_mul (inv_mem hu) (inv_mem (level_KA_le_KP hu₀)), Matrix.mulVec_mulVec]

theorem psi_g₀ : A.psi g₀ = rdV A.M.v := by
  rw [A.psi_eq (β := 1) (u := 1) (A.up_iff.2 fun w _ => by simp [Matrix.blockTriangular_one]) (one_mem _) (by group),
    inv_one, A.rho_one, Matrix.one_mulVec]

theorem of_cen {γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hγ : ∀ δ ∈ Δ, γ * δ = δ * γ) : IsDiagonalAboveP Z p (dlt g₀ γ) := fun w hw hw' i j hij =>
  A.pg.diag γ hγ w hw' hw i j hij

theorem cen_mem {δ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hδ : δ ∈ Δ) : ∀ δ' ∈ Δ, δ * δ' = δ' * δ := A.pg.comm δ hδ

theorem psi_cen {γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hγ : ∀ δ ∈ Δ, γ * δ = δ * γ) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    A.psi (rationalUnitaryInclusion γ * g) = A.psi g := by
  obtain ⟨β, u₀, hβ, hu₀, e⟩ := A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g)
  have e' : g = g₀ * β * u₀ := by rw [mul_assoc, ← e, mul_inv_cancel_left]
  rw [A.psi_eq hβ (level_KA_le_KP hu₀) e',
    A.psi_eq (A.up_mul (A.upperTriangular_of_isDiagonalAboveP (A.of_cen hγ)) hβ) (level_KA_le_KP hu₀) (by rw [e', conjRationalPoint_apply]; group)]

theorem dlt_basePoint_mem_KA {δ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hδ : δ ∈ Δ) : dlt g₀ δ ∈ EverywhereIntegralSubgroup Z := by
  intro w
  by_cases hw : (p : 𝓞 k) ∈ w.asIdeal
  · haveI := A.pg.fin
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨δ, hδ⟩ : Δ))
    have e' : δ ^ m = 1 := congrArg Subtype.val e
    refine (cmp_mem_integralGLSubgroup Z A.hS w _).1 ?_
    have hd := A.of_cen (A.cen_mem hδ) w hw (A.hS w)
    set z := cmp Z A.hS w (dlt g₀ δ) with hz
    have hz1 : z ^ m = 1 := by rw [hz, ← map_pow, ← map_pow, e', map_one, map_one]
    have hdiag : z.val = Matrix.diagonal fun i => z.val i i := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hij]; exact congrArg _ (hd i j hij)
    have hn : ∀ i, ‖z.val i i‖ = 1 := by
      intro i
      have h := congrArg (fun x : GLv (Fin (2 * n + 1)) w => x.val i i) hz1
      simp only [Units.val_pow_eq_pow_val, Units.val_one, Matrix.one_apply_eq] at h
      rw [hdiag, Matrix.diagonal_pow, Matrix.diagonal_apply_eq] at h
      have h2 := congrArg norm h
      simp only [Pi.pow_apply, norm_pow, norm_one] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 h2
    refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · exact (hn i).le
      · rw [show z.val i j = 0 from hd i j hij, norm_zero]; exact zero_le_one
    · rw [hdiag, Matrix.det_diagonal, norm_prod, Finset.prod_eq_one fun i _ => hn i]
  · have h := A.pg.intg δ hδ w hw
    simp [conjRationalPoint_apply, A.pg.g0 w hw, h]

def zd (δ : Δ) : GLv (Fin (2 * n + 1)) w₁ := cmp Z A.hS w₁ (dlt g₀ δ.1)

theorem zd_mem (δ : Δ) : A.zd δ ∈ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) :=
  (cmp_mem_integralGLSubgroup Z A.hS w₁ _).2 (A.dlt_basePoint_mem_KA δ.2 w₁)

theorem zd_comm (a b : Δ) : A.zd a * A.zd b = A.zd b * A.zd a := by
  simp only [zd, ← map_mul, A.pg.comm a.1 a.2 b.1 b.2]

def GeneratedLocalSubgroup : Subgroup (GLv (Fin (2 * n + 1)) w₁) :=
  Subgroup.closure ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2 : Set (GLv (Fin (2 * n + 1)) w₁)) ∪ Set.range A.zd)

theorem congruenceSubgroup_two_le_localSubgroup : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2 ≤ A.GeneratedLocalSubgroup := fun _ h => Subgroup.subset_closure (Or.inl h)

theorem pGroupElement_mem_localSubgroup (δ : Δ) : A.zd δ ∈ A.GeneratedLocalSubgroup := Subgroup.subset_closure (Or.inr ⟨δ, rfl⟩)

theorem HH_le_integralGL : A.GeneratedLocalSubgroup ≤ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (hx | ⟨δ, rfl⟩)
  · exact Km_le_integralGL hx
  · exact A.zd_mem δ

theorem commutator_zd_mem_Km_of_mem_HH {a : GLv (Fin (2 * n + 1)) w₁} (ha : a ∈ A.GeneratedLocalSubgroup) :
    ∀ δ, (A.zd δ)⁻¹ * a⁻¹ * A.zd δ * a ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2 := by
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    intro δ
    rcases hx with hx | ⟨δ', rfl⟩
    · have := conj_mem_congruenceSubgroup (inv_mem (A.zd_mem δ)) (inv_mem hx)
      rw [inv_inv] at this
      exact mul_mem this hx
    · rw [show (A.zd δ)⁻¹ * (A.zd δ')⁻¹ * A.zd δ * A.zd δ' = (A.zd δ)⁻¹ * (A.zd δ')⁻¹ * (A.zd δ * A.zd δ') by group,
        A.zd_comm δ δ', show (A.zd δ)⁻¹ * (A.zd δ')⁻¹ * (A.zd δ' * A.zd δ) = 1 by group]
      exact one_mem _
  | one => intro δ; simp
  | mul x y hx hy ihx ihy =>
    intro δ
    have h := conj_mem_congruenceSubgroup (inv_mem (A.HH_le_integralGL hy)) (ihx δ)
    have := mul_mem (ihy δ) h
    convert this using 1
    group
  | inv x hx ih =>
    intro δ
    have := conj_mem_congruenceSubgroup (A.HH_le_integralGL hx) (inv_mem (ih δ))
    convert this using 1
    group

def IntegralLevelSubgroupInH : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) := PrescribedComponentSubgroup Z A.hS w₁ A.GeneratedLocalSubgroup

theorem level_LH_le_KA : A.IntegralLevelSubgroupInH ≤ EverywhereIntegralSubgroup Z := inf_le_left

theorem mem_KP_of_mem_LH {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ A.IntegralLevelSubgroupInH) : u ∈ IntegralAbovePSubgroup Z p := level_KA_le_KP (A.level_LH_le_KA hu)

theorem mem_integralLevelSubgroupInH_of_level {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : IsInUnitaryLevel Z w₁ (A.hS w₁) u) : u ∈ A.IntegralLevelSubgroupInH := by
  refine ⟨fun w => ?_, A.congruenceSubgroup_two_le_localSubgroup hu.2⟩
  have h1 : prW w₁ u.1 ∈ Z.K w₁ := (cmp_mem_integralGLSubgroup Z A.hS w₁ u).1 (Km_le_integralGL hu.2)
  by_cases e1 : w = w₁
  · subst e1; exact h1
  by_cases e2 : w = cP w₁
  · subst e2; exact integral_conjPlace_of_integral Z h1
  exact hu.1 w e1 e2

def IsFixedByPGroup (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Prop :=
  ∀ δ : Δ, dlt g δ.1 ∈ EverywhereIntegralSubgroup Z ∧ (A.zd δ)⁻¹ * cmp Z A.hS w₁ (dlt g δ.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2

theorem YS_basePoint : A.IsFixedByPGroup g₀ := fun δ => ⟨A.dlt_basePoint_mem_KA δ.2, by rw [show cmp Z A.hS w₁ (dlt g₀ δ.1) = A.zd δ from rfl, inv_mul_cancel]; exact one_mem _⟩

theorem dlt_mem_LH_of_YS {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : A.IsFixedByPGroup g) (δ : Δ) : dlt g δ.1 ∈ A.IntegralLevelSubgroupInH :=
  ⟨(hg δ).1, by
    show cmp Z A.hS w₁ _ ∈ A.GeneratedLocalSubgroup
    simpa using mul_mem (A.pGroupElement_mem_localSubgroup δ) (A.congruenceSubgroup_two_le_localSubgroup (hg δ).2)⟩

theorem YS_mul_of_mem_LH {g u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : A.IsFixedByPGroup g) (hu : u ∈ A.IntegralLevelSubgroupInH) : A.IsFixedByPGroup (g * u) := by
  intro δ
  refine ⟨by rw [dlt_mul_right_eq_conj]; exact mul_mem (mul_mem (inv_mem (A.level_LH_le_KA hu)) (hg δ).1) (A.level_LH_le_KA hu), ?_⟩
  set a := cmp Z A.hS w₁ u with ha
  have haH : a ∈ A.GeneratedLocalSubgroup := hu.2
  have h1 := conj_mem_congruenceSubgroup (inv_mem (A.HH_le_integralGL haH)) (hg δ).2
  rw [inv_inv] at h1
  have := mul_mem (A.commutator_zd_mem_Km_of_mem_HH haH δ) h1
  rw [dlt_mul_right_eq_conj, map_mul, map_mul, map_inv, ← ha]
  convert this using 1
  group

theorem YS_ratU_mul_iff_of_centralizer {γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hγ : ∀ δ ∈ Δ, γ * δ = δ * γ) {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} :
    A.IsFixedByPGroup (rationalUnitaryInclusion γ * g) ↔ A.IsFixedByPGroup g := by
  simp only [IsFixedByPGroup, fun δ : Δ => conjRationalPoint_mul_of_commute (hγ δ.1 δ.2) g]

theorem commute_of_isFixedByPGroup {γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : A.IsFixedByPGroup g) (hg' : A.IsFixedByPGroup (rationalUnitaryInclusion γ * g)) :
    ∀ δ ∈ Δ, γ * δ = δ * γ := by
  intro δ hδ
  obtain ⟨h1, h2⟩ := hg ⟨δ, hδ⟩
  obtain ⟨h1', h2'⟩ := hg' ⟨δ, hδ⟩
  set u := (dlt g δ)⁻¹ * dlt (rationalUnitaryInclusion γ * g) δ with hu
  have hU : IsInUnitaryLevel Z w₁ (A.hS w₁) u := by
    refine ⟨fun w _ _ => (mul_mem (inv_mem h1) h1' : u ∈ EverywhereIntegralSubgroup Z) w, ?_⟩
    show cmp Z A.hS w₁ u ∈ _
    have := mul_mem (inv_mem h2) h2'
    rw [hu, map_mul, map_inv]
    convert this using 1
    group
  have hu' : IsInUnitaryLevel Z w₁ (A.hS w₁) u⁻¹ := by
    refine ⟨fun w e1 e2 => ?_, ?_⟩
    · have := inv_mem (hU.1 w e1 e2); simpa using this
    · show cmp Z A.hS w₁ u⁻¹ ∈ _
      rw [map_inv]; exact inv_mem hU.2
  have e : rationalUnitaryInclusion (δ⁻¹ * γ⁻¹ * δ * γ) * g * u⁻¹ = g := by
    simp only [hu, conjRationalPoint_apply, map_mul, map_inv]
    group
  have h := (A.free _ _ _ hu' e).1
  calc γ * δ = γ * δ * (δ⁻¹ * γ⁻¹ * δ * γ) := by rw [h, mul_one]
    _ = δ * γ := by group

def fY (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Fin dξ → Res p :=
  if h : ∃ γ, A.IsFixedByPGroup (rationalUnitaryInclusion γ * g) then A.psi (rationalUnitaryInclusion h.choose * g) else 0

theorem fY_eq_psi_ratU_mul {γ : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : A.IsFixedByPGroup (rationalUnitaryInclusion γ * g)) :
    A.fY g = A.psi (rationalUnitaryInclusion γ * g) := by
  have h : ∃ γ, A.IsFixedByPGroup (rationalUnitaryInclusion γ * g) := ⟨γ, hg⟩
  rw [fY, dif_pos h]
  have e : rationalUnitaryInclusion h.choose * g = rationalUnitaryInclusion (h.choose * γ⁻¹) * (rationalUnitaryInclusion γ * g) := by rw [map_mul, map_inv]; group
  have hc := h.choose_spec
  rw [e] at hc ⊢
  exact A.psi_cen (A.commute_of_isFixedByPGroup hg hc) _

theorem fY_ratU_mul (η : UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : A.fY (rationalUnitaryInclusion η * g) = A.fY g := by
  by_cases h : ∃ γ, A.IsFixedByPGroup (rationalUnitaryInclusion γ * g)
  · obtain ⟨γ, hγ⟩ := h
    have e : rationalUnitaryInclusion (γ * η⁻¹) * (rationalUnitaryInclusion η * g) = rationalUnitaryInclusion γ * g := by rw [map_mul, map_inv]; group
    rw [A.fY_eq_psi_ratU_mul hγ, A.fY_eq_psi_ratU_mul (γ := γ * η⁻¹) (by rw [e]; exact hγ), e]
  · rw [fY, fY, dif_neg h, dif_neg]
    rintro ⟨γ, hγ⟩
    exact h ⟨γ * η, by rw [map_mul, mul_assoc]; exact hγ⟩

theorem fY_mul_eq_rho_inv_mulVec {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ A.IntegralLevelSubgroupInH) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    A.fY (g * u) = A.rho u⁻¹ *ᵥ A.fY g := by
  by_cases h : ∃ γ, A.IsFixedByPGroup (rationalUnitaryInclusion γ * g)
  · obtain ⟨γ, hγ⟩ := h
    have h2 : A.IsFixedByPGroup (rationalUnitaryInclusion γ * (g * u)) := by rw [← mul_assoc]; exact A.YS_mul_of_mem_LH hγ hu
    rw [A.fY_eq_psi_ratU_mul hγ, A.fY_eq_psi_ratU_mul h2, ← mul_assoc, A.psi_equiv (A.mem_KP_of_mem_LH hu)]
  · rw [fY, fY, dif_neg h, dif_neg, Matrix.mulVec_zero]
    rintro ⟨γ, hγ⟩
    refine h ⟨γ, ?_⟩
    have := A.YS_mul_of_mem_LH hγ (inv_mem hu)
    rwa [← mul_assoc, mul_inv_cancel_right] at this

theorem fY_eq_psi_of_YS {g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hg : A.IsFixedByPGroup g) : A.fY g = A.psi g := by
  rw [A.fY_eq_psi_ratU_mul (γ := 1) (by simpa using hg), map_one, one_mul]

end PGroupSetting
end ArtinAllFieldsProofs.ResidualEigenfunction
