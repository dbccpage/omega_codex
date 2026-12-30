import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.GeneralisedEigenvectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule ArtinGalois.CyclicBaseChangeInputs
open ArtinGalois.CyclicBaseChangeInputs (lp lm)
variable {x : LocalCorrespondence.LF} {m c : ℕ} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} {σ : LocalCorrespondence.Irr x (m + 1)}

theorem zpow_zOp (hχ : IsChi c ϖ χ) (k : ℕ) (v : σ.V) : (centralBlockOperator σ m ϖ)^[k] v = ((CentralOperatorLinearMap hχ σ) ^ k) v := by
  rw [Module.End.pow_apply]; rfl

def InvertiblePartSubmodule (hχ : IsChi c ϖ χ) (σ : LocalCorrespondence.Irr x (m + 1)) : Submodule ℂ σ.V where
  carrier := InvertiblePartEigenspace σ m c ϖ χ
  zero_mem' := ⟨(TwistedFixedSubmodule σ c ϖ χ).zero_mem, fun k => ⟨0, (TwistedFixedSubmodule σ c ϖ χ).zero_mem, by rw [zpow_zOp hχ, map_zero]⟩⟩
  add_mem' := fun {a b} ha hb => ⟨(TwistedFixedSubmodule σ c ϖ χ).add_mem ha.1 hb.1, fun k => by
    obtain ⟨u, hu, e⟩ := ha.2 k
    obtain ⟨w, hw, e'⟩ := hb.2 k
    exact ⟨u + w, (TwistedFixedSubmodule σ c ϖ χ).add_mem hu hw, by rw [zpow_zOp hχ, map_add, ← zpow_zOp hχ, ← zpow_zOp hχ, e, e']⟩⟩
  smul_mem' := fun t a ha => ⟨(TwistedFixedSubmodule σ c ϖ χ).smul_mem t ha.1, fun k => by
    obtain ⟨u, hu, e⟩ := ha.2 k
    exact ⟨t • u, (TwistedFixedSubmodule σ c ϖ χ).smul_mem t hu, by rw [zpow_zOp hχ, map_smul, ← zpow_zOp hχ, e]⟩⟩

variable (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
include hχ hc

theorem hkJ_mem_EI {j : ℕ} (hj : j ≤ m) {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) : hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v ∈ InvertiblePartSubmodule hχ σ := by
  refine ⟨heckeOperator_leviElement_mem_eigenspace hχ hj hc hv.1, fun k => ?_⟩
  obtain ⟨u, hu, e⟩ := hv.2 k
  refine ⟨_, heckeOperator_leviElement_mem_eigenspace hχ hj hc hu, ?_⟩
  have : ∀ k : ℕ, (centralBlockOperator σ m ϖ)^[k] u ∈ ParahoricEigenvectors σ m c ϖ χ ∧
      (centralBlockOperator σ m ϖ)^[k] (hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) u) = hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) ((centralBlockOperator σ m ϖ)^[k] u) := by
    intro k
    induction k with
    | zero => exact ⟨hu, rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      exact ⟨centralBlockOperator_mem_eigenspace hχ hc ih.1, by rw [ih.2, heckeOperator_centralBlockOperator_comm hχ hc hj ih.1]⟩
  rw [(this k).2, e]

theorem zOp_mem_EI {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) : centralBlockOperator σ m ϖ v ∈ InvertiblePartSubmodule hχ σ := by
  rw [← heckeOperator_top_eq_centralBlockOperator hχ hc hv.1]; exact hkJ_mem_EI hχ hc le_rfl hv

theorem zOp_inj {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) (h : centralBlockOperator σ m ϖ v = 0) : v = 0 := by
  haveI := finiteDimensional_twistedFixedSubmodule (σ := σ) hχ hc
  let Z' : Module.End ℂ (TwistedFixedSubmodule σ c ϖ χ) := (CentralOperatorLinearMap hχ σ).restrict (fun u hu => centralBlockOperator_mem_eigenspace hχ hc hu)
  set d := Module.finrank ℂ (TwistedFixedSubmodule σ c ϖ χ)
  obtain ⟨u, hu, e⟩ := hv.2 d
  have hp : ∀ k, ((Z' ^ k) ⟨u, hu⟩ : σ.V) = (centralBlockOperator σ m ϖ)^[k] u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, Function.iterate_succ', Function.comp_apply, ← ih]; rfl
  have h1 : (Z' ^ (d + 1)) ⟨u, hu⟩ = 0 := Subtype.ext (by rw [hp, Function.iterate_succ', Function.comp_apply, e, h]; rfl)
  have h2 : (⟨u, hu⟩ : TwistedFixedSubmodule σ c ϖ χ) ∈ LinearMap.ker (Z' ^ d) := by
    rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le (m := d + 1) (by omega)]; exact h1
  rw [← e, ← hp, LinearMap.mem_ker.1 h2]; rfl

variable (hI : Set.InjOn (jacquetQuotientMap σ) (InvertiblePartEigenspace σ m c ϖ χ)) (hS : jacquetQuotientMap σ '' InvertiblePartEigenspace σ m c ϖ χ = (JacquetModuleEigenspace σ m χ : Set (Jac σ m)))
  (hF : ∀ (l : GeneralLinearSucc x m) (v : σ.V), Pos m ϖ l → jacquetQuotientMap σ (star σ m l v) = (idx (x := x) (n := m + 1) m l : ℂ) • jacquetQuotientMap σ (σ.π l v))

include hS in
theorem finiteDimensional_JE : FiniteDimensional ℂ (JacquetModuleEigenspace σ m χ) := by
  haveI := finiteDimensional_twistedFixedSubmodule (σ := σ) hχ hc
  haveI : FiniteDimensional ℂ (InvertiblePartSubmodule hχ σ) := Submodule.finiteDimensional_of_le (S₂ := TwistedFixedSubmodule σ c ϖ χ) fun v hv => hv.1
  refine Submodule.finiteDimensional_of_le (S₂ := (InvertiblePartSubmodule hχ σ).map (jacquetQuotientMap σ)) fun y hy => ?_
  rw [← SetLike.mem_coe, ← hS] at hy
  exact hy

include hS hF in
theorem HJ_mem_JE {j : ℕ} (hj : j ≤ m) {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) : HeckeJacquetOperator hχ hj σ y ∈ JacquetModuleEigenspace σ m χ := by
  rw [← SetLike.mem_coe, ← hS] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  have : jacquetQuotientMap σ (hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m) v) ∈ (JacquetModuleEigenspace σ m χ : Set (Jac σ m)) := hS ▸ Set.mem_image_of_mem _ (hkJ_mem_EI hχ hc hj hv)
  rw [jacquetQuotientMap_heckeOperator hχ hj hF] at this
  exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (Nat.cast_ne_zero.2 q_pos.ne'))).1 this

include hI hF in
theorem genEigenvector_heckeOperator_iff {j : ℕ} (hj : j ≤ m) (e : ℂ) {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) :
    GEv (hkJ σ m χ (lp j ϖ : GeneralLinearSucc x m)) ((x.q : ℂ) ^ j * e) v ↔ GEv (⇑(HeckeJacquetOperator hχ hj σ)) e (jacquetQuotientMap σ v) :=
  genEigenvector_map_iff (jacquetQuotientMap σ) (E := InvertiblePartSubmodule hχ σ) hI (fun u hu => hkJ_mem_EI hχ hc hj hu)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 q_pos.ne')) (fun u _ => jacquetQuotientMap_heckeOperator hχ hj hF u) e hv

include hI hF in
theorem genEigenvector_centralBlockOperator_iff (e : ℂ) {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) :
    GEv (centralBlockOperator σ m ϖ) ((x.q : ℂ) ^ m * e) v ↔ GEv (⇑(HeckeJacquetOperator hχ le_rfl σ)) e (jacquetQuotientMap σ v) := by
  rw [← genEigenvector_heckeOperator_iff hχ hc hI hF le_rfl e hv]
  exact genEigenvector_congr (E := InvertiblePartSubmodule hχ σ) (fun u hu => (heckeOperator_top_eq_centralBlockOperator hχ hc hu.1).symm) (fun u hu => hkJ_mem_EI hχ hc le_rfl hu) _ hv

theorem eq_zero_of_genEigenvector_centralBlockOperator_zero {v : σ.V} (hv : v ∈ InvertiblePartSubmodule hχ σ) (h : GEv (centralBlockOperator σ m ϖ) 0 v) : v = 0 := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero => exact hk
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    simp only [zero_smul, sub_zero] at hk ih
    exact zOp_inj hχ hc hv (ih (zOp_mem_EI hχ hc hv) hk)

theorem PJ_mem_JE_of_central {g : GeneralLinearSucc x m} (hg : IsLev m g) (hcm : ∀ h, IsLev m h → h * g = g * h) {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) :
    LeviJacquetAction σ g y ∈ JacquetModuleEigenspace σ m χ := by
  obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (LeviJacquetAction σ g y)
  refine Submodule.subset_span ⟨a, ha, fun l hl => ?_⟩
  have hll : IsLev m l := ((mem_integralLevi_succ_iff hχ.1).1 hl).1
  rw [secondBlockDet_eq_last_entry]
  show jacquetQuotientMap σ (σ.π l a) = _ • jacquetQuotientMap σ a
  rw [← PJ_jacquetQuotientMap hll, show jacquetQuotientMap σ a = LeviJacquetAction σ g y from ha, ← leviJacquetAction_mul hχ.1 hll hg, hcm l hll, leviJacquetAction_mul hχ.1 hg hll, PJ_eq_character_smul_of_mem_JE hχ.1 hy hl, map_smul]

theorem PJ_lm_HJ_comm {j : ℕ} (hj : j ≤ m) (y : Jac σ m) :
    LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) (HeckeJacquetOperator hχ hj σ y) = HeckeJacquetOperator hχ hj σ (LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) y) := by
  simp only [HeckeJacquetOperator, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have h1 := (PP_and_card_eq_pow_of_mem_Ob hχ hj hδ).1.1
  rw [← leviJacquetAction_mul hχ.1 lm_lev h1, ← lm_comm h1, leviJacquetAction_mul hχ.1 h1 lm_lev]

theorem HJ_PJ_lm_eq_centralCharacter_smul {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) {y : Jac σ m} (hy : y ∈ JacquetModuleEigenspace σ m χ) :
    HeckeJacquetOperator hχ le_rfl σ (LeviJacquetAction σ (lm m 1 ϖ : GeneralLinearSucc x m) y) = (ω ϖ : ℂ) • y := by
  have hl := (PP.of_lp (m := m) hχ.1 le_rfl).1
  rw [← heckeOnJacquet_eq_heckeJacquetOperator hχ le_rfl, heckeOnJacquet_eq_leviJacquetAction_of_central hχ _ hl (fun g hg => z_comm hχ hg) (by rw [lp_apply]; simp)
    (PJ_mem_JE_of_central hχ hc lm_lev (fun h hh => lm_comm hh) hy), ← leviJacquetAction_mul hχ.1 hl lm_lev]
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
  rw [PJ_jacquetQuotientMap (lev_mul hχ.1 hl lm_lev), lp_mul_lm, hω ϖ a, map_smul]
end ArtinGaloisProofs.f42
