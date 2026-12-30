import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteFreeResolution
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical
namespace ArtinGaloisProofs.FiniteClassDetection
open ArtinSoluble.Z.K (cob)
open ArtinGalois.ArithmeticFiniteResolution (bdL FinRes)

theorem cob_eq {I A : Type} [AddCommGroup A] [Module ℂ A] (f : List I → A) (u : List I) :
    cob f u = Finsupp.linearCombination ℂ f (bdL u) := by
  induction u generalizing f with
  | nil => simp [cob, bdL]
  | cons x s ih =>
    rw [cob, bdL, map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_mapDomain, ih]
    rfl

theorem length_succ_of_mem_support_listBoundary {I : Type} (u : List I) : ∀ v ∈ (bdL u).support, v.length + 1 = u.length := by
  induction u with
  | nil => intro v hv; simp [bdL] at hv
  | cons x s ih =>
    intro v hv
    rw [bdL] at hv
    rcases Finset.mem_union.1 (Finsupp.support_sub hv) with h1 | h2
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]; rfl
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h2)
      simp [ih w hw]

theorem detect {G : Type} [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (q : ℕ)
    (hR : FinRes G q) :
    ∃ T : Finset (List G), ∀ c : List G → ι → ℂ, c [] = 0 →
      (∀ (γ : G) t, c (t.map (γ * ·)) ᵥ* ρ γ = c t) → cob c = 0 →
      (∀ t, t.length ≠ q + 1 → c t = 0) → (∀ t ∈ T, c t = 0) →
      ∃ β₀ : List G → ι → ℂ, β₀ [] = 0 ∧ (∀ (γ : G) t, β₀ (t.map (γ * ·)) ᵥ* ρ γ = β₀ t) ∧ c = cob β₀ := by
  obtain ⟨T, P, h, h', h0, heq, hP, hid⟩ := hR
  refine ⟨T, fun c _c0 ceq ccob clen cT => ?_⟩
  have inv : ∀ (γ : G) t, c (t.map (γ * ·)) = c t ᵥ* ρ γ⁻¹ := by
    intro γ t
    rw [← ceq γ t, Matrix.vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, Matrix.vecMul_one]
  have LP : ∀ σ, Finsupp.linearCombination ℂ c (P σ) = 0 := by
    intro σ
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨γ, t, ht, rfl⟩ := hP σ u hu
    rw [inv, cT t ht, Matrix.zero_vecMul, smul_zero]
  have Lbd : ∀ z, Finsupp.linearCombination ℂ c (Finsupp.linearCombination ℂ bdL z) = 0 := by
    intro z
    rw [Finsupp.apply_linearCombination]
    have : (Finsupp.linearCombination ℂ c) ∘ (bdL (I := G)) = 0 := by
      funext u
      simp only [Function.comp_apply, Pi.zero_apply, ← cob_eq, ccob, Pi.zero_apply]
    rw [this, Finsupp.linearCombination_zero, LinearMap.zero_apply]
  let β₀ : List G → ι → ℂ := fun v => if v.length = q then Finsupp.linearCombination ℂ c (h' v) else 0
  refine ⟨β₀, ?_, ?_, ?_⟩
  · simp only [β₀, h0, map_zero, ite_self]
  · intro γ t
    simp only [β₀, List.length_map]
    split_ifs with hl
    · rw [heq, Finsupp.linearCombination_mapDomain, ← Matrix.vecMulLinear_apply, Finsupp.apply_linearCombination]
      have hc : ((ρ γ).vecMulLinear ∘ c ∘ List.map fun x => γ * x) = c := by
        funext u
        simp only [Function.comp_apply, Matrix.vecMulLinear_apply, ceq]
      rw [hc]
    · exact Matrix.zero_vecMul _
  · funext σ
    rw [cob_eq, Finsupp.linearCombination_apply, Finsupp.sum]
    by_cases hσ : σ.length = q + 1
    · have e1 : c σ = Finsupp.linearCombination ℂ c (Finsupp.single σ 1) := by
        rw [Finsupp.linearCombination_single, one_smul]
      rw [e1, hid σ hσ, map_add, map_add, LP, Lbd, zero_add, zero_add, Finsupp.apply_linearCombination,
        Finsupp.linearCombination_apply, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro v hv
      have := length_succ_of_mem_support_listBoundary σ v hv
      simp only [Function.comp_apply, β₀, if_pos (show v.length = q by omega)]
    · rw [clen σ hσ]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have := length_succ_of_mem_support_listBoundary σ v hv
      simp only [β₀, if_neg (show ¬ v.length = q by omega), smul_zero]

end ArtinGaloisProofs.FiniteClassDetection
