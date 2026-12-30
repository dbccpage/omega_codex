import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.JacquetConstantTerm
import Gln.GaussianModel.ArthurParameters.BaseChange.PeakPolynomial

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Cusp (par rad weyl)
open _root_.ArthurParameters.Spectrum.Induce hiding act dot sum
open scoped ENNReal
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓜" => setting (Chevalley.levi G σ) v
local notation "𝓘" => Setting.I (setting G v)
local notation "𝓙" => Setting.I (setting (Chevalley.levi G σ) v)
local notation "𝐭" => step G (full v)
local notation "𝓡" => localRep G v
local notation "𝓢" => localRep (Chevalley.levi G σ) v

def part : Poly ι →ₗ[ℂ] Poly ι' := evalAt (Function.extend (Function.extend σ · 0) X 0)

@[simp] theorem evalAt_X {B : Type} [AddCommGroup B] [Module ℂ B] (U : (ι → ℤ) → B) (μ) : evalAt U (X μ) = U μ := evalAt_mono U μ

theorem part_extend (ν) : part σ (X (Function.extend σ ν 0)) = X ν := (evalAt_X ..).trans ((Function.extend_injective σ.injective 0).extend_apply ..)

theorem part_eq_zero {μ} (no : ¬∃ ν, Function.extend σ ν 0 = μ) : part σ (X μ) = 0 := (evalAt_X ..).trans (Function.extend_apply' _ _ _ no)

set_option maxHeartbeats 600000 in
theorem exists_factor : ∃ c : ℂ, c ≠ 0 ∧ ∀ F, Flat G σ v F → (∀ x : G.points K, F x ≠ 0 → ∃ ρ ∈ horo K G σ, ∃ j ∈ 𝓘, x = ρ * j) →
    ∀ p, res G σ v (app 𝓛 (theta 𝓛 p * st 𝓛) F) = c • app 𝓜 (theta 𝓜 (part σ p) * st 𝓜) (res G σ v F) := by
  have this (w : C.Weyl) : ∃ c : ℝ, 0 ≤ c ∧ (w = 1 → 0 < c) ∧ ∀ F, Flat G σ v F → (∀ x : G.points K, F x ≠ 0 → ∃ ρ ∈ horo K G σ, ∃ j ∈ 𝓘, x = ρ * j) →
      (sign w : ℂ) • app 𝓜 (st 𝓜) (res G σ v (app 𝓛 (cell₃ 𝓛 (linear w)) F)) = (c : ℂ) • app 𝓜 (st 𝓜) (res G σ v F) := by
    induction e : (linear w).length using Nat.strong_induction_on generalizing w with | _ k ih
    obtain rfl | ne := eq_or_ne w 1
    · exact ⟨1, by simp⟩
    obtain ⟨i, no⟩ := not_forall.1 fun h => ne (inv_eq_one.1 (Weyl.eq_one_of_pos w⁻¹ h))
    obtain ⟨j, rfl⟩ | out := face_cases σ i
    · obtain ⟨w, rfl⟩ : ∃ y, C.s (σ j) * y = w := mul_left_surjective _ w
      have len : (linear (C.s (σ j) * w)).length = (linear w).length + 1 := by
        rw [← AffWeyl.length_inv, ← map_inv, _root_.mul_inv_rev, Root.refl_inv, length_linear (by simpa [mul_smul] using no)]; simp
      obtain ⟨c, pos, -, h⟩ := ih _ (by omega) w rfl
      refine ⟨c / (𝓜).q, by positivity, (absurd · ne), fun F flat supp => ?_⟩
      rw [map_mul] at len ⊢
      rw [← heckeBasis_mul_of_length_add _ (by rw [len, linear_s, AffWeyl.length_node, add_comm]), map_mul, Module.End.mul_apply, ← ess, (flat.map _).res_ess, ← Module.End.mul_apply, ← map_mul, st_ess,
        Complex.ofReal_div, div_eq_inv_mul, mul_smul, ← h F flat supp, map_smul, LinearMap.smul_apply, sign_mul, sign_s]
      match_scalars; ring
    refine ⟨0, le_rfl, (absurd · ne), fun F _ supp => ?_⟩
    rw [show res G σ v (app 𝓛 _ F) = 0 from funext (QuotientGroup.forall_mk.2 fun g => ?_)]
    · simp
    rw [res_mk, heckeBasis_linear_eq_weyl, app_heckeT, heckeOperator_apply₂ le_rfl]
    refine mean_const fun k m => by_contra fun ne => ?_
    obtain ⟨ρ, p, j, q, e⟩ := supp (_ * (k * _)) ne
    refine no (pos_of_mem_par G σ v m (inv_mem q) ?_ out)
    simpa [eq_inv_mul_of_mul_eq e, mul_assoc] using Cusp.horo_le G σ (mul_mem (inv_mem (ofLevi G σ g).2) p)
  choose c nonneg pos h using this
  refine ⟨(poincare C ((𝓛).q : ℂ)⁻¹)⁻¹ * (∑ w, c w : ℝ), mul_ne_zero (inv_ne_zero (poincare_ne C (𝓛).ne))
    (Complex.ofReal_ne_zero.2 (Finset.sum_pos' (fun w _ => nonneg w) ⟨1, by simp, pos 1 rfl⟩).ne'), fun F flat supp p => ?_⟩
  have fix : app 𝓜 (st 𝓜) (res G σ v (app 𝓛 (st 𝓛) F)) = res G σ v (app 𝓛 (st 𝓛) F) := by
    simpa using map_st 𝓜 (LinearMap.applyₗ (res G σ v (app 𝓛 (st 𝓛) F)) ∘ₗ (app 𝓜).toLinearMap) fun A j => by
      have := congr(app 𝓛 $(ess_st 𝓛 (σ j)) F)
      simp only [map_mul, Module.End.mul_apply] at this
      simp [← (flat.map _).res_ess, this]; rfl
  simp only [map_mul, Module.End.mul_apply]
  rw [← map_smul, show (_ * _) • app 𝓜 (st 𝓜) (res G σ v F) = res G σ v (app 𝓛 (st 𝓛) F) by
    rw [← fix, st.eq_1 𝓛]; simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, h _ F flat supp, mul_smul, Complex.ofReal_sum, Finset.sum_smul]]
  refine poly_induction p (fun μ => ?_) (by simp +contextual) (by simp +contextual)
  obtain ⟨ν, rfl⟩ | no := em (∃ ν, Function.extend σ ν 0 = μ)
  · rw [part_extend, (flat.map _).res_extend]
  rw [part_eq_zero σ no, map_zero, map_zero]
  refine (flat.map _).res_eq_zero fun ρ m => ?_
  simp only [st, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, heckeBasis_linear_eq_weyl, app_heckeT, heckeOperator_apply₂ le_rfl]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => smul_eq_zero_of_right _ (mean_const fun k hk => by_contra fun ne => ?_))
  obtain ⟨ρ', p, j, q, e⟩ := supp (_ * (k * _)) ne
  refine no (exists_extend G σ v (mul_mem (inv_mem m) p) (mul_mem ((𝓛).le q) (inv_mem (mul_mem ((𝓛).le hk)
    ((G.mem_integral_hyper v (x := weyl G w)).2 (G.lift_mem_hyper _ w))))) ?_)
  rw [← mul_assoc, mul_assoc _ ρ', ← e]; group

end ArthurParameters.Change.KatoIdentity.Sign
