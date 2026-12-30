import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
section
open MvPolynomial Complex
open scoped Matrix Real
namespace UnitarySimilitudeShimura
def IsLat {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) : Prop :=
  ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀)
structure NSForm {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) : Prop where
  alt : ∀ v, E v v = 0
  J : ∀ v w, E (I • v) (I • w) = E v w
  int : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ n : ℤ, E a b = n
def RForm {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) : Prop :=
  NSForm Λ E ∧ ∀ v, v ≠ 0 → 0 < E (I • v) v
noncomputable def herm {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (v w : Fin g → ℂ) : ℂ :=
  (E (I • v) w : ℂ) + I * (E v w : ℂ)
def IsTheta {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (m : ℕ)
    (θ : (Fin g → ℂ) → ℂ) : Prop := Differentiable ℂ θ ∧
  ∀ a ∈ Λ, ∀ v, θ (v + a) = exp (m * π * (2 * herm E v a + herm E a a)) * θ v
structure ThetaEmb {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)
    (m M : ℕ) (θ : Fin (M + 1) → (Fin g → ℂ) → ℂ) : Prop where
  pos : 0 < m
  th : ∀ i, IsTheta Λ E m (θ i)
  basePointFree₃ : ∀ v, ∃ i, θ i v ≠ 0
  sep : ∀ v w (c : ℂ), (∀ i, θ i v = c * θ i w) → v - w ∈ Λ
  gen : ∀ j f, IsTheta Λ E (j * m) f → ∃ P : MvPolynomial (Fin (M + 1)) ℂ, P.IsHomogeneous j ∧
    ∀ v, f v = eval (fun i => θ i v) P
  onto : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 →
    (∀ j (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) →
      eval x P = 0) → ∃ (v : Fin g → ℂ) (c : ℂ), ∀ i, x i = c * θ i v
def ThetaPeak : Prop := ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) E, IsLat Λ → RForm Λ E →
  (∀ v w, v - w ∉ Λ → ∃ m₀, ∀ m ≥ m₀, ∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0 ∧ θ w = 0) ∧
  (∀ v, ∃ m₀, ∀ m ≥ m₀, (∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0) ∧
    ∀ u : (Fin g → ℂ) →L[ℂ] ℂ, ∃ θ, IsTheta Λ E m θ ∧ θ v = 0 ∧ fderiv ℂ θ v = u) ∧
  (∃ C : ℕ, ∀ m n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) → LinearIndependent ℂ θ →
    n ≤ C * (m + 1) ^ g)
def ThetaAlg : Prop := ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) E, IsLat Λ → RForm Λ E →
  ∃ m₁, 0 < m₁ ∧ ∀ j, 0 < j → ∃ M θ, ThetaEmb Λ E (j * m₁) M θ

def Neg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) : Set (Fin N → ℂ) := {v | (star v ⬝ᵥ (Q *ᵥ v)).re < 0}
def Lor {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) : Prop := Q.IsHermitian ∧ ∃ v ∈ Neg Q,
  ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (Q *ᵥ y) = 0 → 0 < (star y ⬝ᵥ (Q *ᵥ y)).re
def IsBallModularForm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (Γ : Subgroup (GL (Fin N) ℂ)) (k : ℕ)
    (F : (Fin N → ℂ) → ℂ) : Prop := DifferentiableOn ℂ F (Neg Q) ∧
  (∀ v ∈ Neg Q, ∀ c : ℂ, c ≠ 0 → c ^ k * F (c • v) = F v) ∧ ∀ γ ∈ Γ, ∀ v ∈ Neg Q, F (γ.val *ᵥ v) = F v
def PoincareSeriesOnBall : Prop := ∀ (N : ℕ) (Q : Matrix (Fin N) (Fin N) ℂ) (Γ : Subgroup (GL (Fin N) ℂ)), Lor Q →
  (∀ γ ∈ Γ, γ.valᴴ * Q * γ.val = Q) → (∀ R : ℝ, {γ | γ ∈ Γ ∧ ∀ i j, ‖γ.val i j‖ ≤ R}.Finite) →
  (∀ γ ∈ Γ, ∀ v ∈ Neg Q, ∀ c : ℂ, γ.val *ᵥ v = c • v → γ = 1) →
  (∀ v ∈ Neg Q, ∃ k₀, ∀ k ≥ k₀, ∃ F, IsBallModularForm Q Γ k F ∧ F v ≠ 0) ∧
  ∀ v ∈ Neg Q, ∀ w ∈ Neg Q, (∀ γ ∈ Γ, ∀ c : ℂ, γ.val *ᵥ v ≠ c • w) →
    ∃ k₀, ∀ k ≥ k₀, ∃ F, IsBallModularForm Q Γ k F ∧ F v ≠ 0 ∧ F w = 0
end UnitarySimilitudeShimura
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Complex
open scoped Real
namespace UnitarySimilitudeShimura
structure Unif {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) (L : RelativeGroupLaw ℂ f) (g : ℕ)
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) : Prop where
  comm : L.IsCommutative
  ab : AbelianSchemePropertyBundle ℂ f
  dim : ∀ s : ↥(Spec (CommRingCat.of ℂ)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g
  lat : IsLat Λ
  add : ∀ P Q, e (L.mul (𝟙 (Spec (CommRingCat.of ℂ))) P Q) = e P + e Q
  an : ∀ (U : A.Opens) (φ : Γ(A, U)),
    IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
    ∃ F : (Fin g → ℂ) → ℂ,
      DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
        F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))
  cov : ∀ v₀ : Fin g → ℂ,
    ∃ (U : A.Opens) (t : Fin g → Γ(A, U)) (ε : ℝ) (D : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
      (F : (Fin g → ℂ) → (Fin g → ℂ)), 0 < ε ∧
      (∀ v ∈ Metric.ball v₀ ε, ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U) ∧
      (∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
        v ∈ Metric.ball v₀ ε → F v = fun i : Fin g => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) (t i)))) ∧
      HasFDerivAt F (D : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) v₀
def HasWeilPairingOfForm (s : ℝ) {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) (L : RelativeGroupLaw ℂ f) {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (𝓛 : A.Modules) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ a ∈ Λ, ∀ b ∈ Λ, RiemannForm.IsLevelPairingValue f L 𝓛 n
    (RiemannForm.ofUnitPt f (e.symm (((n : ℂ)⁻¹ • a : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)))
    (RiemannForm.ofUnitPt f (e.symm (((n : ℂ)⁻¹ • b : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)))
    (exp (2 * π * I * (s * E a b / n : ℝ)))
def WeilPairingFromForm (s : ℝ) : Prop := ∀ {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of ℂ)) (L : RelativeGroupLaw ℂ f)
  (g : ℕ) Λ e, Unif f L g Λ e → ∀ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 →
  ∃ E, NSForm Λ E ∧ HasWeilPairingOfForm s f L Λ e 𝓛 E ∧ (Scheme.Modules.ClosedImmersionBySections 𝓛 f → RForm Λ E)
def RiemannFormAlgebraisation (s : ℝ) : Prop := ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) E, IsLat Λ → RForm Λ E →
  ∃ (A : Scheme.{0}) (f : A ⟶ Spec (CommRingCat.of ℂ)) (L : RelativeGroupLaw ℂ f) (e : _) (m : ℕ)
    (𝓛 : A.Modules), Unif f L g Λ e ∧ 0 < m ∧ Scheme.Modules.IsInvertible 𝓛 ∧
    Scheme.Modules.ClosedImmersionBySections 𝓛 f ∧ HasWeilPairingOfForm s f L Λ e 𝓛 ((m : ℝ) • E)
def AbelianUniformisation : Prop := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ WeilPairingFromForm s ∧ RiemannFormAlgebraisation s
end UnitarySimilitudeShimura
end
section
open Complex
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

noncomputable def S (v w : Fin g → ℂ) : ℝ := E (I • v) w

lemma E_anti (halt : ∀ v, E v v = 0) (v w : Fin g → ℂ) : E v w = -E w v := by
  have := halt (v + w); simp only [map_add, LinearMap.add_apply, halt] at this; linarith

lemma I_I_smul (v : Fin g → ℂ) : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]

lemma S_symm (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (v w : Fin g → ℂ) :
    S E v w = S E w v := by
  unfold S
  rw [← hJ (I • v) w, I_I_smul, map_neg, LinearMap.neg_apply, E_anti E halt v (I • w)]; ring

lemma S_add_left (u v w : Fin g → ℂ) : S E (u + v) w = S E u w + S E v w := by
  simp [S, smul_add]
lemma S_add_right (u v w : Fin g → ℂ) : S E u (v + w) = S E u v + S E u w := by
  simp [S]
lemma S_sub_left (u v w : Fin g → ℂ) : S E (u - v) w = S E u w - S E v w := by
  simp [S, smul_sub]
lemma S_sub_right (u v w : Fin g → ℂ) : S E u (v - w) = S E u v - S E u w := by
  simp [S]

lemma herm_re (v w : Fin g → ℂ) : (herm E v w).re = S E v w := by simp [herm, S]
lemma herm_im (v w : Fin g → ℂ) : (herm E v w).im = E v w := by simp [herm]

lemma herm_add_left (u v w : Fin g → ℂ) : herm E (u + v) w = herm E u w + herm E v w := by
  simp only [herm, smul_add, map_add, LinearMap.add_apply]; push_cast; ring
lemma herm_add_right (u v w : Fin g → ℂ) : herm E u (v + w) = herm E u v + herm E u w := by
  simp only [herm, map_add]; push_cast; ring
lemma herm_sub_left (u v w : Fin g → ℂ) : herm E (u - v) w = herm E u w - herm E v w := by
  simp only [herm, smul_sub, map_sub, LinearMap.sub_apply]; push_cast; ring
lemma herm_sub_right (u v w : Fin g → ℂ) : herm E u (v - w) = herm E u v - herm E u w := by
  simp only [herm, map_sub]; push_cast; ring
lemma herm_neg_left (v w : Fin g → ℂ) : herm E (-v) w = -herm E v w := by
  simp only [herm, smul_neg, map_neg, LinearMap.neg_apply]; push_cast; ring

lemma smul_decomp (c : ℂ) (v : Fin g → ℂ) : c • v = c.re • v + c.im • (I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 1; apply Complex.ext <;> simp

lemma herm_smul_left (c : ℂ)
    (v w : Fin g → ℂ) : herm E (c • v) w = c * herm E v w := by
  have h1 : I • (c • v) = c.re • (I • v) + c.im • (-v) := by
    rw [smul_decomp c v, smul_add, ← I_I_smul v]
    congr 1 <;> rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
  simp only [herm]
  rw [h1, smul_decomp c v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_neg,
    LinearMap.neg_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring_nf

lemma herm_conj (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (v w : Fin g → ℂ) :
    (starRingEnd ℂ) (herm E v w) = herm E w v := by
  apply Complex.ext
  · simp only [Complex.conj_re, herm_re]; exact S_symm E halt hJ v w
  · simp only [Complex.conj_im, herm_im]; rw [E_anti E halt, neg_neg]

lemma herm_self (halt : ∀ v, E v v = 0) (v : Fin g → ℂ) : herm E v v = (S E v v : ℂ) := by
  apply Complex.ext <;> simp [herm_re, herm_im, halt]

lemma herm_swap_sub (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w)
    (a b : Fin g → ℂ) : herm E b a - herm E a b = -2 * I * (E a b : ℂ) := by
  apply Complex.ext
  · simp [herm_re, S_symm E halt hJ b a]
  · simp [herm_im, E_anti E halt b a]; ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

noncomputable def ContinuousBilinearForm : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Fin g → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ E)

lemma continuousBilinearForm_apply (v w : Fin g → ℂ) : ContinuousBilinearForm E v w = E v w := rfl

lemma continuous_E : Continuous fun p : (Fin g → ℂ) × (Fin g → ℂ) => E p.1 p.2 :=
  (ContinuousBilinearForm E).continuous₂

lemma continuous_S : Continuous fun p : (Fin g → ℂ) × (Fin g → ℂ) => S E p.1 p.2 :=
  (continuous_E E).comp ((continuous_fst.const_smul I).prodMk continuous_snd)

lemma abs_S_le (v w : Fin g → ℂ) : |S E v w| ≤ ‖ContinuousBilinearForm E‖ * ‖v‖ * ‖w‖ := by
  unfold S
  rw [← continuousBilinearForm_apply, ← Real.norm_eq_abs]
  refine ((ContinuousBilinearForm E).le_opNorm₂ _ _).trans_eq ?_
  rw [norm_smul, Complex.norm_I, one_mul]

lemma coercive {Λ : Submodule ℤ (Fin g → ℂ)} (hR : RForm Λ E) :
    ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v := by
  set Sp := Metric.sphere (0 : Fin g → ℂ) 1
  have hcont : Continuous fun v : Fin g → ℂ => S E v v :=
    (continuous_S E).comp (continuous_id.prodMk continuous_id)
  have key : ∀ κ : ℝ, (∀ y ∈ Sp, κ ≤ S E y y) → ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v := by
    intro κ hκ v
    by_cases hv : v = 0
    · subst hv; simp [S]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hm : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Sp := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have h1 := hκ _ hm
      have e : S E (((‖v‖⁻¹ : ℝ) : ℂ) • v) (((‖v‖⁻¹ : ℝ) : ℂ) • v) = ‖v‖⁻¹ ^ 2 * S E v v := by
        simp only [S, Complex.coe_smul, smul_comm I (‖v‖⁻¹) v, map_smul, LinearMap.smul_apply,
          smul_eq_mul]; ring
      rw [e] at h1
      have : κ * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * S E v v) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      rwa [mul_comm (‖v‖⁻¹ ^ 2), mul_assoc, ← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, mul_one] at this
  by_cases hS : Sp.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : Fin g → ℂ) 1).exists_isMinOn hS hcont.continuousOn
    have hy0 : y₀ ≠ 0 := by
      intro h; rw [h] at hy₀; simp at hy₀
    exact ⟨S E y₀ y₀, hR.2 y₀ hy0, key _ fun y hy => hmin hy⟩
  · exact ⟨1, one_pos, key _ fun y hy => absurd ⟨y, hy⟩ hS⟩

lemma re_natCast_mul_pi_mul (m : ℕ) (X : ℂ) : ((m : ℂ) * (π : ℂ) * X).re = m * π * X.re := by
  simp [Complex.mul_re]

lemma S_add_add (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (z a : Fin g → ℂ) :
    S E (z + a) (z + a) = S E z z + 2 * S E z a + S E a a := by
  rw [S_add_left, S_add_right, S_add_right, S_symm E halt hJ a z]; ring

lemma norm_theta_add {Λ : Submodule ℤ (Fin g → ℂ)} (hE : NSForm Λ E) {m : ℕ}
    {θ : (Fin g → ℂ) → ℂ} (hθ : IsTheta Λ E m θ) {a : Fin g → ℂ} (ha : a ∈ Λ) (z : Fin g → ℂ) :
    ‖θ (z + a)‖ * Real.exp (-(m * π) * S E (z + a) (z + a)) =
      ‖θ z‖ * Real.exp (-(m * π) * S E z z) := by
  rw [hθ.2 a ha z, norm_mul, Complex.norm_exp, re_natCast_mul_pi_mul]
  have e1 : (2 * herm E z a + herm E a a).re = 2 * S E z a + S E a a := by simp [herm_re]
  rw [e1, S_add_add E hE.alt hE.J, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2; ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ}

noncomputable def comb (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (x : Fin (2 * g) → ℝ) :
    Fin g → ℂ := ∑ i, x i • b₀ i

lemma continuous_comb (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) : Continuous (comb b₀) := by
  unfold comb; fun_prop

lemma floor_mem (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (x : Fin (2 * g) → ℝ) :
    comb b₀ (fun i => (⌊x i⌋ : ℝ)) ∈ Submodule.span ℤ (Set.range b₀) := by
  unfold comb
  refine Submodule.sum_mem _ fun i _ => ?_
  have : ((⌊x i⌋ : ℤ) : ℝ) • b₀ i = (⌊x i⌋ : ℤ) • b₀ i := Int.cast_smul_eq_zsmul ℝ _ _
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma reduce (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (z : Fin g → ℂ) :
    ∃ a ∈ Submodule.span ℤ (Set.range b₀), ∃ x : Fin (2 * g) → ℝ, (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧
      z = comb b₀ x + a := by
  set y := b₀.repr z
  refine ⟨_, floor_mem b₀ (fun i => y i), fun i => Int.fract (y i), fun i =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  have hz : z = ∑ i, y i • b₀ i := (b₀.sum_repr z).symm
  rw [comb, comb, ← Finset.sum_add_distrib]
  conv_lhs => rw [hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, Int.fract_add_floor]

noncomputable def associatedPoint (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : ℕ) (k : Fin (2 * g) → Fin L) :
    Fin g → ℂ := comb b₀ (fun i => (k i : ℝ) / L)

lemma grid (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) {L : ℕ} (hL : 1 ≤ L) (z : Fin g → ℂ) :
    ∃ k : Fin (2 * g) → Fin L, ∃ a ∈ Submodule.span ℤ (Set.range b₀),
      ‖z - (associatedPoint b₀ L k + a)‖ ≤ (∑ i, ‖b₀ i‖) / L := by
  set y := b₀.repr z
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  set x : Fin (2 * g) → ℝ := fun i => Int.fract (y i)
  have hk : ∀ i, ⌊(L:ℝ) * x i⌋₊ < L := by
    intro i
    have h0 := Int.fract_nonneg (y i); have h1 := Int.fract_lt_one (y i)
    exact (Nat.floor_lt (by positivity)).mpr (by simp only [x]; nlinarith)
  refine ⟨fun i => ⟨⌊(L:ℝ) * x i⌋₊, hk i⟩, _, floor_mem b₀ (fun i => y i), ?_⟩
  have hz : z = ∑ i, y i • b₀ i := (b₀.sum_repr z).symm
  have e : z - (associatedPoint b₀ L (fun i => ⟨⌊(L:ℝ) * x i⌋₊, hk i⟩) + comb b₀ (fun i => (⌊y i⌋ : ℝ))) =
      ∑ i, (x i - (⌊(L:ℝ) * x i⌋₊ : ℝ) / L) • b₀ i := by
    rw [associatedPoint, comb, comb, ← Finset.sum_add_distrib]
    conv_lhs => rw [hz]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, ← sub_smul]; congr 1
    have := Int.floor_add_fract (y i); simp only [x]; linarith
  rw [e, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv ‖b₀ i‖, mul_comm ‖b₀ i‖]
  gcongr
  have h0 := Int.fract_nonneg (y i)
  have f1 := Nat.floor_le (a := (L:ℝ) * x i) (by positivity)
  have f2 := Nat.lt_floor_add_one ((L:ℝ) * x i)
  have hx : x i - (⌊(L:ℝ) * x i⌋₊ : ℝ) / L = ((L:ℝ) * x i - ⌊(L:ℝ) * x i⌋₊) / L := by
    field_simp
  rw [hx, abs_div, abs_of_pos hL', div_eq_mul_inv]
  have : |(L:ℝ) * x i - ⌊(L:ℝ) * x i⌋₊| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  calc |(L:ℝ) * x i - ⌊(L:ℝ) * x i⌋₊| * (L:ℝ)⁻¹ ≤ 1 * (L:ℝ)⁻¹ := by gcongr
    _ = _ := one_mul _

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma S_eq_re (v w : Fin g → ℂ) : S E v w = (herm E v w).re := (herm_re E v w).symm

lemma S_line (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (q w : Fin g → ℂ)
    (t : ℂ) : S E (q + t • w) (q + t • w) = S E q q + 2 * (t * herm E w q).re + ‖t‖ ^ 2 * S E w w := by
  have h1 : herm E q (t • w) = (starRingEnd ℂ) (t * herm E w q) := by
    rw [← herm_smul_left, herm_conj E halt hJ]
  have h2 : herm E (t • w) (t • w) = (‖t‖ ^ 2 * S E w w : ℝ) := by
    rw [herm_smul_left, ← herm_conj E halt hJ, herm_smul_left, herm_self E halt, map_mul,
      Complex.conj_ofReal, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [S_eq_re, herm_add_left, herm_add_right, herm_add_right, h1, herm_smul_left, h2]
  simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re, ← S_eq_re]
  ring

lemma S_self_nonneg {Λ : Submodule ℤ (Fin g → ℂ)} (hR : RForm Λ E) (w : Fin g → ℂ) : 0 ≤ S E w w := by
  by_cases hw : w = 0
  · subst hw; simp [S]
  · exact (hR.2 w hw).le

lemma norm_psi (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (m : ℕ)
    (θ : (Fin g → ℂ) → ℂ) (q w : Fin g → ℂ) (t : ℂ) :
    ‖θ (q + t • w) * exp (-(2 * m * π) * (t * herm E w q))‖ =
      (‖θ (q + t • w)‖ * Real.exp (-(m * π) * S E (q + t • w) (q + t • w))) *
        Real.exp (m * π * (S E q q + ‖t‖ ^ 2 * S E w w)) := by
  rw [norm_mul, Complex.norm_exp, mul_assoc (‖θ (q + t • w)‖) (Real.exp _) (Real.exp _),
    ← Real.exp_add, S_line E halt hJ]
  congr 2
  simp [Complex.mul_re]; ring

lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

theorem vanish {Λ : Submodule ℤ (Fin g → ℂ)} (hR : RForm Λ E)
    (b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (hΛ : Λ = Submodule.span ℤ (Set.range b₀))
    {m L : ℕ} (hL : 1 ≤ L) (hsmall : 6 * m * π * ‖ContinuousBilinearForm E‖ * (∑ i, ‖b₀ i‖) ^ 2 ≤ (L:ℝ) ^ 2)
    {θ : (Fin g → ℂ) → ℂ} (hθ : IsTheta Λ E m θ) (h0 : ∀ k, θ (associatedPoint b₀ L k) = 0) :
    ∀ z, θ z = 0 := by
  have hE := hR.1
  set hf : (Fin g → ℂ) → ℝ := fun z => ‖θ z‖ * Real.exp (-(m * π) * S E z z)
  have hcont : Continuous hf := (hθ.1.continuous.norm).mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_S E).comp (continuous_id.prodMk continuous_id))))
  have hper : ∀ z, ∀ a ∈ Λ, hf (z + a) = hf z := fun z a ha => norm_theta_add E hE hθ ha z
  set K := comb b₀ '' Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_comb b₀)
  have hKne : K.Nonempty := ⟨_, Set.mem_image_of_mem _
    (show (fun _ => (0:ℝ)) ∈ Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1) from
      fun i _ => ⟨le_rfl, zero_le_one⟩)⟩
  obtain ⟨z₁, -, hmax⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  have hle : ∀ z, hf z ≤ hf z₁ := by
    intro z
    obtain ⟨a, ha, x, hx, rfl⟩ := reduce b₀ z
    rw [hper _ a (hΛ ▸ ha)]
    exact hmax (Set.mem_image_of_mem _ fun i _ => hx i)
  set M := hf z₁
  have hM0 : 0 ≤ M := by positivity
  suffices hM : M ≤ 0 by
    intro z
    have h1 := (hle z).trans hM
    have hpos := Real.exp_pos (-(m * π) * S E z z)
    have : ‖θ z‖ ≤ 0 := by
      by_contra hc; push Not at hc
      have : 0 < hf z := mul_pos hc hpos
      linarith
    exact norm_le_zero_iff.mp this
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨k, a, ha, hw⟩ := grid b₀ hL z₁
  set q := associatedPoint b₀ L k + a
  set w := z₁ - q
  have hq : θ q = 0 := by rw [hθ.2 a (hΛ ▸ ha), h0 k, mul_zero]
  set ψ : ℂ → ℂ := fun t => θ (q + t • w) * exp (-(2 * m * π) * (t * herm E w q))
  have hψd : DifferentiableOn ℂ ψ (Metric.ball 0 2) := by
    have hd1 : Differentiable ℂ (fun t : ℂ => q + t • w) :=
      (differentiable_const q).add (differentiable_id.smul_const w)
    exact ((hθ.1.comp hd1).mul ((differentiable_const _).mul
      (differentiable_id.mul_const _)).cexp).differentiableOn
  have hSw := S_self_nonneg E hR w
  set B := M * Real.exp (m * π * (S E q q + 4 * S E w w))
  have hmπ : 0 ≤ (m:ℝ) * π := by positivity
  have hψb : ∀ t ∈ Metric.ball (0:ℂ) 2, ‖ψ t‖ ≤ B := by
    intro t ht
    simp only [ψ]
    rw [norm_psi E hE.alt hE.J]
    have ht2 : ‖t‖ ^ 2 ≤ 4 := by
      rw [mem_ball_zero_iff] at ht; nlinarith [norm_nonneg t]
    have h2 : (m:ℝ) * π * (S E q q + ‖t‖ ^ 2 * S E w w) ≤ m * π * (S E q q + 4 * S E w w) := by
      have : ‖t‖ ^ 2 * S E w w ≤ 4 * S E w w := by nlinarith
      nlinarith
    exact mul_le_mul (hle _) (Real.exp_le_exp.mpr h2) (by positivity) hM0
  have hψ0 : ψ 0 = 0 := by simp [ψ, hq]
  have hmaps : Set.MapsTo ψ (Metric.ball 0 2) (Metric.closedBall (ψ 0) B) := fun t ht => by
    rw [hψ0, mem_closedBall_zero_iff]; exact hψb t ht
  have h1 : (1:ℂ) ∈ Metric.ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, norm_one]; norm_num
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hψd hmaps h1
  rw [hψ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hs
  have hψ1 : ‖ψ 1‖ = M * Real.exp (m * π * (S E q q + S E w w)) := by
    simp only [ψ]
    rw [norm_psi E hE.alt hE.J, norm_one, one_pow, one_mul, one_smul]
    congr 1; simp only [M, hf, w, add_sub_cancel]
  rw [hψ1] at hs
  have hwn : ‖w‖ ≤ (∑ i, ‖b₀ i‖) / L := hw
  have hSwb : S E w w ≤ ‖ContinuousBilinearForm E‖ * ((∑ i, ‖b₀ i‖) / L) ^ 2 := by
    have := (le_abs_self _).trans (abs_S_le E w w)
    have hEc := norm_nonneg (ContinuousBilinearForm E)
    calc S E w w ≤ ‖ContinuousBilinearForm E‖ * ‖w‖ * ‖w‖ := this
      _ ≤ ‖ContinuousBilinearForm E‖ * ((∑ i, ‖b₀ i‖) / L) * ((∑ i, ‖b₀ i‖) / L) := by gcongr
      _ = _ := by ring
  have h3 : 3 * (m * π * S E w w) ≤ 1 / 2 := by
    have e : ‖ContinuousBilinearForm E‖ * ((∑ i, ‖b₀ i‖) / L) ^ 2 = ‖ContinuousBilinearForm E‖ * (∑ i, ‖b₀ i‖) ^ 2 / (L:ℝ) ^ 2 := by ring
    rw [e] at hSwb
    have h4 : (m:ℝ) * π * S E w w ≤ m * π * (‖ContinuousBilinearForm E‖ * (∑ i, ‖b₀ i‖) ^ 2 / (L:ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hSwb hmπ
    have h5 : (m:ℝ) * π * (‖ContinuousBilinearForm E‖ * (∑ i, ‖b₀ i‖) ^ 2 / (L:ℝ) ^ 2) ≤ 1 / 6 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    linarith
  set e₁ := Real.exp (m * π * (S E q q + S E w w))
  have he₁ : 0 < e₁ := Real.exp_pos _
  have hB : B ≤ M * e₁ * Real.exp (1 / 2) := by
    calc B = M * (e₁ * Real.exp (3 * (m * π * S E w w))) := by
          simp only [B, e₁]; rw [← Real.exp_add]; congr 2; ring
      _ ≤ M * (e₁ * Real.exp (1 / 2)) := by gcongr
      _ = _ := by ring
  have h6 := exp_half_lt_two
  have : M * e₁ ≤ M * e₁ * (Real.exp (1 / 2) / 2) := by
    calc M * e₁ ≤ B / 2 := hs
      _ ≤ (M * e₁ * Real.exp (1 / 2)) / 2 := by gcongr
      _ = _ := by ring
  have hMe : M * e₁ ≤ 0 := by
    have h7 : Real.exp (1 / 2) / 2 < 1 := by linarith
    have h8 : 0 ≤ M * e₁ := by positivity
    nlinarith
  nlinarith

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma isTheta_comb {Λ : Submodule ℤ (Fin g → ℂ)} {m n : ℕ} {θ : Fin n → (Fin g → ℂ) → ℂ}
    (hθ : ∀ i, IsTheta Λ E m (θ i)) (c : Fin n → ℂ) :
    IsTheta Λ E m (fun z => ∑ i, c i * θ i z) := by
  refine ⟨Differentiable.fun_sum fun i _ => (differentiable_const _).mul (hθ i).1, fun a ha v => ?_⟩
  show ∑ i, c i * θ i (v + a) = _ * ∑ i, c i * θ i v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hθ i).2 a ha v]; ring

theorem siegel {Λ : Submodule ℤ (Fin g → ℂ)} (hLat : IsLat Λ) (hR : RForm Λ E) :
    ∃ C : ℕ, ∀ m n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) →
      LinearIndependent ℂ θ → n ≤ C * (m + 1) ^ g := by
  obtain ⟨b₀, hΛ⟩ := hLat
  set β := ∑ i, ‖b₀ i‖
  set A : ℕ := ⌈6 * π * ‖ContinuousBilinearForm E‖ * β ^ 2⌉₊
  refine ⟨(2 * A + 2) ^ g, fun m n θ hθ hli => ?_⟩
  set s := Nat.sqrt (A * (m + 1))
  set L := s + 1
  have hL : 1 ≤ L := by omega
  have hs2 : s ^ 2 ≤ A * (m + 1) := Nat.sqrt_le' _
  have hL2 : A * (m + 1) < L ^ 2 := Nat.lt_succ_sqrt' _
  have hsmall : 6 * m * π * ‖ContinuousBilinearForm E‖ * β ^ 2 ≤ (L:ℝ) ^ 2 := by
    have h1 : 6 * π * ‖ContinuousBilinearForm E‖ * β ^ 2 ≤ A := Nat.le_ceil _
    have h2 : ((A * (m + 1) : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast hL2.le
    push_cast at h2
    have h3 : (0:ℝ) ≤ 6 * π * ‖ContinuousBilinearForm E‖ * β ^ 2 := by positivity
    have hm : (m:ℝ) ≤ m + 1 := by linarith
    have h4 : 6 * π * ‖ContinuousBilinearForm E‖ * β ^ 2 * (m:ℝ) ≤ (A:ℝ) * ((m:ℝ) + 1) :=
      mul_le_mul h1 hm (by positivity) (by positivity)
    have e : 6 * (m:ℝ) * π * ‖ContinuousBilinearForm E‖ * β ^ 2 = 6 * π * ‖ContinuousBilinearForm E‖ * β ^ 2 * (m:ℝ) := by ring
    rw [e]; exact h4.trans h2
  set Mx : Matrix (Fin (2 * g) → Fin L) (Fin n) ℂ := fun k i => θ i (associatedPoint b₀ L k)
  have hinj : Function.Injective (Matrix.mulVecLin Mx) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hv : ∀ z, (fun z => ∑ i, c i * θ i z) z = 0 := by
      refine vanish E hR b₀ hΛ hL hsmall (isTheta_comb E hθ c) fun k => ?_
      have := congrFun hc k
      rw [Matrix.mulVecLin_apply] at this
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      show ∑ i, c i * θ i (associatedPoint b₀ L k) = 0
      rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    refine funext (Fintype.linearIndependent_iff.mp hli c ?_)
    funext z; simpa [Finset.sum_apply] using hv z
  have hfr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hfr
  calc n ≤ L ^ (2 * g) := hfr
    _ = (L ^ 2) ^ g := by ring
    _ ≤ ((2 * A + 2) * (m + 1)) ^ g := by
        gcongr
        have : L ^ 2 = s ^ 2 + 2 * s + 1 := by ring
        nlinarith
    _ = (2 * A + 2) ^ g * (m + 1) ^ g := mul_pow _ _ _

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ}

lemma poly_gauss_le (c : ℝ) (hc : 0 < c) (M : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    t ^ M * Real.exp (-(c / 2) * t ^ 2) ≤ M.factorial / (c / 2) ^ M := by
  have hc2 : 0 < c / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := c / 2 * t ^ 2) (by positivity) M
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : (c / 2) ^ M * t ^ M ≤ (c / 2 * t ^ 2) ^ M := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity)
  have he : Real.exp (-(c / 2) * t ^ 2) * Real.exp (c / 2 * t ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  have hE := Real.exp_pos (-(c / 2) * t ^ 2)
  calc t ^ M * Real.exp (-(c / 2) * t ^ 2) * (c / 2) ^ M
      = ((c / 2) ^ M * t ^ M) * Real.exp (-(c / 2) * t ^ 2) := by ring
    _ ≤ (Real.exp (c / 2 * t ^ 2) * M.factorial) * Real.exp (-(c / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right (h2.trans h1) hE.le
    _ = M.factorial := by rw [mul_comm (Real.exp _), mul_assoc, mul_comm (Real.exp _), he, mul_one]

lemma sq_shift (x a : Fin g → ℂ) : ‖a‖ ^ 2 / 2 - ‖x‖ ^ 2 ≤ ‖x + a‖ ^ 2 := by
  have h : ‖a‖ ≤ ‖x + a‖ + ‖x‖ := by
    calc ‖a‖ = ‖(x + a) - x‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h2 : ‖a‖ ^ 2 ≤ (‖x + a‖ + ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x + a‖ - ‖x‖)]

theorem summable_gauss (L : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology L] {c : ℝ} (hc : 0 < c)
    (j : ℕ) : Summable (fun a : L => (1 + ‖(a : Fin g → ℂ)‖) ^ j * Real.exp (-c * ‖(a : Fin g → ℂ)‖ ^ 2)) := by
  set r : ℕ := Module.finrank ℤ L + 1
  have hs := ZLattice.summable_norm_rpow L (-(r:ℝ)) (by simp [r])
  set K := Real.exp c * ((r + j).factorial / (c / 2) ^ (r + j))
  refine Summable.of_norm_bounded_eventually (g := fun a : L => K * ‖a‖ ^ (-(r:ℝ))) (hs.mul_left K) ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : L)).subset fun a ha => ?_
  simp only [Set.mem_ofPred_eq, not_le] at ha
  rw [Set.mem_singleton_iff]
  by_contra h0
  have hx : 0 < ‖(a : Fin g → ℂ)‖ := by
    rw [norm_pos_iff]; exact fun h => h0 (Subtype.ext h)
  set x := ‖(a : Fin g → ℂ)‖
  have hxa : ‖a‖ = x := rfl
  rw [hxa, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hx.le,
    Real.rpow_natCast] at ha
  have h1 := poly_gauss_le c hc (r + j) (1 + x) (by linarith)
  have h2 : Real.exp (-c * x ^ 2) ≤ Real.exp c * Real.exp (-(c / 2) * (1 + x) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_nonneg hc.le (sq_nonneg (x - 1))]
  have h3 : x ^ r ≤ (1 + x) ^ r := by gcongr; linarith
  have hxr : 0 < x ^ r := by positivity
  rw [mul_inv_lt_iff₀ hxr] at ha
  have : (1 + x) ^ j * Real.exp (-c * x ^ 2) * x ^ r ≤ K := by
    calc (1 + x) ^ j * Real.exp (-c * x ^ 2) * x ^ r
        ≤ (1 + x) ^ j * (Real.exp c * Real.exp (-(c / 2) * (1 + x) ^ 2)) * (1 + x) ^ r :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (by positivity) (by positivity)
      _ = Real.exp c * ((1 + x) ^ (r + j) * Real.exp (-(c / 2) * (1 + x) ^ 2)) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le
  linarith

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

noncomputable def HermitianLinearForm₂ (w : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => herm E z w
      map_add' := fun x y => herm_add_left E x y w
      map_smul' := fun c z => herm_smul_left E c z w }

lemma Hl_apply_eq_herm (w z : Fin g → ℂ) : HermitianLinearForm₂ E w z = herm E z w := rfl

noncomputable def ex (m : ℕ) (v a z : Fin g → ℂ) : ℂ :=
  (m : ℂ) * π * (2 * herm E (z + a) v - 2 * herm E z a - herm E a a)

noncomputable def Lc (m : ℕ) (v a : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ((2 * m * π : ℂ)) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a)

noncomputable def tm (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (a z : Fin g → ℂ) : ℂ :=
  (α + ℓ (z + a - v)) * exp (ex E m v a z)

noncomputable def dtm (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (a z : Fin g → ℂ) :
    (Fin g → ℂ) →L[ℂ] ℂ :=
  exp (ex E m v a z) • (ℓ + (α + ℓ (z + a - v)) • Lc E m v a)

lemma ex_eq (m : ℕ) (v a z : Fin g → ℂ) :
    ex E m v a z = Lc E m v a z + (m : ℂ) * π * (2 * herm E a v - herm E a a) := by
  simp only [ex, Lc, ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_sub', Pi.sub_apply, Hl_apply_eq_herm,
    herm_add_left, smul_eq_mul]
  ring

lemma hasFDerivAt_ex (m : ℕ) (v a z : Fin g → ℂ) :
    HasFDerivAt (ex E m v a) (Lc E m v a) z := by
  have : ex E m v a = fun z => Lc E m v a z + (m : ℂ) * π * (2 * herm E a v - herm E a a) := by
    funext z; exact ex_eq E m v a z
  rw [this]; exact (Lc E m v a).hasFDerivAt.add_const _

lemma hasFDerivAt_seriesTerm (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (a z : Fin g → ℂ) :
    HasFDerivAt (tm E m v α ℓ a) (dtm E m v α ℓ a z) z := by
  have hP : HasFDerivAt (fun z => α + ℓ (z + a - v)) ℓ z := by
    have : (fun z => α + ℓ (z + a - v)) = fun z => ℓ z + (α + ℓ (a - v)) := by
      funext z; rw [add_sub_assoc, map_add]; ring
    rw [this]; exact ℓ.hasFDerivAt.add_const _
  have he : HasFDerivAt (fun z => exp (ex E m v a z)) (exp (ex E m v a z) • Lc E m v a) z :=
    (hasFDerivAt_ex E m v a z).cexp
  have h := hP.mul he
  refine h.congr_fderiv (ContinuousLinearMap.ext (fun (y : Fin g → ℂ) => ?_))
  simp only [dtm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma re_ex (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (m : ℕ) (v a z : Fin g → ℂ) :
    (ex E m v a z).re = m * π * (S E v v + S E z z - S E (z - v + a) (z - v + a)) := by
  have e1 : (ex E m v a z).re = m * π * (2 * S E (z + a) v - 2 * S E z a - S E a a) := by
    simp [ex, Complex.mul_re, herm_re]
  rw [e1]
  congr 1
  have s1 := S_symm E halt hJ
  simp only [S_add_left, S_add_right, S_sub_left, S_sub_right]
  rw [s1 v z, s1 a z, s1 a v]; ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma abs_E_le (v w : Fin g → ℂ) : |E v w| ≤ ‖ContinuousBilinearForm E‖ * ‖v‖ * ‖w‖ := by
  rw [← continuousBilinearForm_apply, ← Real.norm_eq_abs]; exact (ContinuousBilinearForm E).le_opNorm₂ _ _

lemma norm_herm_le (z w : Fin g → ℂ) : ‖herm E z w‖ ≤ 2 * ‖ContinuousBilinearForm E‖ * ‖z‖ * ‖w‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [herm_re, herm_im]
  have := abs_S_le E z w; have := abs_E_le E z w; linarith

lemma norm_hermitianLinearForm_le (w : Fin g → ℂ) : ‖HermitianLinearForm₂ E w‖ ≤ 2 * ‖ContinuousBilinearForm E‖ * ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    rw [Hl_apply_eq_herm]; have := norm_herm_le E z w; nlinarith [norm_nonneg z, norm_nonneg w]

noncomputable def th (Λ : Submodule ℤ (Fin g → ℂ)) (m : ℕ) (v : Fin g → ℂ) (α : ℂ)
    (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (z : Fin g → ℂ) : ℂ := ∑' a : Λ, tm E m v α ℓ a z

theorem norm_tm_dtm_le_gaussian {Λ : Submodule ℤ (Fin g → ℂ)} (hR : RForm Λ E) {κ : ℝ} (hκ : 0 < κ)
    (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ)
    (z₀ : Fin g → ℂ) : ∃ K, ∀ a z, ‖z - z₀‖ < 1 →
      ‖tm E m v α ℓ a z‖ ≤ K * ((1 + ‖a‖) ^ 2 * Real.exp (-(m * π * κ / 2) * ‖a‖ ^ 2)) ∧
      ‖dtm E m v α ℓ a z‖ ≤ K * ((1 + ‖a‖) ^ 2 * Real.exp (-(m * π * κ / 2) * ‖a‖ ^ 2)) := by
  have hE := hR.1
  set R₀ := ‖z₀‖ + 1
  set R₁ := R₀ + ‖v‖
  set K₁ := Real.exp (m * π * (S E v v + ‖ContinuousBilinearForm E‖ * R₀ ^ 2 + κ * R₁ ^ 2))
  set K₂ := ‖α‖ + ‖ℓ‖ * (R₁ + 1)
  set K₃ := 4 * m * π * ‖ContinuousBilinearForm E‖ * (‖v‖ + 1)
  have hEc := norm_nonneg (ContinuousBilinearForm E)
  have hmπ : 0 ≤ (m:ℝ) * π := by positivity
  refine ⟨K₁ * (K₂ + ‖ℓ‖ + K₂ * K₃), fun a z hz => ?_⟩
  have hz0 : ‖z‖ ≤ R₀ := by
    have : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    simp only [R₀]; linarith
  have hzv : ‖z - v‖ ≤ R₁ := (norm_sub_le _ _).trans (by simp only [R₁]; linarith)
  set e := Real.exp (-(m * π * κ / 2) * ‖a‖ ^ 2)
  have hexp : ‖exp (ex E m v a z)‖ ≤ K₁ * e := by
    rw [Complex.norm_exp, re_ex E hE.alt hE.J, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : S E z z ≤ ‖ContinuousBilinearForm E‖ * R₀ ^ 2 := by
      have h6 := (le_abs_self _).trans (abs_S_le E z z)
      have h0 : ‖z‖ * ‖z‖ ≤ R₀ ^ 2 := by have := norm_nonneg z; nlinarith
      calc S E z z ≤ ‖ContinuousBilinearForm E‖ * ‖z‖ * ‖z‖ := h6
        _ = ‖ContinuousBilinearForm E‖ * (‖z‖ * ‖z‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h0 hEc
    have h2 := hκS (z - v + a)
    have h3 := sq_shift (z - v) a
    have h4 : ‖z - v‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzv 2
    have h5 : κ * (‖a‖ ^ 2 / 2 - R₁ ^ 2) ≤ S E (z - v + a) (z - v + a) := by nlinarith
    have key : S E v v + S E z z - S E (z - v + a) (z - v + a) ≤
        (S E v v + ‖ContinuousBilinearForm E‖ * R₀ ^ 2 + κ * R₁ ^ 2) - κ / 2 * ‖a‖ ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left key hmπ]
  have hP : ‖α + ℓ (z + a - v)‖ ≤ K₂ * (1 + ‖a‖) := by
    have h1 : ‖z + a - v‖ ≤ R₁ + ‖a‖ := by
      calc ‖z + a - v‖ = ‖(z - v) + a‖ := by congr 1; abel
        _ ≤ ‖z - v‖ + ‖a‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    calc ‖α + ℓ (z + a - v)‖ ≤ ‖α‖ + ‖ℓ‖ * (R₁ + ‖a‖) :=
          (norm_add_le _ _).trans (by gcongr; exact (ℓ.le_opNorm _).trans (by gcongr))
      _ ≤ K₂ * (1 + ‖a‖) := by
          have hR₁ : 0 ≤ R₁ := by positivity
          simp only [K₂]
          nlinarith [mul_nonneg (norm_nonneg ℓ) (norm_nonneg a), mul_nonneg (norm_nonneg α) (norm_nonneg a),
            mul_nonneg (mul_nonneg (norm_nonneg ℓ) hR₁) (norm_nonneg a), norm_nonneg ℓ]
  have hL : ‖Lc E m v a‖ ≤ K₃ * (1 + ‖a‖) := by
    simp only [Lc]
    rw [norm_smul]
    have h1 : ‖HermitianLinearForm₂ E v - HermitianLinearForm₂ E a‖ ≤ 2 * ‖ContinuousBilinearForm E‖ * ‖v‖ + 2 * ‖ContinuousBilinearForm E‖ * ‖a‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_hermitianLinearForm_le E v) (norm_hermitianLinearForm_le E a))
    have h2 : ‖(2 * m * π : ℂ)‖ = 2 * m * π := by
      rw [show (2 * m * π : ℂ) = ((2 * m * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h2]
    calc 2 * m * π * ‖HermitianLinearForm₂ E v - HermitianLinearForm₂ E a‖ ≤ 2 * m * π * (2 * ‖ContinuousBilinearForm E‖ * ‖v‖ + 2 * ‖ContinuousBilinearForm E‖ * ‖a‖) := by gcongr
      _ = 4 * ((m:ℝ) * π * ‖ContinuousBilinearForm E‖) * (‖v‖ + ‖a‖) := by ring
      _ ≤ 4 * ((m:ℝ) * π * ‖ContinuousBilinearForm E‖) * ((‖v‖ + 1) * (1 + ‖a‖)) := by
          gcongr; nlinarith [norm_nonneg v, norm_nonneg a, mul_nonneg (norm_nonneg v) (norm_nonneg a)]
      _ = K₃ * (1 + ‖a‖) := by simp only [K₃]; ring
  have hK₁ : 0 ≤ K₁ := (Real.exp_pos _).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  have ha1 : 1 ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  refine ⟨?_, ?_⟩
  · rw [tm, norm_mul]
    calc ‖α + ℓ (z + a - v)‖ * ‖exp (ex E m v a z)‖ ≤ (K₂ * (1 + ‖a‖)) * (K₁ * e) :=
          mul_le_mul hP hexp (norm_nonneg _) (by positivity)
      _ ≤ K₁ * (K₂ + ‖ℓ‖ + K₂ * K₃) * ((1 + ‖a‖) ^ 2 * e) := by
          have : K₂ * (1 + ‖a‖) ≤ (K₂ + ‖ℓ‖ + K₂ * K₃) * (1 + ‖a‖) ^ 2 := by
            have ht2 : (1 + ‖a‖) ≤ (1 + ‖a‖) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left ht2 hK₂,
              mul_nonneg (add_nonneg (norm_nonneg ℓ) (mul_nonneg hK₂ hK₃)) (sq_nonneg (1 + ‖a‖))]
          calc (K₂ * (1 + ‖a‖)) * (K₁ * e) ≤ ((K₂ + ‖ℓ‖ + K₂ * K₃) * (1 + ‖a‖) ^ 2) * (K₁ * e) :=
                mul_le_mul_of_nonneg_right this (mul_nonneg hK₁ he)
            _ = _ := by ring
  · rw [dtm, norm_smul]
    have h1 : ‖ℓ + (α + ℓ (z + a - v)) • Lc E m v a‖ ≤ ‖ℓ‖ + K₂ * (1 + ‖a‖) * (K₃ * (1 + ‖a‖)) := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]; exact mul_le_mul hP hL (norm_nonneg _) (by positivity)
    calc ‖exp (ex E m v a z)‖ * ‖ℓ + (α + ℓ (z + a - v)) • Lc E m v a‖
        ≤ (K₁ * e) * (‖ℓ‖ + K₂ * (1 + ‖a‖) * (K₃ * (1 + ‖a‖))) :=
          mul_le_mul hexp h1 (norm_nonneg _) (by positivity)
      _ ≤ K₁ * (K₂ + ‖ℓ‖ + K₂ * K₃) * ((1 + ‖a‖) ^ 2 * e) := by
          have : ‖ℓ‖ + K₂ * (1 + ‖a‖) * (K₃ * (1 + ‖a‖)) ≤ (K₂ + ‖ℓ‖ + K₂ * K₃) * (1 + ‖a‖) ^ 2 := by
            have ht2 : 1 ≤ (1 + ‖a‖) ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left ht2 (norm_nonneg ℓ), mul_nonneg hK₂ (sq_nonneg (1 + ‖a‖))]
          calc (K₁ * e) * (‖ℓ‖ + K₂ * (1 + ‖a‖) * (K₃ * (1 + ‖a‖)))
              ≤ (K₁ * e) * ((K₂ + ‖ℓ‖ + K₂ * K₃) * (1 + ‖a‖) ^ 2) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg hK₁ he)
            _ = _ := by ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

theorem th_hasFDerivAt {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E)
    {κ : ℝ} (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m)
    (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (z : Fin g → ℂ) :
    HasFDerivAt (th E Λ m v α ℓ) (∑' a : Λ, dtm E m v α ℓ a z) z ∧
      Summable (fun a : Λ => tm E m v α ℓ a z) ∧ Summable (fun a : Λ => dtm E m v α ℓ a z) := by
  obtain ⟨K, hK⟩ := norm_tm_dtm_le_gaussian E hR hκ hκS m v α ℓ z
  have hc : 0 < (m:ℝ) * π * κ / 2 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have hu := (summable_gauss Λ hc 2).mul_left K
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hb : ∀ (a : Λ) y, y ∈ Metric.ball z 1 →
      ‖tm E m v α ℓ a y‖ ≤ K * ((1 + ‖(a : Fin g → ℂ)‖) ^ 2 *
        Real.exp (-(m * π * κ / 2) * ‖(a : Fin g → ℂ)‖ ^ 2)) ∧
      ‖dtm E m v α ℓ a y‖ ≤ K * ((1 + ‖(a : Fin g → ℂ)‖) ^ 2 *
        Real.exp (-(m * π * κ / 2) * ‖(a : Fin g → ℂ)‖ ^ 2)) := fun a y hy =>
    hK a y (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy)
  have hs0 : Summable (fun a : Λ => tm E m v α ℓ a z) :=
    Summable.of_norm_bounded hu fun a => (hb a z hz).1
  refine ⟨hasFDerivAt_tsum_of_isPreconnected (f := fun (a : Λ) y => tm E m v α ℓ a y)
    (f' := fun (a : Λ) y => dtm E m v α ℓ a y) hu Metric.isOpen_ball
    (convex_ball z 1).isPreconnected (fun a y _ => hasFDerivAt_seriesTerm E m v α ℓ a y)
    (fun a y hy => (hb a y hy).2) hz hs0 hz, hs0,
    Summable.of_norm_bounded hu fun a => (hb a z hz).2⟩

lemma ex_shift {Λ : Submodule ℤ (Fin g → ℂ)} (hE : NSForm Λ E) (m : ℕ) (v a b z : Fin g → ℂ)
    (ha : a ∈ Λ) (hb : b ∈ Λ) :
    exp (ex E m v (a - b) (z + b)) =
      exp ((m : ℂ) * π * (2 * herm E z b + herm E b b)) * exp (ex E m v a z) := by
  obtain ⟨n, hn⟩ := hE.int a ha b hb
  have hs := herm_swap_sub E hE.alt hE.J a b
  have e : ex E m v (a - b) (z + b) = ex E m v a z + (m : ℂ) * π * (2 * herm E z b + herm E b b) +
      ((m * n : ℤ) : ℂ) * (2 * π * I) := by
    have e2 : z + b + (a - b) = z + a := by abel
    simp only [ex, e2, herm_add_left, herm_sub_left, herm_sub_right, herm_add_right]
    have : herm E a b = herm E b a + 2 * I * (E a b : ℂ) := by linear_combination -hs
    rw [this, hn]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_comm]

theorem th_isTheta {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E)
    {κ : ℝ} (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m)
    (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) : IsTheta Λ E m (th E Λ m v α ℓ) := by
  refine ⟨fun z => (th_hasFDerivAt E hR hκ hκS hm v α ℓ z).1.differentiableAt, fun b hb z => ?_⟩
  unfold th
  rw [← (Equiv.subRight (⟨b, hb⟩ : Λ)).tsum_eq, ← tsum_mul_left]
  congr 1; funext a
  simp only [Equiv.subRight_apply, Submodule.coe_sub, tm]
  have e : z + b + ((a : Fin g → ℂ) - b) - v = z + a - v := by abel
  rw [e, ex_shift E hR.1 m v a b z a.2 hb]; ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

noncomputable def rr (m : ℕ) (v a : Fin g → ℂ) : ℂ :=
  exp ((m : ℂ) * π * (2 * herm E a v - 2 * herm E v a - herm E a a))

noncomputable def ThetaNormalisingFactor (m : ℕ) (v : Fin g → ℂ) : ℂ := exp ((2 * m * π : ℂ) * herm E v v)

lemma Nv_ne_zero (m : ℕ) (v : Fin g → ℂ) : ThetaNormalisingFactor E m v ≠ 0 := Complex.exp_ne_zero _

lemma exp_ex_at (m : ℕ) (v a : Fin g → ℂ) : exp (ex E m v a v) = ThetaNormalisingFactor E m v * rr E m v a := by
  rw [ThetaNormalisingFactor, rr, ← Complex.exp_add]; congr 1
  simp only [ex, herm_add_left]; ring

lemma norm_gaussianFactor (halt : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (m : ℕ)
    (v a : Fin g → ℂ) : ‖rr E m v a‖ = Real.exp (-(m * π) * S E a a) := by
  rw [rr, Complex.norm_exp]; congr 1
  simp [Complex.mul_re, herm_re, S_symm E halt hJ a v]

lemma gaussianFactor_zero (m : ℕ) (v : Fin g → ℂ) : rr E m v 0 = 1 := by
  simp [rr, herm]

lemma norm_thetaNormalisingFactor (m : ℕ) (v : Fin g → ℂ) : ‖ThetaNormalisingFactor E m v‖ = Real.exp (2 * m * π * S E v v) := by
  rw [ThetaNormalisingFactor, Complex.norm_exp]; congr 1; simp [Complex.mul_re, herm_re]

lemma tm_apply_self (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (a : Fin g → ℂ) :
    tm E m v α ℓ a v = ThetaNormalisingFactor E m v * ((α + ℓ a) * rr E m v a) := by
  rw [tm, exp_ex_at, add_sub_cancel_left]; ring

lemma fderivSeriesTerm_at_center (m : ℕ) (v : Fin g → ℂ) (α : ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (a : Fin g → ℂ) :
    dtm E m v α ℓ a v = ThetaNormalisingFactor E m v • (rr E m v a • (ℓ + (α + ℓ a) • Lc E m v a)) := by
  rw [dtm, exp_ex_at, add_sub_cancel_left, mul_smul]

lemma th_at (Λ : Submodule ℤ (Fin g → ℂ)) (m : ℕ) (v : Fin g → ℂ) (α : ℂ)
    (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) :
    th E Λ m v α ℓ v = ThetaNormalisingFactor E m v * ∑' a : Λ, (α + ℓ a) * rr E m v a := by
  rw [th, ← tsum_mul_left]; congr 1; funext a; exact tm_apply_self E m v α ℓ a

lemma tsum_fderivSeriesTerm_at_center (Λ : Submodule ℤ (Fin g → ℂ)) (m : ℕ) (v : Fin g → ℂ) (α : ℂ)
    (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) :
    ∑' a : Λ, dtm E m v α ℓ a v = ThetaNormalisingFactor E m v • ∑' a : Λ, rr E m v a • (ℓ + (α + ℓ a) • Lc E m v a) := by
  rw [← tsum_const_smul'' (ThetaNormalisingFactor E m v)]; congr 1; funext a; exact fderivSeriesTerm_at_center E m v α ℓ a

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ}

lemma exists_min_norm (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] :
    ∃ δ > 0, ∀ a : Λ, a ≠ 0 → δ ≤ ‖(a : Fin g → ℂ)‖ := by
  set r : ℕ := Module.finrank ℤ Λ + 1
  have hs := ZLattice.summable_norm_rpow Λ (-(r:ℝ)) (by simp [r])
  have hT : {a : Λ | ¬ (‖a‖ ^ (-(r:ℝ)) < 1)}.Finite :=
    Filter.eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos))
  set F := (hT.toFinset.erase 0).image (fun a : Λ => ‖(a : Fin g → ℂ)‖)
  refine ⟨(insert 1 F).min' (Finset.insert_nonempty _ _), ?_, fun a ha => ?_⟩
  · show 0 < _
    rw [Finset.lt_min'_iff]; intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · norm_num
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have := (Finset.mem_erase.mp hb).1
    exact norm_pos_iff.mpr (fun h => this (Subtype.ext h))
  · have hpos : 0 < ‖(a : Fin g → ℂ)‖ := norm_pos_iff.mpr (fun h => ha (Subtype.ext h))
    by_cases haT : a ∈ {a : Λ | ¬ (‖a‖ ^ (-(r:ℝ)) < 1)}
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨a, Finset.mem_erase.mpr ⟨ha, hT.mem_toFinset.mpr haT⟩, rfl⟩))
    · simp only [Set.mem_ofPred_eq, not_not] at haT
      have h1 : 1 < ‖(a : Fin g → ℂ)‖ := by
        by_contra h; push Not at h
        have : 1 ≤ ‖a‖ ^ (-(r:ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h (by simp)
        linarith
      exact (Finset.min'_le _ 1 (Finset.mem_insert_self _ _)).trans h1.le

lemma m_exp_le {s : ℝ} (hs : 0 < s) (m : ℕ) :
    (m : ℝ) * Real.exp (-(m * π) * s) ≤ 2 / (π * s) * Real.exp (-(m * π * s) / 2) := by
  have h1 : (m : ℝ) * π * s / 2 ≤ Real.exp ((m : ℝ) * π * s / 2) := by
    linarith [Real.add_one_le_exp ((m : ℝ) * π * s / 2)]
  have hps : 0 < π * s := by positivity
  have e : Real.exp (-(m * π) * s) = (Real.exp ((m : ℝ) * π * s / 2))⁻¹ * Real.exp (-(m * π * s) / 2) := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [e, ← mul_assoc]
  gcongr
  rw [mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hps]
  nlinarith

lemma tendsto_exp_m {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ => Real.exp (-(m * π * s) / 2)) atTop (𝓝 0) := by
  have e : ∀ m : ℕ, Real.exp (-(m * π * s) / 2) = Real.exp (-(π * s) / 2) ^ m := by
    intro m; rw [← Real.exp_nat_mul]; ring_nf
  simp_rw [e]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))

lemma exp_m_le {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-(m * π) * s) ≤ Real.exp (-π * s) := by
  apply Real.exp_le_exp.mpr
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : π * s ≤ m * π * s := by
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ π * s); linarith
  linarith

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma tendsto_exp_m' {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℕ => Real.exp (-(m * π) * s)) atTop (𝓝 0) := by
  have := tendsto_exp_m (s := 2 * s) (by positivity)
  refine this.congr fun m => ?_; congr 1; ring

theorem lim_0 {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (v : Fin g → ℂ) (f : Λ → F) (K : ℝ) (j : ℕ)
    (hf : ∀ a : Λ, ‖f a‖ ≤ K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) :
    Tendsto (fun m : ℕ => ∑' a : Λ, rr E m v a • f a) atTop (𝓝 (f 0)) := by
  have hE := hR.1
  have hb := (summable_gauss Λ (c := π * κ) (by positivity) j).mul_left K
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun (m : ℕ) (a : Λ) => rr E m v a • f a)
    (g := fun a => if a = 0 then f 0 else 0) hb (fun a => ?_) (eventually_atTop.mpr ⟨1, fun m hm a => ?_⟩)
  · rwa [tsum_ite_eq] at this
  · by_cases ha : a = 0
    · subst ha; simp only [if_true, ZeroMemClass.coe_zero, gaussianFactor_zero, one_smul]; exact tendsto_const_nhds
    · simp only [ha, if_false]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hs : 0 < S E a a := hR.2 a (fun h => ha (Subtype.ext h))
      have := (tendsto_exp_m' hs).mul_const ‖f a‖
      rw [zero_mul] at this
      refine this.congr fun m => ?_
      rw [norm_smul, norm_gaussianFactor E hE.alt hE.J]
  · rw [norm_smul, norm_gaussianFactor E hE.alt hE.J]
    have h1 := exp_m_le (S_self_nonneg E hR a) hm
    have h2 : Real.exp (-π * S E a a) ≤ Real.exp (-(π * κ) * ‖(a : Fin g → ℂ)‖ ^ 2) := by
      apply Real.exp_le_exp.mpr; nlinarith [hκS a, Real.pi_pos]
    calc Real.exp (-(m * π) * S E a a) * ‖f a‖
        ≤ Real.exp (-(π * κ) * ‖(a : Fin g → ℂ)‖ ^ 2) * (K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) :=
          mul_le_mul (h1.trans h2) (hf a) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

theorem lim_w {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (v : Fin g → ℂ) (f : Λ → F) (K : ℝ) (j : ℕ)
    (hf : ∀ a : Λ, ‖f a‖ ≤ K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) (hf0 : f 0 = 0) :
    Tendsto (fun m : ℕ => ∑' a : Λ, ((m : ℂ) * rr E m v a) • f a) atTop (𝓝 0) := by
  have hE := hR.1
  have hK : 0 ≤ K := by
    have := hf 0; simp only [ZeroMemClass.coe_zero, norm_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  obtain ⟨δ, hδ, hδa⟩ := exists_min_norm Λ
  set s₀ := κ * δ ^ 2
  have hs₀ : 0 < s₀ := by positivity
  have hb := ((summable_gauss Λ (c := π * κ / 2) (by positivity) j).mul_left K).mul_left (2 / (π * s₀))
  have hnorm : ∀ (m : ℕ) (a : Λ), ‖((m : ℂ) * rr E m v a) • f a‖ = m * Real.exp (-(m * π) * S E a a) * ‖f a‖ := by
    intro m a; rw [norm_smul, norm_mul, norm_gaussianFactor E hE.alt hE.J, Complex.norm_natCast]
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (m : ℕ) (a : Λ) => ((m : ℂ) * rr E m v a) • f a) (g := fun _ => 0) hb (fun a => ?_)
    (eventually_atTop.mpr ⟨1, fun m hm a => ?_⟩)
  · rwa [tsum_zero] at this
  · by_cases ha : a = 0
    · subst ha; simp only [hf0, smul_zero]; exact tendsto_const_nhds
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hs : 0 < S E a a := hR.2 a (fun h => ha (Subtype.ext h))
      have h1 := ((tendsto_exp_m hs).const_mul (2 / (π * S E a a))).mul_const ‖f a‖
      rw [mul_zero, zero_mul] at h1
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h1
      rw [hnorm]; exact mul_le_mul_of_nonneg_right (m_exp_le hs m) (norm_nonneg _)
  · rw [hnorm]
    by_cases ha : a = 0
    · subst ha; rw [hf0, norm_zero, mul_zero]; positivity
    · have hs : 0 < S E a a := hR.2 a (fun h => ha (Subtype.ext h))
      have hsa : s₀ ≤ S E a a := by
        have := hδa a ha
        have : κ * δ ^ 2 ≤ κ * ‖(a : Fin g → ℂ)‖ ^ 2 := by gcongr
        linarith [hκS a]
      have h1 := m_exp_le hs m
      have h2 : 2 / (π * S E a a) ≤ 2 / (π * s₀) := by gcongr
      have h3 : Real.exp (-(m * π * S E a a) / 2) ≤ Real.exp (-(π * κ / 2) * ‖(a : Fin g → ℂ)‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : (1:ℝ) ≤ m := by exact_mod_cast hm
        have h4 := hκS a
        have : π * S E a a ≤ m * π * S E a a := by
          have := mul_le_mul_of_nonneg_right this (mul_pos Real.pi_pos hs).le; linarith
        nlinarith [Real.pi_pos]
      calc (m:ℝ) * Real.exp (-(m * π) * S E a a) * ‖f a‖
          ≤ (2 / (π * s₀) * Real.exp (-(π * κ / 2) * ‖(a : Fin g → ℂ)‖ ^ 2)) * (K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) :=
            mul_le_mul (h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))) (hf a)
              (norm_nonneg _) (by positivity)
        _ = _ := by ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma sig_bound {Λ : Submodule ℤ (Fin g → ℂ)} (hR : RForm Λ E) {κ : ℝ} (hκ : 0 < κ)
    (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m) (x a : Fin g → ℂ) :
    Real.exp (-(m * π) * S E (x + a) (x + a)) ≤
      Real.exp (π * κ * ‖x‖ ^ 2) * ((1 + ‖a‖) ^ 0 * Real.exp (-(π * κ / 2) * ‖a‖ ^ 2)) := by
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine (exp_m_le (S_self_nonneg E hR _) hm).trans (Real.exp_le_exp.mpr ?_)
  have h1 := hκS (x + a); have h2 := sq_shift x a
  have h3 : κ * (‖a‖ ^ 2 / 2 - ‖x‖ ^ 2) ≤ S E (x + a) (x + a) :=
    (mul_le_mul_of_nonneg_left h2 hκ.le).trans h1
  have h4 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
  linarith

lemma summable_sig {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m) (x : Fin g → ℂ) :
    Summable (fun a : Λ => Real.exp (-(m * π) * S E (x + a) (x + a))) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun a => sig_bound E hR hκ hκS hm x a)
    ((summable_gauss Λ (c := π * κ / 2) (by positivity) 0).mul_left _)

theorem lim_sigma {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (x : Fin g → ℂ) (hx : ∀ a ∈ Λ, x + a ≠ 0) :
    Tendsto (fun m : ℕ => ∑' a : Λ, Real.exp (-(m * π) * S E (x + a) (x + a))) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (m : ℕ) (a : Λ) => Real.exp (-(m * π) * S E (x + a) (x + a))) (g := fun _ => (0:ℝ))
    ((summable_gauss Λ (c := π * κ / 2) (by positivity) 0).mul_left (Real.exp (π * κ * ‖x‖ ^ 2)))
    (fun a => tendsto_exp_m' (hR.2 _ (hx a a.2)))
    (eventually_atTop.mpr ⟨1, fun m hm a => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact sig_bound E hR hκ hκS hm x a⟩)
  rwa [tsum_zero] at this

lemma norm_seriesTerm_one_zero (hE : ∀ v, E v v = 0) (hJ : ∀ v w, E (I • v) (I • w) = E v w) (m : ℕ)
    (v a z : Fin g → ℂ) :
    ‖tm E m v 1 0 a z‖ = Real.exp (m * π * (S E v v + S E z z)) *
      Real.exp (-(m * π) * S E (z - v + a) (z - v + a)) := by
  rw [tm, ContinuousLinearMap.zero_apply, add_zero, one_mul, Complex.norm_exp, re_ex E hE hJ,
    ← Real.exp_add]
  congr 1; ring

theorem norm_th_le {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m) (v z : Fin g → ℂ) :
    ‖th E Λ m v 1 0 z‖ ≤ Real.exp (m * π * (S E v v + S E z z)) *
      ∑' a : Λ, Real.exp (-(m * π) * S E (z - v + a) (z - v + a)) := by
  have hn : ∀ a : Λ, ‖tm E m v 1 0 a z‖ = Real.exp (m * π * (S E v v + S E z z)) *
      Real.exp (-(m * π) * S E (z - v + a) (z - v + a)) := fun a => norm_seriesTerm_one_zero E hR.1.alt hR.1.J m v a z
  have hs : Summable (fun a : Λ => ‖tm E m v 1 0 a z‖) := by
    simp_rw [hn]; exact (summable_sig E hR hκ hκS hm (z - v)).mul_left _
  rw [th, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  congr 1; funext a; exact hn a

theorem lim_peak {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (v : Fin g → ℂ) :
    Tendsto (fun m : ℕ => th E Λ m v 1 0 v / ThetaNormalisingFactor E m v) atTop (𝓝 1) := by
  have := lim_0 E hR hκ hκS v (fun _ : Λ => (1:ℂ)) 1 0 (fun a => by simp)
  refine this.congr fun m => ?_
  rw [th_at, mul_div_cancel_left₀ _ (Nv_ne_zero E m v)]
  congr 1; funext a; simp [smul_eq_mul]

lemma isTheta_lin {Λ : Submodule ℤ (Fin g → ℂ)} {m : ℕ} {θ₁ θ₂ : (Fin g → ℂ) → ℂ}
    (h₁ : IsTheta Λ E m θ₁) (h₂ : IsTheta Λ E m θ₂) (c₁ c₂ : ℂ) :
    IsTheta Λ E m (fun z => c₁ * θ₁ z - c₂ * θ₂ z) :=
  ⟨((differentiable_const c₁).mul h₁.1).sub ((differentiable_const c₂).mul h₂.1), fun a ha v => by
    simp only [h₁.2 a ha v, h₂.2 a ha v]; ring⟩

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

theorem part1 {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (v w : Fin g → ℂ) (hvw : v - w ∉ Λ) :
    ∃ m₀, ∀ m ≥ m₀, ∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0 ∧ θ w = 0 := by
  have h1 := lim_sigma E hR hκ hκS (w - v) (fun a ha h => hvw (by
    have : v - w = a := by
      calc v - w = (v - w) + (w - v + a) := by rw [h, add_zero]
        _ = a := by abel
    rw [this]; exact ha))
  have h2 := lim_sigma E hR hκ hκS (v - w) (fun a ha h => hvw (by
    have : v - w = -a := by
      calc v - w = (v - w + a) - a := by abel
        _ = -a := by rw [h, zero_sub]
    rw [this]; exact Λ.neg_mem ha))
  have hX : Tendsto (fun m : ℕ => th E Λ m v 1 0 w * th E Λ m w 1 0 v / (ThetaNormalisingFactor E m v * ThetaNormalisingFactor E m w))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := h1.mul h2; rw [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) this
    rw [norm_div, norm_mul, norm_mul, norm_thetaNormalisingFactor, norm_thetaNormalisingFactor]
    have a1 := norm_th_le E hR hκ hκS hm v w
    have a2 := norm_th_le E hR hκ hκS hm w v
    have s1 : 0 ≤ ∑' a : Λ, Real.exp (-(m * π) * S E (w - v + a) (w - v + a)) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [div_le_iff₀ (by positivity)]
    calc ‖th E Λ m v 1 0 w‖ * ‖th E Λ m w 1 0 v‖
        ≤ (Real.exp (m * π * (S E v v + S E w w)) *
            ∑' a : Λ, Real.exp (-(m * π) * S E (w - v + a) (w - v + a))) *
          (Real.exp (m * π * (S E w w + S E v v)) *
            ∑' a : Λ, Real.exp (-(m * π) * S E (v - w + a) (v - w + a))) :=
          mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = _ := by
          have : Real.exp (m * π * (S E v v + S E w w)) * Real.exp (m * π * (S E w w + S E v v)) =
              Real.exp (2 * m * π * S E v v) * Real.exp (2 * m * π * S E w w) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          linear_combination (∑' a : Λ, Real.exp (-(m * π) * S E (w - v + a) (w - v + a))) *
            (∑' a : Λ, Real.exp (-(m * π) * S E (v - w + a) (v - w + a))) * this
  have hA := lim_peak E hR hκ hκS v
  have hB := lim_peak E hR hκ hκS w
  have hY := (hA.mul hB).sub hX
  rw [mul_one, sub_zero] at hY
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hY.eventually_ne one_ne_zero)
  refine ⟨max M 1, fun m hm => ⟨fun z => th E Λ m w 1 0 w * th E Λ m v 1 0 z -
    th E Λ m v 1 0 w * th E Λ m w 1 0 z, isTheta_lin E
      (th_isTheta E hR hκ hκS (le_of_max_le_right hm) v 1 0)
      (th_isTheta E hR hκ hκS (le_of_max_le_right hm) w 1 0) _ _, ?_, by ring⟩⟩
  intro h0
  apply hM m (le_of_max_le_left hm)
  rw [div_mul_div_comm, ← sub_div, div_eq_zero_iff]; left
  linear_combination h0

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

theorem summable_gaussianFactor_smul {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {m : ℕ} (hm : 1 ≤ m) (v : Fin g → ℂ) (c : ℂ) (f : Λ → F)
    (K : ℝ) (j : ℕ) (hf : ∀ a : Λ, ‖f a‖ ≤ K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) :
    Summable (fun a : Λ => (c * rr E m v a) • f a) := by
  refine Summable.of_norm_bounded ((summable_gauss Λ (c := π * κ) (by positivity) j).mul_left (‖c‖ * K))
    fun a => ?_
  rw [norm_smul, norm_mul, norm_gaussianFactor E hR.1.alt hR.1.J]
  have h1 := exp_m_le (S_self_nonneg E hR a) hm
  have h2 : Real.exp (-π * S E a a) ≤ Real.exp (-(π * κ) * ‖(a : Fin g → ℂ)‖ ^ 2) := by
    apply Real.exp_le_exp.mpr; nlinarith [hκS a, Real.pi_pos]
  calc ‖c‖ * Real.exp (-(m * π) * S E a a) * ‖f a‖
      ≤ ‖c‖ * Real.exp (-(π * κ) * ‖(a : Fin g → ℂ)‖ ^ 2) * (K * (1 + ‖(a : Fin g → ℂ)‖) ^ j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)) (hf a) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma norm_hermitianLinearForm_sub_le (v a : Fin g → ℂ) :
    ‖(2 * π : ℂ) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a)‖ ≤ 4 * π * ‖ContinuousBilinearForm E‖ * (‖v‖ + 1) * (1 + ‖a‖) ^ 1 := by
  rw [norm_smul]
  have h1 : ‖HermitianLinearForm₂ E v - HermitianLinearForm₂ E a‖ ≤ 2 * ‖ContinuousBilinearForm E‖ * ‖v‖ + 2 * ‖ContinuousBilinearForm E‖ * ‖a‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_hermitianLinearForm_le E v) (norm_hermitianLinearForm_le E a))
  have h2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2, pow_one]
  have hE := norm_nonneg (ContinuousBilinearForm E)
  calc 2 * π * ‖HermitianLinearForm₂ E v - HermitianLinearForm₂ E a‖ ≤ 2 * π * (2 * ‖ContinuousBilinearForm E‖ * ‖v‖ + 2 * ‖ContinuousBilinearForm E‖ * ‖a‖) := by gcongr
    _ = 4 * π * ‖ContinuousBilinearForm E‖ * (‖v‖ + ‖a‖) := by ring
    _ ≤ 4 * π * ‖ContinuousBilinearForm E‖ * ((‖v‖ + 1) * (1 + ‖a‖)) := by
        gcongr; nlinarith [norm_nonneg v, norm_nonneg a, mul_nonneg (norm_nonneg v) (norm_nonneg a)]
    _ = _ := by ring

lemma Lc_eq (m : ℕ) (v a : Fin g → ℂ) :
    Lc E m v a = (m : ℂ) • ((2 * π : ℂ) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a)) := by
  rw [Lc, smul_smul]; congr 1; ring

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma alg_id (N X1 Xℓ m : ℂ) (DL Y : (Fin g → ℂ) →L[ℂ] ℂ) (hN : N ≠ 0) :
    (N ^ 2)⁻¹ • ((N * X1) • (N • DL) - (N * Xℓ) • (N • (m • Y))) = X1 • DL - (m * Xℓ) • Y := by
  rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2
  · field_simp
  · field_simp

noncomputable def NormalisedCombinationDeriv (Λ : Submodule ℤ (Fin g → ℂ)) (m : ℕ) (v : Fin g → ℂ)
    (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  (ThetaNormalisingFactor E m v ^ 2)⁻¹ • (th E Λ m v 1 0 v • ∑' a : Λ, dtm E m v 0 ℓ a v -
    th E Λ m v 0 ℓ v • ∑' a : Λ, dtm E m v 1 0 a v)

theorem lim_Dn {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (v : Fin g → ℂ) (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) :
    Tendsto (fun m => NormalisedCombinationDeriv E Λ m v ℓ) atTop (𝓝 ℓ) := by
  set gℓ : Λ → (Fin g → ℂ) →L[ℂ] ℂ := fun a => ℓ a • ((2 * π : ℂ) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a))
  set h : Λ → (Fin g → ℂ) →L[ℂ] ℂ := fun a => (2 * π : ℂ) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a)
  set K₀ := 4 * π * ‖ContinuousBilinearForm E‖ * (‖v‖ + 1)
  have hh : ∀ a : Λ, ‖h a‖ ≤ K₀ * (1 + ‖(a : Fin g → ℂ)‖) ^ 1 := fun a => norm_hermitianLinearForm_sub_le E v a
  have hℓa : ∀ a : Λ, ‖ℓ a‖ ≤ ‖ℓ‖ * (1 + ‖(a : Fin g → ℂ)‖) ^ 1 := fun a =>
    (ℓ.le_opNorm _).trans (by rw [pow_one]; gcongr; linarith)
  have hg : ∀ a : Λ, ‖gℓ a‖ ≤ (‖ℓ‖ * K₀) * (1 + ‖(a : Fin g → ℂ)‖) ^ 2 := fun a => by
    simp only [gℓ]; rw [norm_smul]
    calc ‖ℓ a‖ * ‖(2 * π : ℂ) • (HermitianLinearForm₂ E v - HermitianLinearForm₂ E a)‖
        ≤ (‖ℓ‖ * (1 + ‖(a : Fin g → ℂ)‖) ^ 1) * (K₀ * (1 + ‖(a : Fin g → ℂ)‖) ^ 1) :=
          mul_le_mul (hℓa a) (hh a) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsm : ∀ (c : ℂ) (X : (Fin g → ℂ) →L[ℂ] ℂ), c = 0 → c • X = 0 := by
    intro c X hc; subst hc; exact ContinuousLinearMap.ext (fun y => by simp)
  have hg0 : gℓ 0 = 0 := hsm _ _ (by simp)
  have hA := lim_peak E hR hκ hκS v
  have hDL := (lim_0 E hR hκ hκS v (fun _ : Λ => ℓ) ‖ℓ‖ 0 (fun a => by simp)).add
    (lim_w E hR hκ hκS v gℓ _ 2 hg hg0)
  rw [add_zero] at hDL
  have hB := lim_w E hR hκ hκS v (fun a : Λ => ℓ a) ‖ℓ‖ 1 hℓa (by simp)
  have hY := lim_0 E hR hκ hκS v h K₀ 1 hh
  have hlim := (hA.smul hDL).sub (hB.smul hY)
  rw [one_smul, hsm _ _ rfl, sub_zero] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hN := Nv_ne_zero E m v
  have e1 : ∑' a : Λ, dtm E m v 0 ℓ a v = ThetaNormalisingFactor E m v • (∑' a : Λ, rr E m v a • ℓ +
      ∑' a : Λ, ((m : ℂ) * rr E m v a) • gℓ a) := by
    rw [tsum_fderivSeriesTerm_at_center, ← Summable.tsum_add]
    · congr 2; funext a
      simp only [zero_add, Lc_eq, gℓ]; rw [smul_add]; congr 1; module
    · simpa using summable_gaussianFactor_smul E hR hκ hκS hm v 1 (fun _ : Λ => ℓ) ‖ℓ‖ 0 (fun a => by simp)
    · exact summable_gaussianFactor_smul E hR hκ hκS hm v _ gℓ _ 2 hg
  have e2 : ∑' a : Λ, dtm E m v 1 0 a v = ThetaNormalisingFactor E m v • ((m : ℂ) • ∑' a : Λ, rr E m v a • h a) := by
    rw [tsum_fderivSeriesTerm_at_center]; congr 1
    rw [← tsum_const_smul'']
    congr 1; funext a
    simp only [ContinuousLinearMap.zero_apply, add_zero, one_smul, zero_add, Lc_eq, h]
    rw [smul_comm]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, th E Λ m v 1 0 v = ThetaNormalisingFactor E m v * c₁ :=
    ⟨th E Λ m v 1 0 v / ThetaNormalisingFactor E m v, by field_simp⟩
  have e4 : th E Λ m v 0 ℓ v = ThetaNormalisingFactor E m v * ∑' a : Λ, ℓ a * rr E m v a := by
    rw [th_at]; simp
  have e5 : ∑' a : Λ, ((m : ℂ) * rr E m v a) • (fun a : Λ => ℓ a) a =
      (m : ℂ) * ∑' a : Λ, ℓ a * rr E m v a := by
    rw [← tsum_mul_left]; congr 1; funext a; simp only [smul_eq_mul]; ring
  simp only [NormalisedCombinationDeriv]
  rw [e1, e2, e4, e5, hc₁, mul_div_cancel_left₀ _ hN]
  exact (alg_id _ _ _ _ _ _ hN).symm

end UnitarySimilitudeShimura.ThetaPoincareEstimates
end
section
open Complex Filter Topology Matrix
open scoped Real
namespace UnitarySimilitudeShimura.ThetaPoincareEstimates
variable {g : ℕ} (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)

lemma clm_ext_single (f h : (Fin g → ℂ) →L[ℂ] ℂ)
    (hfh : ∀ i, f (Pi.single i 1) = h (Pi.single i 1)) : f = h := by
  apply ContinuousLinearMap.coe_injective
  refine (Pi.basisFun ℂ (Fin g)).ext fun i => ?_
  simpa using hfh i

noncomputable def NormalisedDifferentialMatrix (Λ : Submodule ℤ (Fin g → ℂ)) (m : ℕ) (v : Fin g → ℂ) :
    Matrix (Fin g) (Fin g) ℂ := fun i j =>
  NormalisedCombinationDeriv E Λ m v (ContinuousLinearMap.proj j) (Pi.single i 1)

theorem lim_Am {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (v : Fin g → ℂ) :
    Tendsto (fun m => NormalisedDifferentialMatrix E Λ m v) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hl : Tendsto (fun m => NormalisedCombinationDeriv E Λ m v (ContinuousLinearMap.proj j)) atTop
      (𝓝 (ContinuousLinearMap.proj j)) := lim_Dn E hR hκ hκS v _
  have : Tendsto (fun m => NormalisedCombinationDeriv E Λ m v (ContinuousLinearMap.proj j) (Pi.single i 1)) atTop
      (𝓝 ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) (Pi.single i 1))) :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin g → ℂ)).continuous.tendsto _).comp hl
  have e : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j) (Pi.single i 1) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j := by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e] at this
  exact this

theorem hasFDerivAt_Phi {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) {m : ℕ} (hm : 1 ≤ m) (v : Fin g → ℂ)
    (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) :
    HasFDerivAt (fun z => (th E Λ m v 1 0 v / ThetaNormalisingFactor E m v ^ 2) * th E Λ m v 0 ℓ z -
      (th E Λ m v 0 ℓ v / ThetaNormalisingFactor E m v ^ 2) * th E Λ m v 1 0 z) (NormalisedCombinationDeriv E Λ m v ℓ) v := by
  have hj := (th_hasFDerivAt E hR hκ hκS hm v 0 ℓ v).1
  have h1 := (th_hasFDerivAt E hR hκ hκS hm v 1 0 v).1
  refine ((hj.const_mul _).sub (h1.const_mul _)).congr_fderiv ?_
  simp only [NormalisedCombinationDeriv, smul_sub, smul_smul, div_eq_inv_mul]

theorem part2 {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] (hR : RForm Λ E) {κ : ℝ}
    (hκ : 0 < κ) (hκS : ∀ v, κ * ‖v‖ ^ 2 ≤ S E v v) (v : Fin g → ℂ) :
    ∃ m₀, ∀ m ≥ m₀, (∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0) ∧
      ∀ u : (Fin g → ℂ) →L[ℂ] ℂ, ∃ θ, IsTheta Λ E m θ ∧ θ v = 0 ∧ fderiv ℂ θ v = u := by
  have hdet : Tendsto (fun m => (NormalisedDifferentialMatrix E Λ m v).det) atTop (𝓝 1) := by
    have := ((continuous_id.matrix_det).tendsto (1 : Matrix (Fin g) (Fin g) ℂ)).comp
      (lim_Am E hR hκ hκS v)
    rw [id, Matrix.det_one] at this
    exact this
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hdet.eventually_ne one_ne_zero)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((lim_peak E hR hκ hκS v).eventually_ne one_ne_zero)
  refine ⟨max (max M₁ M₂) 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hm₁ : M₁ ≤ m := le_of_max_le_left (le_of_max_le_left hm)
  have hm₂ : M₂ ≤ m := le_of_max_le_right (le_of_max_le_left hm)
  have hθ1 := th_isTheta E hR hκ hκS hm1 v 1 0
  refine ⟨⟨_, hθ1, fun h0 => hM₂ m hm₂ (by rw [h0, zero_div])⟩, fun u => ?_⟩
  set A := NormalisedDifferentialMatrix E Λ m v
  have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr (hM₁ m hm₁)
  set b : Fin g → ℂ := fun i => u (Pi.single i 1)
  set c : Fin g → ℂ := A⁻¹ *ᵥ b
  have hAc : A *ᵥ c = b := by
    simp only [c]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetA, one_mulVec]
  set N := ThetaNormalisingFactor E m v
  set P : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
  set Φ : Fin g → (Fin g → ℂ) → ℂ := fun j z => (th E Λ m v 1 0 v / N ^ 2) * th E Λ m v 0 (P j) z -
    (th E Λ m v 0 (P j) v / N ^ 2) * th E Λ m v 1 0 z
  have hΦ : ∀ j, IsTheta Λ E m (Φ j) := fun j =>
    isTheta_lin E (th_isTheta E hR hκ hκS hm1 v 0 (P j)) hθ1 _ _
  have hd : HasFDerivAt (fun z => ∑ j, c j * Φ j z) (∑ j, c j • NormalisedCombinationDeriv E Λ m v (P j)) v :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_Phi E hR hκ hκS hm1 v (P j)).const_mul (c j)
  refine ⟨fun z => ∑ j, c j * Φ j z, isTheta_comb E hΦ c, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Φ]; ring
  · rw [hd.fderiv]
    refine clm_ext_single _ _ fun i => ?_
    have := congrFun hAc i
    simp only [mulVec, dotProduct] at this
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [show u (Pi.single i 1) = b i from rfl, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end UnitarySimilitudeShimura.ThetaPoincareEstimates

open UnitarySimilitudeShimura.ThetaPoincareEstimates in
theorem UnitarySimilitudeShimura.thetaPeak : UnitarySimilitudeShimura.ThetaPeak := by
  intro g Λ E hLat hR
  have hS := siegel E hLat hR
  obtain ⟨κ, hκ, hκS⟩ := coercive E hR
  obtain ⟨b₀, rfl⟩ := hLat
  exact ⟨fun v w h => part1 E hR hκ hκS v w h, fun v => part2 E hR hκ hκS v, hS⟩
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)

def qf (u w : Fin N → ℂ) : ℂ := star u ⬝ᵥ (Q *ᵥ w)

lemma sesqForm_add_right (u w w' : Fin N → ℂ) : qf Q u (w + w') = qf Q u w + qf Q u w' := by
  simp [qf, mulVec_add, dotProduct_add]
lemma sesqForm_smul_right (u w : Fin N → ℂ) (c : ℂ) : qf Q u (c • w) = c * qf Q u w := by
  simp [qf, mulVec_smul, dotProduct_smul]
lemma sesqForm_sub_right (u w w' : Fin N → ℂ) : qf Q u (w - w') = qf Q u w - qf Q u w' := by
  simp [qf, mulVec_sub, dotProduct_sub]
lemma sesqForm_add_left (u u' w : Fin N → ℂ) : qf Q (u + u') w = qf Q u w + qf Q u' w := by
  simp [qf, star_add, add_dotProduct]
lemma sesqForm_smul_left (u w : Fin N → ℂ) (c : ℂ) : qf Q (c • u) w = (starRingEnd ℂ) c * qf Q u w := by
  simp [qf, star_smul, smul_dotProduct]
lemma sesqForm_sub_left (u u' w : Fin N → ℂ) : qf Q (u - u') w = qf Q u w - qf Q u' w := by
  simp [qf, star_sub, sub_dotProduct]
lemma sesqForm_zero_left (w : Fin N → ℂ) : qf Q 0 w = 0 := by simp [qf]
lemma sesqForm_zero_right (w : Fin N → ℂ) : qf Q w 0 = 0 := by simp [qf]

lemma conj_hermitianForm (hQ : Q.IsHermitian) (u w : Fin N → ℂ) : (starRingEnd ℂ) (qf Q u w) = qf Q w u := by
  unfold qf
  have h1 : (starRingEnd ℂ) (star u ⬝ᵥ (Q *ᵥ w)) = star (star u ⬝ᵥ (Q *ᵥ w)) := rfl
  rw [h1, star_dotProduct, star_mulVec, star_star, hQ.eq, dotProduct_mulVec, dotProduct_comm]

lemma hermitianForm_mulVec_mulVec (γ : Matrix (Fin N) (Fin N) ℂ) (h : γᴴ * Q * γ = Q) (u w : Fin N → ℂ) :
    qf Q (γ *ᵥ u) (γ *ᵥ w) = qf Q u w := by
  unfold qf
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [h]

lemma sesqForm_self_im_eq_zero (hQ : Q.IsHermitian) (u : Fin N → ℂ) : (qf Q u u).im = 0 := by
  have := congrArg Complex.im (conj_hermitianForm Q hQ u u)
  simp at this; linarith

noncomputable def entryNormSum₂ : ℝ := ∑ i, ∑ j, ‖Q i j‖

lemma zero_le_qK : 0 ≤ entryNormSum₂ Q := by unfold entryNormSum₂; positivity

lemma norm_hermitianForm_le (u w : Fin N → ℂ) : ‖qf Q u w‖ ≤ entryNormSum₂ Q * ‖u‖ * ‖w‖ := by
  unfold qf entryNormSum₂ dotProduct mulVec dotProduct
  calc ‖∑ i, star u i * ∑ j, Q i j * w j‖ ≤ ∑ i, ‖star u i * ∑ j, Q i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖Q i j‖ * ‖u‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 : ‖star u i‖ ≤ ‖u‖ := by
          rw [Pi.star_apply, norm_star]; exact norm_le_pi_norm u i
        have h2 : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
        calc ‖star u i‖ * (‖Q i j‖ * ‖w j‖) ≤ ‖u‖ * (‖Q i j‖ * ‖w‖) := by gcongr
          _ = _ := by ring
    _ = _ := by simp only [Finset.sum_mul]

lemma continuous_hermitianForm : Continuous fun p : (Fin N → ℂ) × (Fin N → ℂ) => qf Q p.1 p.2 := by
  unfold qf dotProduct mulVec dotProduct; fun_prop

lemma sesqForm_linear_combination (a y : Fin N → ℂ) (s t : ℂ) : qf Q (s • a + t • y) (s • a + t • y) =
    (starRingEnd ℂ) s * s * qf Q a a + (starRingEnd ℂ) s * t * qf Q a y +
    (starRingEnd ℂ) t * s * qf Q y a + (starRingEnd ℂ) t * t * qf Q y y := by
  simp only [sesqForm_add_left, sesqForm_add_right, sesqForm_smul_left, sesqForm_smul_right]; ring

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

lemma mem_neg {v : Fin N → ℂ} : v ∈ Neg Q ↔ (qf Q v v).re < 0 := Iff.rfl

lemma ne_zero_of_neg {v : Fin N → ℂ} (hv : v ∈ Neg Q) : v ≠ 0 := by
  rintro rfl; rw [mem_neg, sesqForm_zero_left] at hv; simp at hv

lemma sesqForm_self_ne_zero_of_mem_Neg {v : Fin N → ℂ} (hv : v ∈ Neg Q) : qf Q v v ≠ 0 := by
  intro h; rw [mem_neg, h] at hv; simp at hv

lemma re_cs (s z : ℂ) : ((starRingEnd ℂ) s * s * z).re = ‖s‖ ^ 2 * z.re := by
  rw [Complex.conj_mul']; simp [← Complex.ofReal_pow]

theorem pos_perp (hL : Lor Q) {a : Fin N → ℂ} (ha : a ∈ Neg Q) {y : Fin N → ℂ} (hy : y ≠ 0)
    (hay : qf Q a y = 0) : 0 < (qf Q y y).re := by
  obtain ⟨hH, v₀, hv₀, hpos⟩ := hL
  have hp : ∀ x, x ≠ 0 → qf Q v₀ x = 0 → 0 < (qf Q x x).re := hpos
  by_contra hle; push Not at hle
  have hya : qf Q y a = 0 := by rw [← conj_hermitianForm Q hH, hay, map_zero]
  set s := qf Q v₀ y; set t := -qf Q v₀ a
  have hx0 : qf Q v₀ (s • a + t • y) = 0 := by
    simp only [sesqForm_add_right, sesqForm_smul_right, s, t]; ring
  have hxne : s • a + t • y ≠ 0 := by
    intro hx
    have h1 : qf Q a (s • a + t • y) = s * qf Q a a := by
      simp only [sesqForm_add_right, sesqForm_smul_right, hay]; ring
    rw [hx, sesqForm_zero_right] at h1
    have hs : s = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact h
      · exact absurd h (sesqForm_self_ne_zero_of_mem_Neg ha)
    rw [hs, zero_smul, zero_add] at hx
    have ht : t = 0 := by
      rcases smul_eq_zero.mp hx with h | h
      · exact h
      · exact absurd h hy
    have : qf Q v₀ a = 0 := by simpa [t] using ht
    have := hp a (ne_zero_of_neg ha) this
    exact absurd ha (not_lt.mpr this.le)
  have hxx := sesqForm_linear_combination Q a y s t
  rw [hay, hya] at hxx
  have hre : (qf Q (s • a + t • y) (s • a + t • y)).re = ‖s‖ ^ 2 * (qf Q a a).re + ‖t‖ ^ 2 * (qf Q y y).re := by
    rw [hxx]; simp only [mul_zero, add_zero, Complex.add_re, re_cs]
  have := hp _ hxne hx0
  rw [hre] at this
  have h1 : ‖s‖ ^ 2 * (qf Q a a).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_lt ha)
  have h2 : ‖t‖ ^ 2 * (qf Q y y).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  linarith

lemma decomp {a : Fin N → ℂ} (ha : a ∈ Neg Q) (z : Fin N → ℂ) :
    qf Q a (z - (qf Q a z / qf Q a a) • a) = 0 := by
  rw [sesqForm_sub_right, sesqForm_smul_right, div_mul_cancel₀ _ (sesqForm_self_ne_zero_of_mem_Neg ha), sub_self]

lemma sesqForm_self_re_orthogonal_decomposition (hH : Q.IsHermitian) {a : Fin N → ℂ} (ha : a ∈ Neg Q) (z : Fin N → ℂ) :
    (qf Q z z).re = ‖qf Q a z / qf Q a a‖ ^ 2 * (qf Q a a).re +
      (qf Q (z - (qf Q a z / qf Q a a) • a) (z - (qf Q a z / qf Q a a) • a)).re := by
  set t := qf Q a z / qf Q a a
  set y := z - t • a
  have hay : qf Q a y = 0 := decomp ha z
  have hya : qf Q y a = 0 := by rw [← conj_hermitianForm Q hH, hay, map_zero]
  have hz : z = t • a + (1 : ℂ) • y := by simp [y]
  have := sesqForm_linear_combination Q a y t 1
  rw [hay, hya, ← hz] at this
  rw [this]; simp only [mul_zero, add_zero, Complex.add_re, re_cs, map_one, one_mul]

theorem rcs (hL : Lor Q) {a : Fin N → ℂ} (ha : a ∈ Neg Q) (z : Fin N → ℂ) :
    (qf Q a a).re * (qf Q z z).re ≤ ‖qf Q a z‖ ^ 2 ∧
    ((∀ c : ℂ, z ≠ c • a) → (qf Q a a).re * (qf Q z z).re < ‖qf Q a z‖ ^ 2) := by
  have hH := hL.1
  set t := qf Q a z / qf Q a a
  set y := z - t • a
  have hd := sesqForm_self_re_orthogonal_decomposition hH ha z
  have hay : qf Q a y = 0 := decomp ha z
  have hA : (qf Q a a).re < 0 := ha
  have hqz : qf Q a z = t * qf Q a a := by simp [t, div_mul_cancel₀ _ (sesqForm_self_ne_zero_of_mem_Neg ha)]
  have hn : ‖qf Q a z‖ ^ 2 ≥ ‖t‖ ^ 2 * (qf Q a a).re ^ 2 := by
    have hq : (qf Q a a).re ^ 2 ≤ ‖qf Q a a‖ ^ 2 := by
      have := Complex.abs_re_le_norm (qf Q a a)
      nlinarith [abs_nonneg (qf Q a a).re, sq_abs (qf Q a a).re]
    rw [hqz, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hY : 0 ≤ (qf Q y y).re := by
    by_cases hy : y = 0
    · rw [hy, sesqForm_zero_left]; simp
    · exact (pos_perp hL ha hy hay).le
  refine ⟨?_, fun hz => ?_⟩
  · rw [hd]; nlinarith
  · have hy : y ≠ 0 := by
      intro h; apply hz t; simpa [y, sub_eq_zero] using h
    have := pos_perp hL ha hy hay
    rw [hd]; nlinarith

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ}

lemma continuous_re_hermitianForm_self : Continuous fun y : Fin N → ℂ => (qf Q y y).re :=
  Complex.continuous_re.comp ((continuous_hermitianForm Q).comp (continuous_id.prodMk continuous_id))

lemma isOpen_neg : IsOpen (Neg Q) := isOpen_lt continuous_re_hermitianForm_self continuous_const

lemma re_hermitianForm_real_smul_self (y : Fin N → ℂ) (r : ℝ) : (qf Q ((r : ℂ) • y) ((r : ℂ) • y)).re = r ^ 2 * (qf Q y y).re := by
  rw [sesqForm_smul_left, sesqForm_smul_right, ← mul_assoc, re_cs]; simp [Real.norm_eq_abs, sq_abs]

lemma coercive_on_orthogonal_of_mem_Neg (hL : Lor Q) {a : Fin N → ℂ} (ha : a ∈ Neg Q) :
    ∃ c > 0, ∀ y, qf Q a y = 0 → c * ‖y‖ ^ 2 ≤ (qf Q y y).re := by
  set S := {y : Fin N → ℂ | qf Q a y = 0} ∩ Metric.sphere 0 1
  have hSc : IsCompact S := (isCompact_sphere 0 1).inter_left
    (isClosed_eq ((continuous_hermitianForm Q).comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hmem : ∀ y, y ≠ 0 → qf Q a y = 0 → ((‖y‖⁻¹ : ℝ) : ℂ) • y ∈ S := by
    intro y hy hay
    refine ⟨?_, ?_⟩
    · show qf Q a _ = 0; rw [sesqForm_smul_right, hay, mul_zero]
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have key : ∀ c : ℝ, (∀ y ∈ S, c ≤ (qf Q y y).re) → ∀ y, qf Q a y = 0 → c * ‖y‖ ^ 2 ≤ (qf Q y y).re := by
    intro c hc y hay
    by_cases hy : y = 0
    · subst hy; simp [sesqForm_zero_left]
    · have h1 := hc _ (hmem y hy hay)
      rw [re_hermitianForm_real_smul_self] at h1
      have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have : c * ‖y‖ ^ 2 ≤ (‖y‖⁻¹ ^ 2 * (qf Q y y).re) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      rwa [mul_comm (‖y‖⁻¹ ^ 2), mul_assoc, ← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, mul_one] at this
  by_cases hS : S.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn hS continuous_re_hermitianForm_self.continuousOn
    have hy0 : y₀ ≠ 0 := by
      intro h; have := hy₀.2; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this; exact zero_ne_one this
    refine ⟨(qf Q y₀ y₀).re, pos_perp hL ha hy0 hy₀.1, key _ fun y hy => hmin hy⟩
  · refine ⟨1, one_pos, key _ fun y hy => absurd ⟨y, hy⟩ hS⟩

theorem norm_le_mul_norm_form_of_neg (hL : Lor Q) {a : Fin N → ℂ} (ha : a ∈ Neg Q) :
    ∃ C > 0, ∀ x ∈ Neg Q, ‖x‖ ≤ C * ‖qf Q a x‖ := by
  obtain ⟨c, hc, hcy⟩ := coercive_on_orthogonal_of_mem_Neg hL ha
  have hH := hL.1
  have hA : (qf Q a a).re < 0 := ha
  have hqa : 0 < ‖qf Q a a‖ := norm_pos_iff.mpr (sesqForm_self_ne_zero_of_mem_Neg ha)
  set B := -(qf Q a a).re / c + 1
  have hB1 : 1 ≤ B := by have : 0 ≤ -(qf Q a a).re / c := div_nonneg (by linarith) hc.le; linarith
  refine ⟨(‖a‖ + B) / ‖qf Q a a‖, by positivity, fun x hx => ?_⟩
  set t := qf Q a x / qf Q a a
  set y := x - t • a
  have hd := sesqForm_self_re_orthogonal_decomposition hH ha x
  have hX : (qf Q x x).re < 0 := hx
  have hY := hcy y (decomp ha x)
  have hy2 : ‖y‖ ^ 2 ≤ (‖t‖ * B) ^ 2 := by
    have h1 : c * ‖y‖ ^ 2 < ‖t‖ ^ 2 * (-(qf Q a a).re) := by
      change c * ‖y‖ ^ 2 ≤ (qf Q y y).re at hY
      rw [hd] at hX; nlinarith
    have h2 : ‖y‖ ^ 2 ≤ ‖t‖ ^ 2 * (-(qf Q a a).re / c) := by
      rw [mul_div_assoc']; rw [le_div_iff₀ hc]; nlinarith
    have h3 : -(qf Q a a).re / c ≤ B ^ 2 := by nlinarith
    calc ‖y‖ ^ 2 ≤ ‖t‖ ^ 2 * (-(qf Q a a).re / c) := h2
      _ ≤ ‖t‖ ^ 2 * B ^ 2 := by gcongr
      _ = _ := by ring
  have hyb : ‖y‖ ≤ ‖t‖ * B := by
    have h0 : 0 ≤ ‖t‖ * B := by positivity
    nlinarith [norm_nonneg y]
  have hxe : x = t • a + y := by simp [y]
  have ht : ‖t‖ = ‖qf Q a x‖ / ‖qf Q a a‖ := by simp [t]
  calc ‖x‖ ≤ ‖t • a‖ + ‖y‖ := by rw [hxe]; exact norm_add_le _ _
    _ ≤ ‖t‖ * ‖a‖ + ‖t‖ * B := by rw [norm_smul]; linarith
    _ = (‖a‖ + B) / ‖qf Q a a‖ * ‖qf Q a x‖ := by rw [ht]; field_simp

theorem norm_le_mul_norm_sesqForm_locally_uniform (hL : Lor Q) {z₀ : Fin N → ℂ} (hz₀ : z₀ ∈ Neg Q) :
    ∃ C > 0, ∃ r > 0, ∀ z, dist z z₀ < r → ∀ x ∈ Neg Q, ‖x‖ ≤ C * ‖qf Q z x‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := norm_le_mul_norm_form_of_neg hL hz₀
  set K := entryNormSum₂ Q
  have hK := zero_le_qK Q
  set r := 1 / (2 * K * C₀ + 1)
  have hr : 0 < r := by positivity
  have hKr : C₀ * K * r ≤ 1 / 2 := by
    rw [show C₀ * K * r = (C₀ * K) / (2 * K * C₀ + 1) by ring, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨2 * C₀, by positivity, r, hr, fun z hz x hx => ?_⟩
  have h1 := h₀ x hx
  have hsplit : qf Q z₀ x = qf Q z x - qf Q (z - z₀) x := by rw [sesqForm_sub_left]; ring
  have h2 : ‖qf Q z₀ x‖ ≤ ‖qf Q z x‖ + K * ‖z - z₀‖ * ‖x‖ := by
    rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith [norm_hermitianForm_le Q (z - z₀) x])
  have h3 : ‖z - z₀‖ ≤ r := by rw [← dist_eq_norm]; exact hz.le
  have h4 : C₀ * (K * ‖z - z₀‖ * ‖x‖) ≤ ‖x‖ / 2 := by
    have : C₀ * (K * ‖z - z₀‖ * ‖x‖) ≤ C₀ * K * r * ‖x‖ := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₀.le hK)
      nlinarith [norm_nonneg x]
    nlinarith [norm_nonneg x]
  nlinarith

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
section
open Matrix Complex
namespace UnitarySimilitudeShimura.PoincareSeriesEstimates
variable {N : ℕ}

noncomputable def ns (A : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

lemma zero_le_ns (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ ns A := by unfold ns; positivity

lemma norm_entry_le_matrixNorm (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖A i j‖ ≤ ns A := by
  unfold ns
  calc ‖A i j‖ ≤ ∑ j, ‖A i j‖ :=
        Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity)
        (Finset.mem_univ i)

lemma matrixNorm_mul_le₂ (A B : Matrix (Fin N) (Fin N) ℂ) : ns (A * B) ≤ ns A * ns B := by
  unfold ns
  calc ∑ i, ∑ j, ‖(A * B) i j‖ ≤ ∑ i, ∑ j, ∑ l, ‖A i l‖ * ‖B l j‖ := by
        gcongr with i _ j _; rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans_eq (by simp)
    _ = ∑ i, ∑ l, ‖A i l‖ * ∑ j, ‖B l j‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ i, ∑ l, ‖A i l‖ * ∑ l', ∑ j, ‖B l' j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => ∑ j, ‖B l j‖)
          (fun _ _ => by positivity) (Finset.mem_univ l)) (norm_nonneg _)
    _ = _ := by simp [Finset.sum_mul]

lemma eq_zero_of_matrixNorm_nonpos (A : Matrix (Fin N) (Fin N) ℂ) (h : ns A ≤ 0) : A = 0 := by
  ext i j; have := norm_entry_le_matrixNorm A i j; simp only [Matrix.zero_apply]
  exact norm_le_zero_iff.mp (this.trans h)

lemma exists_sep (Γ : Subgroup (GL (Fin N) ℂ))
    (hfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ ∀ i j, ‖γ.val i j‖ ≤ R}.Finite) :
    ∃ ε > 0, ∀ δ ∈ Γ, δ ≠ 1 → ε ≤ ns (δ.val - 1) := by
  have hF := hfin 2
  set F := (hF.toFinset.erase 1).image (fun δ => ns (δ.val - 1))
  refine ⟨(insert 1 F).min' (Finset.insert_nonempty _ _), ?_, ?_⟩
  · show 0 < _; rw [Finset.lt_min'_iff]; intro y hy; rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · norm_num
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hy
    have hδ1 : δ ≠ 1 := (Finset.mem_erase.mp hδ).1
    by_contra h; push Not at h
    apply hδ1; apply Units.ext; have := eq_zero_of_matrixNorm_nonpos _ h
    rw [sub_eq_zero] at this; simpa using this
  · intro δ hδ h1
    by_cases hs : ns (δ.val - 1) ≤ 1
    · apply Finset.min'_le; apply Finset.mem_insert_of_mem; apply Finset.mem_image.mpr
      refine ⟨δ, ?_, rfl⟩
      rw [Finset.mem_erase]; refine ⟨h1, ?_⟩; rw [Set.Finite.mem_toFinset]
      refine ⟨hδ, fun i j => ?_⟩
      have h2 := (norm_entry_le_matrixNorm (δ.val - 1) i j).trans hs
      have h3 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      calc ‖δ.val i j‖ = ‖(δ.val - 1) i j + (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ := by simp
        _ ≤ _ := norm_add_le _ _
        _ ≤ 2 := by linarith
    · push Not at hs; exact (Finset.min'_le _ 1 (Finset.mem_insert_self _ _)).trans hs.le

lemma floor_bound {x s R : ℝ} (hs : 0 < s) (hx : |x| ≤ R) :
    ⌊x / s⌋ ∈ Finset.Icc (-((⌈R / s⌉₊ + 1 : ℕ) : ℤ)) ((⌈R / s⌉₊ + 1 : ℕ) : ℤ) := by
  have h1 : x / s ≤ R / s := div_le_div_of_nonneg_right (le_of_abs_le hx) hs.le
  have h2 : -(R / s) ≤ x / s := by rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hx) hs.le
  have h3 := Nat.le_ceil (R / s)
  have h4 := Int.floor_le (x / s)
  have h5 := Int.lt_floor_add_one (x / s)
  rw [Finset.mem_Icc]; constructor
  · have : (-(((⌈R / s⌉₊ + 1 : ℕ) : ℤ)) : ℝ) < ⌊x / s⌋ := by push_cast; linarith
    exact_mod_cast this.le
  · have : (⌊x / s⌋ : ℝ) ≤ (((⌈R / s⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

end UnitarySimilitudeShimura.PoincareSeriesEstimates
end
