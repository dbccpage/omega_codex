import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.AnnihilatingPolynomials
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.InvariantBumps
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ContinuousFunctions₂ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | Continuous f}
  add_mem' := fun ha hb => Continuous.add ha hb
  zero_mem' := continuous_const
  smul_mem' := fun c _ ha => Continuous.const_smul ha c

def Eqv (χ : (Fin n → 𝕜ˣ) → ℂ) (f : GL (Fin n) 𝕜 → ℂ) : Prop :=
  ∀ (y : GL (Fin n) 𝕜) (t : Fin n → 𝕜ˣ) (g : GL (Fin n) 𝕜), Uni y → f (y * dg t * g) = χ t * f g

def WW (χ : (Fin n → 𝕜ˣ) → ℂ) (S : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {f | Continuous f ∧ Eqv χ f ∧ ∃ θ ∈ S, ∀ o, IsUnitaryGL o → f o = θ o}
  add_mem' := by
    rintro a b ⟨a1, a2, θ, a3, a4⟩ ⟨b1, b2, θ', b3, b4⟩
    refine ⟨a1.add b1, fun y t g hy => ?_, θ + θ', S.add_mem a3 b3, fun o ho => ?_⟩
    · simp only [Pi.add_apply, a2 y t g hy, b2 y t g hy]; ring
    · simp only [Pi.add_apply, a4 o ho, b4 o ho]
  zero_mem' := ⟨continuous_const, fun _ _ _ _ => by simp, 0, S.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨a1, a2, θ, a3, a4⟩
    refine ⟨a1.const_smul c, fun y t g hy => ?_, c • θ, S.smul_mem c a3, fun o ho => ?_⟩
    · simp only [Pi.smul_apply, a2 y t g hy, smul_eq_mul]; ring
    · simp only [Pi.smul_apply, a4 o ho]

theorem finiteDimensional_equivariantFiniteTypeFunctions (hiw : ArchimedeanWhittakerIntegrals.IwasawaDecompositionExists) (χ : (Fin n → 𝕜ˣ) → ℂ) (S : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ (WW χ S) := by
  set ρ : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ({o : GL (Fin n) 𝕜 // IsUnitaryGL o} → ℂ) :=
    { toFun := fun f o => f o.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } with hρ
  have : FiniteDimensional ℂ (S.map ρ) := inferInstance
  set r : WW χ S →ₗ[ℂ] (S.map ρ) := (ρ.comp (WW χ S).subtype).codRestrict (S.map ρ) (fun w => by
    obtain ⟨_, _, θ, h3, h4⟩ := w.2
    exact ⟨θ, h3, funext fun o => (h4 o.val o.2).symm⟩) with hr
  refine FiniteDimensional.of_injective r ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h0 : ∀ o, IsUnitaryGL o → w.val o = 0 := fun o ho => by
    have := congrArg Subtype.val hw
    exact congrFun this ⟨o, ho⟩
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨y, t, o, hy, ho, rfl⟩ := hiw 𝕜 n g
  rw [w.2.2.1 y t o hy, h0 o ho]; simp

theorem nbhd (W : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ W] (hW : ∀ f ∈ W, Continuous f) :
    ∃ U : Set (GL (Fin n) 𝕜), IsOpen U ∧ 1 ∈ U ∧ ∀ (T : (GL (Fin n) 𝕜 → ℂ) → (GL (Fin n) 𝕜 → ℂ)) (c : ℝ), 0 < c →
      (∀ (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) (δ : ℝ), Continuous f → (∀ x ∈ U, ‖f (g * x) - f g‖ ≤ δ) → ‖T f g - c * f g‖ ≤ δ * c) →
      ∀ f ∈ W, T f = 0 → f = 0 := by
  obtain ⟨s, d, b, K, hK, hb, hs, hc⟩ := coef W
  set δ : ℝ := 1 / (2 * (s.card * K + 1)) with hδ
  have hpos : 0 < 2 * ((s.card : ℝ) * K + 1) := by positivity
  have hδ0 : 0 < δ := by positivity
  refine ⟨{x | ∀ g ∈ s, ∀ a, ‖b a (g * x) - b a g‖ < δ}, ?_, ?_, ?_⟩
  · simp only [Set.ofPred_forall]
    refine isOpen_biInter_finset fun g _ => isOpen_iInter_of_finite fun a => ?_
    exact isOpen_lt ((((hW _ (hb a)).comp (continuous_const.mul continuous_id)).sub continuous_const).norm) continuous_const
  · intro g _ a; simpa using hδ0
  · intro T c hc0 hT f hf hTf
    set m : ℝ := ∑ g ∈ s, ‖f g‖ with hm
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    obtain ⟨cf, e1, e2⟩ := hc f hf m hm0 fun x hx => Finset.single_le_sum (f := fun g => ‖f g‖) (fun _ _ => norm_nonneg _) hx
    have hg : ∀ g ∈ s, ‖f g‖ ≤ δ * (K * m) := by
      intro g hg
      have h1 := hT f g (δ * (K * m)) (hW f hf) (fun x hx => by
        have : f (g * x) - f g = ∑ a, cf a * (b a (g * x) - b a g) := by
          conv_lhs => rw [e1]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        rw [this]
        calc ‖∑ a, cf a * (b a (g * x) - b a g)‖ ≤ ∑ a, ‖cf a‖ * δ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hx g hg a).le (norm_nonneg _)
          _ = δ * ∑ a, ‖cf a‖ := by rw [← Finset.sum_mul]; ring
          _ ≤ δ * (K * m) := by gcongr)
      rw [hTf] at h1
      simp only [Pi.zero_apply, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le] at h1
      have : c * ‖f g‖ ≤ c * (δ * (K * m)) := by linarith
      exact le_of_mul_le_mul_left this hc0
    have hm2 : m ≤ s.card * (δ * (K * m)) := by
      calc m ≤ ∑ _g ∈ s, δ * (K * m) := Finset.sum_le_sum hg
        _ = _ := by simp
    have hm3 : s.card * (δ * (K * m)) ≤ m / 2 := by
      have : (s.card : ℝ) * K * δ ≤ 1 / 2 := by
        rw [hδ, mul_one_div, div_le_iff₀ hpos]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hK]
      calc s.card * (δ * (K * m)) = ((s.card : ℝ) * K * δ) * m := by ring
        _ ≤ 1 / 2 * m := by gcongr
        _ = m / 2 := by ring
    have hm4 : m = 0 := by linarith
    refine hs f hf fun x hx => ?_
    have : ‖f x‖ ≤ m := Finset.single_le_sum (f := fun g => ‖f g‖) (fun _ _ => norm_nonneg _) hx
    exact norm_le_zero_iff.1 (hm4 ▸ this)

end GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
