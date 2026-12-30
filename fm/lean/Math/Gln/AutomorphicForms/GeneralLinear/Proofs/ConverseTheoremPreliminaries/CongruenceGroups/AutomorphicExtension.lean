import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerSumBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumExpansion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {T : Finset (Pl k)} {M : (Ad k)ˣ}

theorem congruent_of_localComponent_eq {g h : G k n} (e : ∀ v ∈ T, gv v g = gv v h) (hg : Cong T M g) : Cong T M h := by
  intro v hv
  rw [← e v hv]; exact hg v hv

theorem phi_ex (hw : CongruenceSubgroupWeakApproximation) (u : G k n → ℂ)
    (hK : ∀ δ, Cong T M (rat δ : G k n) → ∀ x, u (rat δ * x) = u x) :
    ∃ Φ : G k n → ℂ, ∀ g γ, Cong T M (rat γ * g) → Φ g = u (rat γ * g) := by
  obtain ⟨-, -, h⟩ := hw k n T M
  refine ⟨fun g => u (rat (h g).1.choose * g), fun g γ hγ => ?_⟩
  have h0 := (h g).1.choose_spec
  set γ0 := (h g).1.choose
  have e : (rat (γ0 * γ⁻¹) : G k n) = (rat γ0 * g) * (rat γ * g)⁻¹ := by
    rw [map_mul, map_inv]; group
  have hP : Cong T M (rat (γ0 * γ⁻¹) : G k n) := by
    rw [e]; exact ((h _).2 h0).2 _ ((h _).2 hγ).1
  have := hK _ hP (rat γ * g)
  rw [e, inv_mul_cancel_right] at this
  exact this

section
variable (hw : CongruenceSubgroupWeakApproximation) {u Φ : G k n → ℂ} (hΦ : ∀ g γ, Cong T M (rat γ * g) → Φ g = u (rat γ * g))
include hw hΦ

theorem phi_inv : IsInvariantRationalUnipotentFromRow n Φ := by
  intro γ g _
  obtain ⟨γ', h'⟩ := ((hw k n T M).2.2 (rat γ * g)).1
  rw [hΦ _ γ' h', hΦ g (γ' * γ) (by rw [map_mul, mul_assoc]; exact h'), map_mul, mul_assoc]

theorem phi_cont (hu : Continuous u) : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨γ, hγ⟩ := ((hw k n T M).2.2 g).1
  have hc : Continuous fun x : G k n => rat γ * x := continuous_const.mul continuous_id
  have ho : IsOpen {x : G k n | Cong T M (rat γ * x)} := (hw k n T M).1.isOpen.preimage hc
  have : Φ =ᶠ[𝓝 g] fun x => u (rat γ * x) := by
    filter_upwards [ho.mem_nhds hγ] with x hx using hΦ x γ hx
  exact (hu.comp hc).continuousAt.congr this.symm

theorem exists_polynomial_growth_extension (hb : St_base) (hu : ∀ x : G k n, ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin n) (EE k), ‖u (jE y * x)‖ ≤ C * nm y ^ r)
    (x : G k n) : ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin n) (EE k), ‖Φ (jE y * x)‖ ≤ C * (‖y.val‖ + ‖y.inv‖) ^ r := by
  have A := hb.cmp k n
  obtain ⟨γ, hγ⟩ := ((hw k n T M).2.2 x).1
  obtain ⟨C, r, h⟩ := hu (rat γ * x)
  set c : GL (Fin n) (EE k) := glInfiniteComponent (rat γ : G k n)
  refine ⟨|C| * (‖c.val‖ * ‖c.inv‖) ^ r, r, fun y => ?_⟩
  have e : (rat γ : G k n) * (jE y * x) = jE (c * y * c⁻¹) * (rat γ * x) := by
    apply A.ext
    · simp only [map_mul, (A.jE _).1]
      show c * (y * glInfiniteComponent x) = c * y * c⁻¹ * (c * glInfiniteComponent x)
      group
    · intro v; simp only [map_mul, (A.jE _).2 v, one_mul]
  have h2 : Cong T M (rat γ * (jE y * x)) := by
    refine congruent_of_localComponent_eq (fun v _ => ?_) hγ
    simp only [map_mul, (A.jE _).2 v, one_mul]
  rw [hΦ _ γ h2, e]
  have n1 : ‖(c * y * c⁻¹).val‖ ≤ ‖c.val‖ * ‖c.inv‖ * ‖y.val‖ := by
    have : (c * y * c⁻¹).val = c.val * y.val * c.inv := rfl
    rw [this]
    calc _ ≤ ‖c.val * y.val‖ * ‖c.inv‖ := norm_mul_le _ _
      _ ≤ ‖c.val‖ * ‖y.val‖ * ‖c.inv‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := by ring
  have n2 : ‖(c * y * c⁻¹).inv‖ ≤ ‖c.val‖ * ‖c.inv‖ * ‖y.inv‖ := by
    have : (c * y * c⁻¹).inv = c.val * y.inv * c.inv := by
      have : (c * y * c⁻¹)⁻¹ = c * y⁻¹ * c⁻¹ := by group
      exact congrArg Units.val this
    rw [this]
    calc _ ≤ ‖c.val * y.inv‖ * ‖c.inv‖ := norm_mul_le _ _
      _ ≤ ‖c.val‖ * ‖y.inv‖ * ‖c.inv‖ := by gcongr; exact norm_mul_le _ _
      _ = _ := by ring
  have n3 : nm (c * y * c⁻¹) ≤ ‖c.val‖ * ‖c.inv‖ * (‖y.val‖ + ‖y.inv‖) := by
    unfold nm; linarith
  have n0 : 0 ≤ nm (c * y * c⁻¹) := by unfold nm; positivity
  calc _ ≤ C * nm (c * y * c⁻¹) ^ r := h _
    _ ≤ |C| * nm (c * y * c⁻¹) ^ r := by gcongr; exact le_abs_self C
    _ ≤ |C| * (‖c.val‖ * ‖c.inv‖ * (‖y.val‖ + ‖y.inv‖)) ^ r := by gcongr
    _ = _ := by rw [mul_pow]; ring
end

end GeneralLinearForms.Proofs₂.PoincareSumExpansion
