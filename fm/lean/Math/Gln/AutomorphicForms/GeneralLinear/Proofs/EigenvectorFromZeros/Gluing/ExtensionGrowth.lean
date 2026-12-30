import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.ExtensionLevel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem cF (A : AdelicGLComponentProperties k (m + 1)) (X : Dat k m) (hc : ContinuousOn X.B (SmallerGroupLocus X.S)) (g o : G k (m + 1)) (ho : Ofs X.S o) :
    Continuous fun g' : G k (m + 1) => X.B (o * jE (glInfiniteComponent (g⁻¹ * g'))) := by
  have h1 : Continuous fun g' : G k (m + 1) => o * jE (glInfiniteComponent (g⁻¹ * g')) :=
    (continuous_const_mul o).comp (A.cont.2.1.comp (A.cont.1.comp (continuous_const_mul g⁻¹)))
  refine hc.comp_continuous h1 fun x => ?_
  refine mem_YH_of_ofs fun u hu => ?_
  rw [map_mul, ho u hu, (A.jE _).2 u, mul_one]

theorem cT (A : AdelicGLComponentProperties k (m + 1)) (M : (Ad k)ˣ) (g : G k (m + 1)) : ∀ᶠ g' in 𝓝 g, Near Set.univ 1 M (g⁻¹ * g') := by
  exact ((continuous_const_mul (g⁻¹ : G k (m + 1))).tendsto' g 1 (inv_mul_cancel g)).eventually (A.opn 1 M one_pos)

theorem cont (A : AdelicGLComponentProperties k (m + 1)) (X : Dat k m) (hw : CongruenceSubgroupWeakApproximation) {Φ' : G k (m + 1) → ℂ}
    (hΦ : ∀ g γ, Cong X.S X.M (rat γ * g) → Φ' g = X.B (off A X.S (rat γ * g)))
    (hb : X.Bas) (hI : ∀ x : G k (m + 1), gv X.v x = 1 → (∀ g, X.Φ (g * x) = X.Φ g) → ∀ g, X.B (g * x) = X.B g)
    (hc : ContinuousOn X.B (SmallerGroupLocus X.S)) : Continuous Φ' := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨o, ho, h⟩ := tr A X hw hΦ g
  have : Φ' =ᶠ[𝓝 g] fun g' => X.B (o * jE (glInfiniteComponent (g⁻¹ * g'))) := by
    filter_upwards [cT A X.M g] with g' hy'
    rw [← B_off A X hb hI hy'.2.2, ← h _ (fun v _ => hy'.2.2 v), mul_inv_cancel_left]
  exact (cF A X hc g o ho).continuousAt.congr this.symm

theorem tr0 (A : AdelicGLComponentProperties k (m + 1)) (X : Dat k m) (hw : CongruenceSubgroupWeakApproximation) {Φ' : G k (m + 1) → ℂ}
    (hΦ : ∀ g γ, Cong X.S X.M (rat γ * g) → Φ' g = X.B (off A X.S (rat γ * g))) (g : G k (m + 1)) :
    ∃ o, Ofs X.S o ∧ Φ' g = X.B o ∧ ∀ z, Cong X.S X.M z → Φ' (g * z) = X.B (o * off A X.S z) := by
  obtain ⟨o, ho, h⟩ := tr A X hw hΦ g
  have e0 := h 1 (hw k (m + 1) X.S X.M).2.1
  rw [mul_one, off_id A (fun u _ => map_one _), mul_one] at e0
  exact ⟨o, ho, e0, h⟩

theorem growth_bound (A : AdelicGLComponentProperties k (m + 1)) (X : Dat k m) (hw : CongruenceSubgroupWeakApproximation) {Φ' : G k (m + 1) → ℂ}
    (hΦ : ∀ g γ, Cong X.S X.M (rat γ * g) → Φ' g = X.B (off A X.S (rat γ * g)))
    (hB : ∀ g₀, Ofs X.S g₀ → ∀ (ν : ℕ) (b : ℝ), ∃ (C : ℝ) (r : ℕ), ∀ (y : GL (Fin (m + 1)) (EE k)) (h : G k m), lnd h ≤ b →
      ‖X.B (uh h * (jE y * g₀))‖ ≤ C * nm y ^ r * Real.exp (ν * lnd h))
    (x : G k (m + 1)) : ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin (m + 1)) (EE k), ‖Φ' (jE y * x)‖ ≤ C * nm y ^ r := by
  obtain ⟨γ, hγ⟩ := ((hw k (m + 1) X.S X.M).2.2 x).1
  obtain ⟨C, r, h'⟩ := hB (off A X.S (rat γ * x)) (offPart_trivial_on A _) 0 (lnd (1 : G k m))
  have h : ∀ y, ‖X.B (jE y * off A X.S (rat γ * x))‖ ≤ C * nm y ^ r := fun y => by
    have := h' y 1 le_rfl
    simpa using this
  set c : GL (Fin (m + 1)) (EE k) := glInfiniteComponent (rat γ : G k (m + 1))
  refine ⟨|C| * (‖c.val‖ * ‖c.inv‖) ^ r, r, fun y => ?_⟩
  have e : (rat γ : G k (m + 1)) * (jE y * x) = jE (c * y * c⁻¹) * (rat γ * x) := by
    apply A.ext
    · simp only [map_mul, (A.jE _).1]
      show c * (y * glInfiniteComponent x) = c * y * c⁻¹ * (c * glInfiniteComponent x)
      group
    · intro v; simp only [map_mul, (A.jE _).2 v, one_mul]
  have h2 : Cong X.S X.M (rat γ * (jE y * x)) := by
    refine GeneralLinearForms.Proofs₂.PoincareSumExpansion.congruent_of_localComponent_eq (fun v _ => ?_) hγ
    simp only [map_mul, (A.jE _).2 v, one_mul]
  rw [hΦ _ γ h2, e, off_mul, offPart_archEmbed]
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
  have n3 : nm (c * y * c⁻¹) ≤ ‖c.val‖ * ‖c.inv‖ * nm y := by
    unfold nm; linarith
  have n0 : 0 ≤ nm (c * y * c⁻¹) := by unfold nm; positivity
  calc _ ≤ C * nm (c * y * c⁻¹) ^ r := h _
    _ ≤ |C| * nm (c * y * c⁻¹) ^ r := by gcongr; exact le_abs_self C
    _ ≤ |C| * (‖c.val‖ * ‖c.inv‖ * nm y) ^ r := by gcongr
    _ = _ := by rw [mul_pow]; ring

end GeneralLinearForms.Proofs₂.GluingExtension
