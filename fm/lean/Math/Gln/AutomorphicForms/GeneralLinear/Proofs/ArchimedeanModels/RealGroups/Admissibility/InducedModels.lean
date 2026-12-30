import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.EquivariantFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (extendByZero_of_isUnit extendByZero_eq_zero_of_not_isUnit₂ continuous_of_smoothAt_id)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem core (hiw : ArchimedeanWhittakerIntegrals.IwasawaDecompositionExists) (χ : (Fin n → 𝕜ˣ) → ℂ) (S : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ S]
    (T E : (GL (Fin n) 𝕜 → ℂ) → (GL (Fin n) 𝕜 → ℂ))
    (hTc : ∀ f, Continuous f → Continuous (T f))
    (hTa : ∀ f f', Continuous f → Continuous f' → T (f + f') = T f + T f')
    (hTs : ∀ (a : ℂ) f, T (a • f) = a • T f)
    (hTe : ∀ f, Eqv χ f → Eqv χ (T f))
    (hEc : ∀ f, Continuous f → Continuous (E f))
    (hEe : ∀ f, Eqv χ f → Eqv χ (E f))
    (hES : ∀ f, Continuous f → ∃ θ ∈ S, ∀ o, IsUnitaryGL o → E f o = θ o)
    (hTE : ∀ f, Continuous f → T (E f) = E (T f))
    (hinj : ∀ f ∈ WW χ S, T f = 0 → f = 0) :
    ∃ q : ℂ[X], q.eval 0 ≠ 0 ∧ ∀ f, Continuous f → Eqv χ f → ∀ g, ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * (T^[m] (E f)) g = 0 := by
  set TA : ContinuousFunctions₂ n 𝕜 →ₗ[ℂ] ContinuousFunctions₂ n 𝕜 :=
    { toFun := fun f => ⟨T f.val, hTc _ f.2⟩
      map_add' := fun f f' => Subtype.ext (hTa _ _ f.2 f'.2)
      map_smul' := fun a f => Subtype.ext (hTs a _) } with hTA
  set WA : Submodule ℂ (ContinuousFunctions₂ n 𝕜) := (WW χ S).comap (ContinuousFunctions₂ n 𝕜).subtype with hWA
  have := finiteDimensional_equivariantFiniteTypeFunctions hiw χ S
  have fd : FiniteDimensional ℂ WA := by
    refine FiniteDimensional.of_injective (((ContinuousFunctions₂ n 𝕜).subtype.comp WA.subtype).codRestrict (WW χ S) fun c => c.2) ?_
    intro a b h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext this)
  obtain ⟨q, hq0, hq⟩ := alg TA WA fun w hw h => Subtype.ext (hinj w.val hw (congrArg Subtype.val h))
  refine ⟨q, hq0, fun f hf he g => ?_⟩
  have hit : ∀ (m : ℕ) (w : ContinuousFunctions₂ n 𝕜), ((TA ^ m) w).val = T^[m] w.val := by
    intro m
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  have hmem : ∀ (m : ℕ) (f : GL (Fin n) 𝕜 → ℂ) (hf : Continuous f), Eqv χ f → (TA ^ m) ⟨E f, hEc f hf⟩ ∈ WA := by
    intro m
    induction m with
    | zero => intro f hf he; exact ⟨hEc f hf, hEe f he, hES f hf⟩
    | succ m ih =>
      intro f hf he
      rw [pow_succ, Module.End.mul_apply]
      have : TA ⟨E f, hEc f hf⟩ = ⟨E (T f), hEc _ (hTc f hf)⟩ := Subtype.ext (hTE f hf)
      rw [this]
      exact ih _ (hTc f hf) (hTe f he)
  have h1 := hq ⟨E f, hEc f hf⟩ fun m => hmem m f hf he
  have h2 := congrFun (congrArg Subtype.val h1) g
  rw [Submodule.coe_sum, Finset.sum_apply] at h2
  simpa [hit] using h2

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma IG_add_of_igc (μ : Measure 𝕜) {F F' : GL (Fin n) 𝕜 → ℂ} (h : IGc μ F) (h' : IGc μ F') : GeneralLinearIntegral μ (fun x => F x + F' x) = GeneralLinearIntegral μ F + GeneralLinearIntegral μ F' := by
  unfold GeneralLinearIntegral
  unfold IGc at h h'
  rw [← integral_add h h']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

lemma groupIntegral_const_mul (μ : Measure 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => c * F x) = c * GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : IsUnit (of x)
  · simp only [extendByZero_of_isUnit _ hx]; ring
  · simp only [extendByZero_eq_zero_of_not_isUnit₂ _ hx]; simp

theorem main : ArchimedeanWhittakerIntegrals.IwasawaDecompositionExists → InvariantBumpExists → BumpCommutesWithIsotypicMean → BumpOperatorApproximatesScalar → PrincipalSeriesIsotypicAnnihilator := by
  intro hiw hB hG hP 𝕜 _ _ _ μ n ν L S ε hμ hν hL hfd hε hS
  set χ : (Fin n → 𝕜ˣ) → ℂ := fun t => ∏ i : Fin n, ArchimedeanWhittaker.ch (L.getD i 0) (t i) * mp (t i).val (((n : ℂ) - 1) / 2 - i.val) with hχ
  have := finiteDimensional_equivariantFiniteTypeFunctions hiw χ S
  obtain ⟨U, hU, h1U, hinj⟩ := nbhd (WW χ S) fun f hf => hf.1
  obtain ⟨β, hβ, hcj, hsup⟩ := hB 𝕜 n U hU h1U
  obtain ⟨c, hc, hPc⟩ := hP 𝕜 μ n β hμ hβ
  set T := ArchimedeanModels.Rb μ (MonoidHom.id (GL (Fin n) 𝕜)) (fun x => (β x.val : ℂ)) with hT
  set E := ArchimedeanModels.eK ν (MonoidHom.id (GL (Fin n) 𝕜)) ε with hE
  have G := fun f (hf : Continuous f) => hG 𝕜 μ n ν β ε f hμ hν hβ hcj hε hf
  obtain ⟨q, hq0, hq⟩ := core hiw χ S T E (fun f hf => (G f hf).1)
    (fun f f' hf hf' => by
      funext g
      simp only [hT, ArchimedeanModels.Rb, Pi.add_apply, mul_add, MonoidHom.id_apply]
      exact IG_add_of_igc μ ((G f hf).2.2.1 g) ((G f' hf').2.2.1 g))
    (fun a f => by
      funext g
      simp only [hT, ArchimedeanModels.Rb, Pi.smul_apply, smul_eq_mul, MonoidHom.id_apply]
      rw [← groupIntegral_const_mul]
      congr 1; funext x; ring)
    (fun f he y t g hy => by
      simp only [hT, ArchimedeanModels.Rb, MonoidHom.id_apply]
      rw [← groupIntegral_const_mul]
      congr 1; funext x
      rw [mul_assoc (y * dg t) g x, he y t _ hy]; ring)
    (fun f hf => (G f hf).2.1)
    (fun f he y t g hy => by
      simp only [hE, ArchimedeanModels.eK, MonoidHom.id_apply]
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_assoc (y * dg t) g x, he y t _ hy]; ring)
    (fun f hf => by
      obtain ⟨θ, h1, h2⟩ := hS f hf
      exact ⟨θ, h1, fun o ho => by simpa [hE, ArchimedeanModels.eK] using h2 o ho⟩)
    (fun f hf => funext fun g => (G f hf).2.2.2 g)
    (hinj T c hc fun f g δ hf h => hPc f g δ hf fun x hx => h x (hsup x hx))
  refine ⟨β, q, hβ, hcj, hq0, fun f hf g => ?_⟩
  exact hq f (continuous_of_smoothAt_id hf.1) hf.2 g

end GeneralLinearForms.Proofs₂.AdmissibilityInducedModels
