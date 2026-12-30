import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AlmostEverywhereNonzero

open NumberField RamanujanSelberg Matrix MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {m : ℕ}

theorem unipotent_arch_embedding {y : GL (Fin m) (EE k)} (h : Uni y) : Uni (jE y : G k m) := fun a b c => by
  simp only [jE, emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, h a b c, Matrix.one_apply,
    sub_self, map_zero, add_zero]

theorem gP_map_mul (A : UniformInfinitePlaces k 𝕜 ι) (x y : GL (Fin m) (EE k)) : gP A (x * y) = gP A x * gP A y :=
  funext fun i => map_mul (A.gI i) x y

theorem gPQ (A : UniformInfinitePlaces k 𝕜 ι) (hs : Function.Surjective (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜)) (v : ι → GL (Fin m) 𝕜) :
    gP A (gQ A v) = v := Function.rightInverse_invFun hs v
theorem gQP (A : UniformInfinitePlaces k 𝕜 ι) (hi : Function.Injective (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜)) (x : GL (Fin m) (EE k)) :
    gQ A (gP A x) = x := Function.leftInverse_invFun hi x
theorem assembleComponents_mul (A : UniformInfinitePlaces k 𝕜 ι) (hb : Function.Bijective (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜)) (u v : ι → GL (Fin m) 𝕜) :
    gQ A (u * v) = gQ A u * gQ A v := by
  apply hb.1
  rw [gP_map_mul, gPQ A hb.2, gPQ A hb.2, gPQ A hb.2]

def Adm (M : (Ad k)ˣ) (F : G k m → ℝ≥0∞) : Prop := Measurable F ∧ IsInvariantUnipotentTrivialColumns 0 F ∧
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ) ∧
  ∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * σ) = F (jE x)

variable [AdeleTopologyProperties k] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem nN_meas : Measurable (nN : ({p : Fin m × Fin m // p.1 < p.2} → 𝕜) → GL (Fin m) 𝕜) := by
  unfold nN
  refine gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_)
  by_cases h1 : a = b
  · simp only [if_pos h1]; exact measurable_const
  · by_cases h2 : a < b
    · simp only [if_neg h1, dif_pos h2]; exact measurable_pi_apply _
    · simp only [if_neg h1, dif_neg h2]; exact measurable_const

theorem key (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ)
    (hb : Function.Bijective (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜))
    (gc : Continuous (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜))
    (gU : ∀ x : GL (Fin m) (EE k), Uni x ↔ ∀ i, Uni (A.gI i x))
    (lam ni : Measure (GL (Fin m) (EE k)))
    (hU : ∀ (F : G k m → ℝ≥0∞) (θ : GL (Fin m) (EE k) → ℝ≥0∞) (c : ℝ≥0∞), Measurable F → Measurable θ → IsInvariantUnipotentTrivialColumns 0 F →
      (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ) →
      (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * σ) = F (jE x)) →
      (∀ x, ∫⁻ u, θ (u * x) ∂ni = c) → c * ∫⁻ g, F g ∂qm k m 0 = ∫⁻ x, F (jE x) * θ x ∂lam)
    (c₁ : ℝ≥0∞) (hc₁ : ni.map (gP A) = c₁ • (Measure.pi fun _ : ι => Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ).map fun u i => nN (u i))
    (c₂ : ℝ) (hc₂ : lam.map (gP A) = ENNReal.ofReal c₂ • Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m)
    (θ₀ : GL (Fin m) 𝕜 → ℝ≥0∞) (mθ : Measurable θ₀)
    (θ1 : ∀ g, ∫⁻ u, θ₀ (nN u * g) ∂(Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) = 1)
    (c₃ : ℝ) (hI : ∀ (θ : GL (Fin m) 𝕜 → ℝ≥0∞) (Φ : (ι → GL (Fin m) 𝕜) → ℝ≥0∞), Measurable θ →
      (∀ g, ∫⁻ u, θ (nN u * g) ∂(Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) = 1) → Measurable Φ →
      (∀ u v, (∀ i, Uni (u i)) → Φ (u * v) = Φ v) → ∫⁻ v, Φ v * ∏ i, θ (v i) ∂(Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m) =
      ENNReal.ofReal c₃ * ∫⁻ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), Φ (fun i => tk (p i)) * ∏ i, dl (p i)
        ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)))
    (F : G k m → ℝ≥0∞) (hF : Adm M F) :
    c₁ * ∫⁻ g, F g ∂qm k m 0 = ∫⁻ x, F (jE x) * ∏ i, θ₀ (A.gI i x) ∂lam ∧
    (Measurable (fun v => F (jE (gQ A v))) → c₁ * ∫⁻ g, F g ∂qm k m 0 = ENNReal.ofReal c₂ * (ENNReal.ofReal c₃ *
      ∫⁻ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), F (jE (gQ A fun i => tk (p i))) * ∏ i, dl (p i)
        ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)))) := by
  obtain ⟨F1, F2, F3, F4⟩ := hF
  have gm' : Measurable (gP A : GL (Fin m) (EE k) → ι → GL (Fin m) 𝕜) := gc.measurable
  have gi : ∀ i, Measurable fun x : GL (Fin m) (EE k) => A.gI i x := fun i => (measurable_pi_apply i).comp gm'
  have hθm : Measurable fun x : GL (Fin m) (EE k) => ∏ i, θ₀ (A.gI i x) :=
    Finset.measurable_prod _ fun i _ => mθ.comp (gi i)
  have hθ1 : ∀ x : GL (Fin m) (EE k), ∫⁻ u, ∏ i, θ₀ (A.gI i (u * x)) ∂ni = c₁ := by
    intro x
    have hm1 : Measurable fun v : ι → GL (Fin m) 𝕜 => ∏ i, θ₀ (v i * A.gI i x) :=
      Finset.measurable_prod _ fun i _ => mθ.comp ((measurable_pi_apply i).mul_const _)
    have hm2 : Measurable fun (u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜) (i : ι) => (nN (u i) : GL (Fin m) 𝕜) :=
      measurable_pi_lambda fun i => nN_meas.comp (measurable_pi_apply i)
    have e1 : ∫⁻ u, ∏ i, θ₀ (A.gI i (u * x)) ∂ni = ∫⁻ v, ∏ i, θ₀ (v i * A.gI i x) ∂(ni.map (gP A)) := by
      rw [lintegral_map hm1 gm']
      refine lintegral_congr fun u => ?_
      simp only [gP, map_mul]
    rw [e1, hc₁, lintegral_smul_measure, lintegral_map hm1 hm2,
      lint_pi' (Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) ι (fun i u => θ₀ (nN u * A.gI i x))
        (fun i => mθ.comp (nN_meas.mul_const _))]
    simp [θ1]
  have h1 := hU F (fun x => ∏ i, θ₀ (A.gI i x)) c₁ F1 hθm F2 F3 F4 hθ1
  refine ⟨h1, fun hΦ => ?_⟩
  rw [h1]
  have hm3 : Measurable fun v : ι → GL (Fin m) 𝕜 => F (jE (gQ A v)) * ∏ i, θ₀ (v i) :=
    hΦ.mul (Finset.measurable_prod _ fun i _ => mθ.comp (measurable_pi_apply i))
  have e2 : ∫⁻ x, F (jE x) * ∏ i, θ₀ (A.gI i x) ∂lam = ∫⁻ v, F (jE (gQ A v)) * ∏ i, θ₀ (v i) ∂(lam.map (gP A)) := by
    rw [lintegral_map hm3 gm']
    refine lintegral_congr fun x => ?_
    rw [gQP A hb.1]; rfl
  rw [e2, hc₂, lintegral_smul_measure, smul_eq_mul, hI θ₀ (fun v => F (jE (gQ A v))) mθ θ1 hΦ]
  intro u v hu
  have hz : IsUnipotentTrivialColumns₂ 0 (jE (gQ A u) : G k m) := by
    refine ⟨unipotent_arch_embedding ((gU _).2 fun i => ?_), fun _ b h => absurd h (Nat.not_lt_zero _)⟩
    have := congrFun (gPQ A hb.2 u) i
    rw [show A.gI i (gQ A u) = gP A (gQ A u) i from rfl, this]; exact hu i
  show F (jE (gQ A (u * v))) = F (jE (gQ A v))
  rw [assembleComponents_mul A hb, map_mul, F2 _ _ hz]

end GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral
