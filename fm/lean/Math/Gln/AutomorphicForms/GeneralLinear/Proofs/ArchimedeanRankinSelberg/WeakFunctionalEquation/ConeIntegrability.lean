import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightFiniteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Units

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakEquationCone
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.RightTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem glue {O B Y : Type} [MeasurableSpace O] [MeasurableSpace B] [MeasurableSpace Y] (ν : Measure O) (π : Measure B) (M : Measure Y)
    [SFinite ν] [SFinite π] [SFinite M] (Gl : O × B → ℂ) (GR : (O × B) × Y → ℂ) (hL : Integrable Gl (ν.prod π)) (hR : Integrable GR ((ν.prod π).prod M))
    (h : ∀ o, ∫ b, Gl (o, b) ∂π = ∫ p : B × Y, GR ((o, p.1), p.2) ∂π.prod M) : ∫ x, Gl x ∂ν.prod π = ∫ y, GR y ∂(ν.prod π).prod M := by
  have mp : MeasurePreserving (MeasurableEquiv.prodAssoc (α := O) (β := B) (γ := Y)) ((ν.prod π).prod M) (ν.prod (π.prod M)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have e : GR = (fun q : O × (B × Y) => GR ((q.1, q.2.1), q.2.2)) ∘ MeasurableEquiv.prodAssoc := rfl
  have hR' : Integrable (fun q : O × (B × Y) => GR ((q.1, q.2.1), q.2.2)) (ν.prod (π.prod M)) := by
    rw [e] at hR
    exact (mp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1 hR
  have e2 : ∫ y, GR y ∂(ν.prod π).prod M = ∫ q : O × (B × Y), GR ((q.1, q.2.1), q.2.2) ∂ν.prod (π.prod M) :=
    mp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding (fun q : O × (B × Y) => GR ((q.1, q.2.1), q.2.2))
  rw [e2, integral_prod _ hL, integral_prod _ hR']
  exact integral_congr_ae (Eventually.of_forall h)

theorem prod_md_du_rpow_eq (b : Tri r → 𝕜) (h : ∀ a, b (dgT a) ≠ 0) (σ : Fin r → ℝ) : ∏ a, md (du b a).val ^ σ a = ∏ a, md (b (dgT a)) ^ σ a :=
  prod_congr rfl fun a _ => by rw [diagUnit_val_of_ne_zero b a (h a)]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_du (a : Fin r) : Measurable fun b : Tri r → 𝕜 => du b a := by
  refine measurable_comap_iff.2 ?_
  have e : (Units.val ∘ fun b : Tri r → 𝕜 => du b a) = (fun t : 𝕜 => if t = 0 then 1 else t) ∘ fun b : Tri r → 𝕜 => b (dgT a) := by
    funext b
    simp only [Function.comp, ArchimedeanRankinSelberg.du]
    split_ifs <;> rfl
  rw [e]
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id).comp (measurable_pi_apply _)

theorem measurable_of_decayKernel (K : 𝕜ˣ → ℂ) (hK : IsRapidDecayAtZeroAndInfinity K) : Measurable K := by
  have := UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  exact hK.1.measurable

section abs
variable {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (U : Ω → ℂ) (D : Ω → (Tri r → 𝕜)) (hD : Measurable D)
  (hU0 : ∀ ω a, D ω (dgT a) = 0 → U ω = 0)
include hU0

theorem swapσ (σ : Fin r → ℝ) (ω : Ω) : U ω * ((∏ a, md (du (D ω) a).val ^ σ a : ℝ) : ℂ) = U ω * ((∏ a, md (D ω (dgT a)) ^ σ a : ℝ) : ℂ) := by
  by_cases h : ∀ a, D ω (dgT a) ≠ 0
  · rw [prod_md_du_rpow_eq _ h]
  · push Not at h
    obtain ⟨a, ha⟩ := h
    rw [hU0 ω a ha, zero_mul, zero_mul]

include hD
theorem intΦ (s : ℝ) (hI : Integrable (fun ω => U ω * ((∏ a, md (D ω (dgT a)) ^ s : ℝ) : ℂ)) m) (Φ : Ω → ℂ) (hΦ : Measurable Φ) (C : ℝ)
    (hb : ∀ ω, ‖Φ ω‖ ≤ C * ∏ a, md (du (D ω) a).val ^ s) : Integrable (fun ω => U ω * Φ ω) m := by
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  set P : Ω → ℂ := fun ω => ((∏ a, md (D ω (dgT a)) ^ s : ℝ) : ℂ) with hP
  have hPm : Measurable P := Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => (h2.comp ((measurable_pi_apply _).comp hD)).pow_const _)
  have eU : U = fun ω => (U ω * P ω) * (P ω)⁻¹ := by
    funext ω
    by_cases h : ∀ a, D ω (dgT a) ≠ 0
    · have : P ω ≠ 0 := by
        simp only [hP]
        exact_mod_cast (prod_pos fun a _ => Real.rpow_pos_of_pos (md_pos (h a)) _).ne'
      field_simp
    · push Not at h
      obtain ⟨a, ha⟩ := h
      rw [hU0 ω a ha]; simp
  have hUm : AEStronglyMeasurable U m := by
    rw [eU]; exact hI.aestronglyMeasurable.mul hPm.inv.aestronglyMeasurable
  refine Integrable.mono' (hI.norm.const_mul C) (hUm.mul hΦ.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  rw [norm_mul, ← swapσ U D hU0 (fun _ => s) ω, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (prod_nonneg fun a _ => Real.rpow_nonneg (modulus_nonneg_rclike _) _)]
  calc _ ≤ ‖U ω‖ * (C * ∏ a, md (du (D ω) a).val ^ s) := mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)
    _ = _ := by ring

theorem integrable_mul_prod_decayKernel (s : ℝ) (hI : Integrable (fun ω => U ω * ((∏ a, md (D ω (dgT a)) ^ s : ℝ) : ℂ)) m) (K : Fin r → 𝕜ˣ → ℂ) (hK : ∀ i, IsRapidDecayAtZeroAndInfinity (K i)) :
    Integrable (fun ω => U ω * ∏ i, K i (du (D ω) i)) m := by
  choose C hC using fun i => (hK i).2 s
  refine intΦ m U D hD hU0 s hI _ (Finset.measurable_prod _ fun i _ => (measurable_of_decayKernel _ (hK i)).comp ((measurable_du i).comp hD)) (∏ i, C i) fun ω => ?_
  rw [norm_prod, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hC i _

theorem integrable_mul_decayKernel_prod (s : ℝ) (hI : Integrable (fun ω => U ω * ((∏ a, md (D ω (dgT a)) ^ s : ℝ) : ℂ)) m) (K : 𝕜ˣ → ℂ) (hK : IsRapidDecayAtZeroAndInfinity K) :
    Integrable (fun ω => U ω * K (∏ i, du (D ω) i)) m := by
  obtain ⟨C, hC⟩ := hK.2 s
  have := UnitsHaarMeasure.borel₂ (𝕜 := 𝕜)
  have : SecondCountableTopology 𝕜ˣ := Units.isEmbedding_val₀.secondCountableTopology
  refine intΦ m U D hD hU0 s hI _ ((measurable_of_decayKernel _ hK).comp (Finset.measurable_prod _ fun i _ => (measurable_du i).comp hD)) C fun ω => ?_
  refine (hC _).trans (le_of_eq ?_)
  rw [Units.coe_prod, modulus_finset_prod, Real.finsetProd_rpow _ _ fun i _ => modulus_nonneg_rclike _]

end abs

end GeneralLinearForms.Proofs₂.WeakEquationCone
