import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.LocalMonomial
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem int_prod' {V : Type} {G : V → Type} [∀ v, MeasurableSpace (G v)] (hμ : ∀ v, Measure (G v))
    [∀ v, IsProbabilityMeasure (hμ v)] (P : Finset V) (u : (v : P) → G v → ℂ) (hu : ∀ v, Measurable (u v)) :
    ∫ g, ∏ v : P, u v (g v) ∂Measure.infinitePi hμ = ∏ v : P, ∫ y, u v y ∂hμ v := by
  have hm : AEStronglyMeasurable (fun y : (v : P) → G v => ∏ v : P, u v (y v)) (Measure.pi fun v : P => hμ v) :=
    Measurable.aestronglyMeasurable (Finset.measurable_prod _ fun v _ => (hu v).comp (measurable_pi_apply v))
  exact (integral_restrict_infinitePi hμ hm).trans (integral_fintype_prod_eq_prod _)

theorem norm_localFactorOnLocalGroup_le (n : ℕ) (sp : Prop) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c : PlaceSide sp → ℕ+ → ℂ)
    (hc : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖) (g : grp n sp) :
    ‖LocalFactorOnLocalGroup n sp ζ c g‖ ≤ Real.exp ((∑' sk : PlaceSide sp × ℕ+, ‖c sk.1 sk.2‖) * (2 * n + 2) +
      ‖(∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * c (ConjugateSide sk.1) sk.2) / 2‖) := by
  unfold LocalFactorOnLocalGroup
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((norm_sub_le _ _).trans ?_))
  gcongr
  have hb : ∀ sk : PlaceSide sp × ℕ+, ‖c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g‖ ≤ ‖c sk.1 sk.2‖ * (2 * n + 2) := by
    intro sk
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_PLX_le n sp ζ hζ _ _ g) (norm_nonneg _)
  have hs : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hc.mul_right _)
  calc ‖∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g‖
      ≤ ∑' sk : PlaceSide sp × ℕ+, ‖c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' sk : PlaceSide sp × ℕ+, ‖c sk.1 sk.2‖ * (2 * n + 2) := hs.tsum_le_tsum hb (hc.mul_right _)
    _ = _ := tsum_mul_right

theorem lmono_cont (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) : Continuous (localMonomial n sp ζ ν) := by
  unfold localMonomial Finsupp.prod
  exact continuous_finsetProd _ fun sk _ => (continuous_PLX₂ n sp ζ sk.1 sk.2).pow _

theorem lmono_mem (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) :
    localMonomial n sp ζ ν ∈ LocPoly n sp ζ (localWeightedDegree ν) :=
  Submodule.subset_span ⟨ν, le_rfl, rfl⟩

theorem bdd_memLp {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℂ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem bdd_int {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℂ)
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem mono_int {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (P : Finset B.V)
    (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∈ P) (u : (v : P) → grp W.n (B.split v) → ℂ)
    (hu : ∀ v, Measurable (u v)) :
    ∫ g, mono (fun p => W.x i p g) μ * ∏ v : P, u v (g v) ∂W.μK =
      ∏ v : P, ∫ y, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) y * u v y ∂W.hμ v := by
  have := hp
  have hb : ∀ v : B.V, BorelSpace (grp W.n (B.split v)) := fun v => ⟨rfl⟩
  have e : ∀ g : W.K, mono (fun p => W.x i p g) μ * ∏ v : P, u v (g v) =
      ∏ v : P, (fun y => localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) y * u v y) (g v) := by
    intro g
    rw [mono_eq W i P μ hμ g, ← Finset.prod_coe_sort P, ← Finset.prod_mul_distrib]
  simp only [e]
  exact int_prod' W.hμ P _ fun v => (lmono_cont _ _ _ _).measurable.mul (hu v)
end ArtinGaloisProofs.FinitePlacesProduct
