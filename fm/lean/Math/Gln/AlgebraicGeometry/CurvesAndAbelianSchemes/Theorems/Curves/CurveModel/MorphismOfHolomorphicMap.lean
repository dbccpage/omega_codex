import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.Repartitions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.IsCurveOver
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.AdelicIndex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.CurveOfAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.SeparatingTranscendentalPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceExtensions.ComapValuationSubring
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.ConstantsOfRationalPlace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.IndexOfSpecialtyVanishing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.IndexOfSpecialtyFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.FiniteDimensional
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.FinitelyGeneratedOfTranscendental
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.StichtenothGenusExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.RiemannGenusStable
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.Repartitions.IndexOfSpecialtyCohomology
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlaceEvaluation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.DimensionDifferenceBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.CurveModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.PlaceEvaluation.ZeroIffOrderPositive
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannSurface.OpenPreimageEmptyOrCofinite
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.MorphismExtAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.LocalMorphismOfEvaluation
section
namespace FermatProofs.S_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg

set_option autoImplicit false

noncomputable section

open Filter Topology Set
p2m_open_scoped "Manifold FermatProofs.S_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg.Manifold ContDiff Topology"

namespace Manifold
namespace LiouvilleRemovableProof
p2m_open "Manifold"

theorem exists_analyticAt_eventuallyEq {f : ℂ → ℂ} {c : ℂ} (hf : MeromorphicAt f c)
    (h0 : 0 ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ f =ᶠ[𝓝[≠] c] G := by
  by_cases htop : meromorphicOrderAt f c = ⊤
  · refine ⟨0, analyticAt_const, ?_⟩
    exact meromorphicOrderAt_eq_top_iff.1 htop
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    have hn0 : 0 ≤ n := by
      rw [← hn] at h0
      exact_mod_cast h0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    refine ⟨fun z => (z - c) ^ (k : ℤ) • G z, ?_, hev⟩
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (k : ℤ)) c := by
      simp_rw [zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    exact h1.smul hG

theorem eventually_eventually_of_punctured {c : ℂ} {P : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] c, P z) : ∀ᶠ z in 𝓝[≠] c, ∀ᶠ z' in 𝓝 z, P z' := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h.eventually_nhds] with z hz hne
  have hne' : ∀ᶠ z' in 𝓝 z, z' ≠ c := isOpen_compl_singleton.mem_nhds hne
  filter_upwards [hz, hne'] with z' h1 h2
  exact h1 h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

abbrev φ (x : M) : PartialEquiv M ℂ := extChartAt 𝓘(ℂ, ℂ) x

abbrev ctr (x : M) : ℂ := extChartAt 𝓘(ℂ, ℂ) x x

abbrev rd (g : M → ℂ) (x : M) : ℂ → ℂ := fun z => g ((φ x).symm z)

theorem chartExpression_eq_comp (g : M → ℂ) {x y : M} {w : ℂ} (hw : (φ y).symm w ∈ (φ x).source) :
    rd g y w = rd g x (φ x ((φ y).symm w)) := by
  simp only [rd]
  rw [(φ x).left_inv hw]

theorem eventually_symm_mem_source {x y : M} {w : ℂ} (hw : w ∈ (φ y).target)
    (hx : (φ y).symm w ∈ (φ x).source) : ∀ᶠ w' in 𝓝 w, (φ y).symm w' ∈ (φ x).source :=
  (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds (extChartAt_source_mem_nhds' hx)

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

theorem analyticAt_transition (x y : M) {w : ℂ} (hw : w ∈ (φ y).target)
    (hx : (φ y).symm w ∈ (φ x).source) : AnalyticAt ℂ (φ x ∘ (φ y).symm) w := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) x y
  have hsrc : ((φ y).symm ≫ φ x).source ∈ 𝓝 w := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hw) ?_
    exact (continuousAt_extChartAt_symm'' hw).preimage_mem_nhds (extChartAt_source_mem_nhds' hx)
  exact (hcd.contDiffAt hsrc).analyticAt

theorem key (g : M → ℂ) (G : M → ℂ → ℂ) (hGan : ∀ x, AnalyticAt ℂ (G x) (ctr x))
    (hGeq : ∀ x, rd g x =ᶠ[𝓝[≠] (ctr x)] G x) (x : M) :
    (fun z => G ((φ x).symm z) (ctr ((φ x).symm z))) =ᶠ[𝓝 (ctr x)] G x := by

  have hoff : ∀ᶠ z in 𝓝[≠] (ctr x), G ((φ x).symm z) (ctr ((φ x).symm z)) = G x z := by
    have h1 := eventually_eventually_of_punctured (hGeq x)
    have h2 : ∀ᶠ z in 𝓝[≠] (ctr x), AnalyticAt ℂ (G x) z :=
      mem_nhdsWithin_of_mem_nhds (hGan x).eventually_analyticAt
    have h3 : ∀ᶠ z in 𝓝[≠] (ctr x), z ∈ (φ x).target :=
      mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds x)
    filter_upwards [h1, h2, h3] with z hz1 hz2 hzt

    set y : M := (φ x).symm z with hy
    have hysrc : y ∈ (φ x).source := (φ x).map_target hzt
    have hτ0 : (φ x ∘ (φ y).symm) (ctr y) = z := by
      show φ x ((φ y).symm (ctr y)) = z
      rw [extChartAt_to_inv, hy, (φ x).right_inv hzt]
    have hτc : ContinuousAt (φ x ∘ (φ y).symm) (ctr y) :=
      (analyticAt_transition x y (mem_extChartAt_target y)
        (by rw [extChartAt_to_inv]; exact hysrc)).continuousAt

    have hchg : rd g y =ᶠ[𝓝 (ctr y)] (G x ∘ (φ x ∘ (φ y).symm)) := by
      have hs : ∀ᶠ w in 𝓝 (ctr y), (φ y).symm w ∈ (φ x).source :=
        eventually_symm_mem_source (mem_extChartAt_target y)
          (by rw [extChartAt_to_inv]; exact hysrc)
      have hG : ∀ᶠ w in 𝓝 (ctr y), rd g x ((φ x ∘ (φ y).symm) w) = G x ((φ x ∘ (φ y).symm) w) := by
        have : ∀ᶠ w' in 𝓝 ((φ x ∘ (φ y).symm) (ctr y)), rd g x w' = G x w' := by
          rw [hτ0]; exact hz1
        exact hτc.eventually this
      filter_upwards [hs, hG] with w hw hGw
      rw [chartExpression_eq_comp g hw]
      exact hGw

    have hlim1 : Tendsto (rd g y) (𝓝[≠] (ctr y)) (𝓝 (G y (ctr y))) :=
      ((hGan y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hGeq y).symm
    have hlim2 : Tendsto (rd g y) (𝓝[≠] (ctr y)) (𝓝 (G x z)) := by
      have hc : ContinuousAt (G x ∘ (φ x ∘ (φ y).symm)) (ctr y) := by
        refine ContinuousAt.comp ?_ hτc
        rw [hτ0]; exact hz2.continuousAt
      have := hc.tendsto
      rw [Function.comp_apply, hτ0] at this
      exact (this.mono_left nhdsWithin_le_nhds).congr'
        (hchg.filter_mono nhdsWithin_le_nhds).symm
    exact tendsto_nhds_unique hlim1 hlim2

  rw [Filter.EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
  refine ⟨hoff, ?_⟩
  rw [eventually_pure, extChartAt_to_inv]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in

theorem mdifferentiableAt_of_analyticAt (gt : M → ℂ) (x : M)
    (han : AnalyticAt ℂ (fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) (extChartAt 𝓘(ℂ, ℂ) x x)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) gt x := by
  rw [mdifferentiableAt_iff]
  constructor
  · have hc : ContinuousAt ((fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) ∘ extChartAt 𝓘(ℂ, ℂ) x)
        x := han.continuousAt.comp (continuousAt_extChartAt x)
    refine hc.congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) x] with y hy
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ, ℂ) x).left_inv hy]
  · have : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) x gt =
        fun z => gt ((extChartAt 𝓘(ℂ, ℂ) x).symm z) := by
      ext z
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq]
    rw [this]
    exact han.differentiableAt.differentiableWithinAt

theorem main [CompactSpace M] [ConnectedSpace M] (g : M → ℂ)
    (hg : ∀ x, MeromorphicAt (rd g x) (ctr x)) (hg0 : ∀ x, 0 ≤ meromorphicOrderAt (rd g x) (ctr x)) :
    ∃ C : ℂ, ∀ x, rd g x =ᶠ[𝓝[≠] (ctr x)] fun _ => C := by
  choose G hGan hGeq using fun x => exists_analyticAt_eventuallyEq (hg x) (hg0 x)
  have hkey : ∀ x, (fun z => G ((φ x).symm z) (ctr ((φ x).symm z))) =ᶠ[𝓝 (ctr x)] G x :=
    key g G hGan hGeq
  have han : ∀ x, AnalyticAt ℂ (fun z => (fun y => G y (ctr y)) ((φ x).symm z)) (ctr x) := fun x =>
    (hGan x).congr (hkey x).symm

  have hmd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => G y (ctr y)) := fun x =>
    mdifferentiableAt_of_analyticAt _ x (han x)
  obtain ⟨C, hC⟩ := hmd.exists_eq_const_of_compactSpace
  refine ⟨C, fun x => ?_⟩
  have h1 : G x =ᶠ[𝓝 (ctr x)] fun _ => C := by
    filter_upwards [hkey x] with z hz
    rw [← hz]
    exact congrFun hC ((φ x).symm z)
  exact (hGeq x).trans (h1.filter_mono nhdsWithin_le_nhds)

end Manifold.LiouvilleRemovableProof

open Manifold.LiouvilleRemovableProof in

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (g : M → ℂ)
    (hg : ∀ x : M, MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hg0 : ∀ x : M, 0 ≤ meromorphicOrderAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x)) :
    ∃ C : ℂ, ∀ x : M, (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] fun _ => C :=
  main g hg hg0

end
end S_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg
end FermatProofs
end
section

open scoped Manifold ContDiff Topology

theorem Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (g : M → ℂ)
    (hg : ∀ x : M, MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hg0 : ∀ x : M, 0 ≤ meromorphicOrderAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x)) :
    ∃ C : ℂ, ∀ x : M, (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] fun _ => C := by p2m_exact_reverting @_root_.FermatProofs.S_Manifold_exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg.solution
end
section
namespace FermatProofs.S_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card

set_option autoImplicit false

noncomputable section

open Filter Topology Set
p2m_open_scoped "Manifold FermatProofs.S_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card.Manifold ContDiff Topology"

namespace Manifold
p2m_export "Manifold" "exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg"
namespace MeromorphicDimensionBoundProof
p2m_open "Manifold"

section Germs

variable {f f₁ f₂ G G₁ G₂ : ℂ → ℂ} {c : ℂ}

theorem exists_analyticAt_eventuallyEq (hf : MeromorphicAt f c) (h0 : 0 ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ f =ᶠ[𝓝[≠] c] G := by
  by_cases htop : meromorphicOrderAt f c = ⊤
  · refine ⟨0, analyticAt_const, ?_⟩
    exact meromorphicOrderAt_eq_top_iff.1 htop
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    have hn0 : 0 ≤ n := by
      rw [← hn] at h0
      exact_mod_cast h0
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨G, hG, -, hev⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    refine ⟨fun z => (z - c) ^ (k : ℤ) • G z, ?_, hev⟩
    have h1 : AnalyticAt ℂ (fun z : ℂ => (z - c) ^ (k : ℤ)) c := by
      simp_rw [zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    exact h1.smul hG

theorem apply_eq_of_eventuallyEq (h₁ : AnalyticAt ℂ G₁ c) (h₂ : AnalyticAt ℂ G₂ c)
    (h : G₁ =ᶠ[𝓝[≠] c] G₂) : G₁ c = G₂ c :=
  tendsto_nhds_unique_of_eventuallyEq (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h

abbrev wt (k : ℕ) (c : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => (z - c) ^ k * f z

theorem meromorphicAt_pow_sub (k : ℕ) (c : ℂ) : MeromorphicAt (fun z : ℂ => (z - c) ^ k) c :=
  ((analyticAt_id.sub analyticAt_const).pow k).meromorphicAt

theorem meromorphicOrderAt_pow_sub (k : ℕ) (c : ℂ) :
    meromorphicOrderAt (fun z : ℂ => (z - c) ^ k) c = (k : ℤ) := by
  refine (meromorphicOrderAt_eq_int_iff (meromorphicAt_pow_sub k c)).2 ⟨1, analyticAt_const,
    one_ne_zero, Eventually.of_forall fun z => ?_⟩
  simp [zpow_natCast]

theorem meromorphicAt_wt (k : ℕ) (hf : MeromorphicAt f c) : MeromorphicAt (wt k c f) c :=
  (meromorphicAt_pow_sub k c).mul hf

theorem meromorphicOrderAt_wt (k : ℕ) (hf : MeromorphicAt f c) :
    meromorphicOrderAt (wt k c f) c = (k : ℤ) + meromorphicOrderAt f c := by
  rw [show wt k c f = (fun z : ℂ => (z - c) ^ k) * f from rfl,
    meromorphicOrderAt_mul (meromorphicAt_pow_sub k c) hf, meromorphicOrderAt_pow_sub]

theorem le_order_iff (k : ℕ) (hf : MeromorphicAt f c) :
    ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c ↔ 0 ≤ meromorphicOrderAt (wt k c f) c := by
  rw [meromorphicOrderAt_wt k hf]
  generalize meromorphicOrderAt f c = o
  induction o using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    norm_cast
    omega

theorem exists_rep (k : ℕ) (hf : MeromorphicAt f c)
    (hk : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G :=
  exists_analyticAt_eventuallyEq (meromorphicAt_wt k hf) ((le_order_iff k hf).1 hk)

open Classical in

def lead (k : ℕ) (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  if h : ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G then h.choose c else 0

theorem lead_eq {k : ℕ} (hG : AnalyticAt ℂ G c) (heq : wt k c f =ᶠ[𝓝[≠] c] G) :
    lead k f c = G c := by
  have h : ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ wt k c f =ᶠ[𝓝[≠] c] G := ⟨G, hG, heq⟩
  rw [lead, dif_pos h]
  exact apply_eq_of_eventuallyEq h.choose_spec.1 hG (h.choose_spec.2.symm.trans heq)

theorem lead_add {k : ℕ} (h₁ : MeromorphicAt f₁ c) (hk₁ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f₁ c)
    (h₂ : MeromorphicAt f₂ c) (hk₂ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f₂ c) :
    lead k (f₁ + f₂) c = lead k f₁ c + lead k f₂ c := by
  obtain ⟨G₁, hG₁, he₁⟩ := exists_rep k h₁ hk₁
  obtain ⟨G₂, hG₂, he₂⟩ := exists_rep k h₂ hk₂
  have he : wt k c (f₁ + f₂) =ᶠ[𝓝[≠] c] (G₁ + G₂) := by
    filter_upwards [he₁, he₂] with z h1 h2
    simp only [wt, Pi.add_apply] at h1 h2 ⊢
    rw [mul_add, h1, h2]
  rw [lead_eq (hG₁.add hG₂) he, lead_eq hG₁ he₁, lead_eq hG₂ he₂, Pi.add_apply]

theorem lead_smul {k : ℕ} (a : ℂ) (h₁ : MeromorphicAt f c)
    (hk₁ : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c) :
    lead k (a • f) c = a * lead k f c := by
  obtain ⟨G, hG, he⟩ := exists_rep k h₁ hk₁
  have he' : wt k c (a • f) =ᶠ[𝓝[≠] c] (a • G) := by
    filter_upwards [he] with z h1
    simp only [wt, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]; ring
  rw [lead_eq (hG.const_smul (c := a)) he', lead_eq hG he, Pi.smul_apply, smul_eq_mul]

theorem le_order_of_lead_eq_zero {k : ℕ} (hf : MeromorphicAt f c)
    (hk : ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (h0 : lead (k + 1) f c = 0) : ((-(k : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c := by
  obtain ⟨G, hG, he⟩ := exists_rep (k + 1) hf hk
  have hGc : G c = 0 := by rw [← lead_eq hG he, h0]

  have hG₁ : AnalyticAt ℂ (dslope G c) c := by
    obtain ⟨p, hp⟩ := hG
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hfac : ∀ z, G z = (z - c) * dslope G c z := fun z => by
    have := sub_smul_dslope G c z
    rw [smul_eq_mul, hGc, sub_zero] at this
    exact this.symm

  have he' : wt k c f =ᶠ[𝓝[≠] c] dslope G c := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at he ⊢
    filter_upwards [he] with z hz hne
    have hz' := hz hne
    simp only [wt] at hz' ⊢
    rw [hfac z, pow_succ] at hz'
    have hzc : z - c ≠ 0 := sub_ne_zero.2 hne
    have : (z - c) * ((z - c) ^ k * f z) = (z - c) * dslope G c z := by
      rw [← hz']; ring
    exact mul_left_cancel₀ hzc this
  rw [le_order_iff k hf, meromorphicOrderAt_congr he']
  exact hG₁.meromorphicOrderAt_nonneg

end Germs

section Bounded

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

abbrev φ (x : M) : PartialEquiv M ℂ := extChartAt 𝓘(ℂ, ℂ) x

abbrev ctr (x : M) : ℂ := extChartAt 𝓘(ℂ, ℂ) x x

abbrev rd (ψ : M → ℂ) (x : M) : ℂ → ℂ := fun z => ψ ((φ x).symm z)

def Bdd (D : M →₀ ℕ) (ψ : M → ℂ) : Prop :=
  ∀ x : M, MeromorphicAt (rd ψ x) (ctr x) ∧
    ((-(D x : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (rd ψ x) (ctr x)

variable {D : M →₀ ℕ}

theorem Bdd.zero : Bdd D (0 : M → ℂ) := fun x => by
  refine ⟨MeromorphicAt.const 0 (ctr x), ?_⟩
  have : rd (0 : M → ℂ) x = fun _ => (0 : ℂ) := rfl
  rw [this, meromorphicOrderAt_const]
  simp

theorem Bdd.add {ψ₁ ψ₂ : M → ℂ} (h₁ : Bdd D ψ₁) (h₂ : Bdd D ψ₂) : Bdd D (ψ₁ + ψ₂) := fun x => by
  have e : rd (ψ₁ + ψ₂) x = rd ψ₁ x + rd ψ₂ x := rfl
  refine ⟨by rw [e]; exact (h₁ x).1.add (h₂ x).1, ?_⟩
  rw [e]
  exact (le_min (h₁ x).2 (h₂ x).2).trans (meromorphicOrderAt_add (h₁ x).1 (h₂ x).1)

theorem Bdd.smul {ψ : M → ℂ} (a : ℂ) (h : Bdd D ψ) : Bdd D (a • ψ) := fun x => by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact Bdd.zero x
  have e : rd (a • ψ) x = (fun _ => a) * rd ψ x := by
    funext z; simp [rd, smul_eq_mul]
  have hc : MeromorphicAt (fun _ : ℂ => a) (ctr x) := MeromorphicAt.const a _
  refine ⟨by rw [e]; exact hc.mul (h x).1, ?_⟩
  rw [e, meromorphicOrderAt_mul hc (h x).1, meromorphicOrderAt_const, if_neg ha, zero_add]
  exact (h x).2

theorem Bdd.sub {ψ₁ ψ₂ : M → ℂ} (h₁ : Bdd D ψ₁) (h₂ : Bdd D ψ₂) : Bdd D (ψ₁ - ψ₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ ψ₂]
  exact h₁.add (h₂.smul (-1))

theorem Bdd.sum {ι : Type*} (s : Finset ι) {ψ : ι → M → ℂ} (c : ι → ℂ) (h : ∀ i, Bdd D (ψ i)) :
    Bdd D (∑ i ∈ s, c i • ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Bdd.zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact ((h i).smul (c i)).add ih

theorem Bdd.of_lead_eq_zero {ψ : M → ℂ} (h : Bdd D ψ) {x₀ : M} (hx₀ : 1 ≤ D x₀)
    (h0 : lead (D x₀) (rd ψ x₀) (ctr x₀) = 0) : Bdd (D - Finsupp.single x₀ 1) ψ := by
  classical
  intro x
  refine ⟨(h x).1, ?_⟩
  rw [Finsupp.tsub_apply]
  by_cases hx : x₀ = x
  · subst hx
    rw [Finsupp.single_eq_same]
    obtain ⟨k, hk⟩ : ∃ k, D x₀ = k + 1 := ⟨D x₀ - 1, by omega⟩
    rw [hk] at h0 ⊢
    rw [Nat.add_sub_cancel]
    exact le_order_of_lead_eq_zero (h x₀).1 (by rw [← hk]; exact (h x₀).2) h0
  · rw [Finsupp.single_apply, if_neg hx, Nat.sub_zero]
    exact (h x).2

end Bounded

section Bound

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
variable [CompactSpace M] [ConnectedSpace M]

abbrev degN (D : M →₀ ℕ) : ℕ := D.sum fun _ n => n

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M]
  [ConnectedSpace M] in
theorem degN_eq_zero_iff (D : M →₀ ℕ) : degN D = 0 ↔ D = 0 := by
  constructor
  · intro h
    rw [degN, Finsupp.sum, Finset.sum_eq_zero_iff] at h
    ext x
    by_cases hx : x ∈ D.support
    · exact h x hx
    · exact Finsupp.notMem_support_iff.1 hx
  · rintro rfl; rfl

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [CompactSpace M]
  [ConnectedSpace M] in
theorem degN_sub_single {D : M →₀ ℕ} {x₀ : M} (hx₀ : 1 ≤ D x₀) :
    degN (D - Finsupp.single x₀ 1) + 1 = degN D := by
  classical
  have hle : Finsupp.single x₀ 1 ≤ D := by
    intro x
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hx₀
    · exact Nat.zero_le _
  have hD : D = (D - Finsupp.single x₀ 1) + Finsupp.single x₀ 1 := (tsub_add_cancel_of_le hle).symm
  conv_rhs => rw [hD]
  rw [degN, degN, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem base {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ) (hψ : ∀ i, Bdd 0 (ψ i))
    (hcard : 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x, rd (∑ i, c i • ψ i) x =ᶠ[𝓝[≠] (ctr x)] 0 := by
  classical
  have hconst : ∀ i, ∃ C : ℂ, ∀ x, rd (ψ i) x =ᶠ[𝓝[≠] (ctr x)] fun _ => C := fun i =>
    Manifold.exists_forall_eventuallyEq_const_of_meromorphicOrderAt_nonneg (ψ i)
      (fun x => (hψ i x).1) (fun x => by have h__af := (hψ i x).2; simp at h__af; exact h__af)
  choose C hC using hconst
  obtain ⟨i₁, i₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hcard
  by_cases h1 : C i₁ = 0
  · refine ⟨Pi.single i₁ (1 : ℂ), fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h i₁),
      fun x => ?_⟩
    have : rd (∑ i, (Pi.single i₁ (1 : ℂ) : ι → ℂ) i • ψ i) x = rd (ψ i₁) x := by
      funext z
      simp only [rd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this]
    filter_upwards [hC i₁ x] with z hz
    rw [hz, h1, Pi.zero_apply]
  · refine ⟨Pi.single i₁ (C i₂) - Pi.single i₂ (C i₁), fun h => h1 ?_, fun x => ?_⟩
    · have := congrFun h i₂
      simp only [Pi.sub_apply, Pi.single_apply, if_neg hne.symm, zero_sub,
        Pi.zero_apply, neg_eq_zero] at this
      exact this
    · have : rd (∑ i, (Pi.single i₁ (C i₂) - Pi.single i₂ (C i₁) : ι → ℂ) i • ψ i) x =
          C i₂ • rd (ψ i₁) x - C i₁ • rd (ψ i₂) x := by
        funext z
        simp only [rd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          Pi.single_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [this]
      filter_upwards [hC i₁ x, hC i₂ x] with z h₁ h₂
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₁, h₂, Pi.zero_apply]
      ring

theorem bound (n : ℕ) : ∀ (D : M →₀ ℕ), degN D = n → ∀ {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ),
    (∀ i, Bdd D (ψ i)) → n + 1 < Fintype.card ι →
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x, rd (∑ i, c i • ψ i) x =ᶠ[𝓝[≠] (ctr x)] 0 := by
  classical
  induction n with
  | zero =>
    intro D hD ι _ ψ hψ hcard
    rw [degN_eq_zero_iff] at hD
    subst hD
    exact base ψ hψ hcard
  | succ n ih =>
    intro D hD ι _ ψ hψ hcard

    obtain ⟨x₀, hx₀⟩ : ∃ x₀, 1 ≤ D x₀ := by
      by_contra hcon
      push Not at hcon
      have : D = 0 := by ext x; have := hcon x; simpa using Nat.lt_one_iff.1 this
      rw [this] at hD; simp [degN] at hD
    have hdeg' : degN (D - Finsupp.single x₀ 1) = n := by
      have := degN_sub_single hx₀
      rw [hD] at this
      omega
    let lam : ι → ℂ := fun i => lead (D x₀) (rd (ψ i) x₀) (ctr x₀)
    by_cases hall : ∀ i, lam i = 0
    ·
      exact ih _ hdeg' ψ (fun i => (hψ i).of_lead_eq_zero hx₀ (hall i)) (by omega)
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall

      let ι' := {i : ι // i ≠ i₀}
      let ψ' : ι' → M → ℂ := fun i => ψ i - (lam i / lam i₀) • ψ i₀
      have hψ' : ∀ i : ι', Bdd (D - Finsupp.single x₀ 1) (ψ' i) := by
        intro i
        have hB : Bdd D (ψ' i) := (hψ i).sub ((hψ i₀).smul _)
        refine hB.of_lead_eq_zero hx₀ ?_
        set a : ℂ := -(lam i / lam i₀) with ha
        have hm : MeromorphicAt (a • rd (ψ i₀) x₀) (ctr x₀) := (((hψ i₀).smul a) x₀).1
        have ho : ((-(D x₀ : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (a • rd (ψ i₀) x₀) (ctr x₀) :=
          (((hψ i₀).smul a) x₀).2
        have e : rd (ψ' i) x₀ = rd (ψ i) x₀ + a • rd (ψ i₀) x₀ := by
          funext z; simp [ψ', rd, smul_eq_mul, ha]; ring
        rw [e, lead_add (hψ i x₀).1 (hψ i x₀).2 hm ho, lead_smul a (hψ i₀ x₀).1 (hψ i₀ x₀).2]
        show lam i + -(lam i / lam i₀) * lam i₀ = 0
        field_simp
        ring
      have hcard' : n + 1 < Fintype.card ι' := by
        have : Fintype.card ι' = Fintype.card ι - 1 := by
          simp [ι', Fintype.card_subtype_compl]
        omega
      obtain ⟨c', hc'0, hc'⟩ := ih _ hdeg' ψ' hψ' hcard'

      let c : ι → ℂ := fun i =>
        if h : i = i₀ then -(∑ j : ι', c' j * (lam j / lam i₀)) else c' ⟨i, h⟩
      have hsum : ∑ i, c i • ψ i = ∑ j : ι', c' j • ψ' j := by

        have hL : ∑ i, c i • ψ i = c i₀ • ψ i₀ + ∑ j : ι', c' j • ψ (j : ι) := by
          rw [← Finset.add_sum_erase Finset.univ (fun i => c i • ψ i) (Finset.mem_univ i₀)]
          congr 1
          rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := fun i => i ≠ i₀)
            (fun i => by simp)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, dif_neg j.2]
        have hR : ∑ j : ι', c' j • ψ' j =
            ∑ j : ι', c' j • ψ (j : ι) + (-(∑ j : ι', c' j * (lam j / lam i₀))) • ψ i₀ := by
          simp only [ψ', smul_sub, Finset.sum_sub_distrib, smul_smul, neg_smul, Finset.sum_smul]
          abel
        rw [hL, hR, add_comm]
        simp only [c, dif_pos rfl]
      refine ⟨c, ?_, fun x => by rw [hsum]; exact hc' x⟩
      intro hc0
      apply hc'0
      funext j
      have := congrFun hc0 (j : ι)
      simp only [c, dif_neg j.2, Pi.zero_apply] at this
      exact this

end Bound

end Manifold.MeromorphicDimensionBoundProof

open Manifold.MeromorphicDimensionBoundProof in

theorem solution
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (D : M →₀ ℕ) {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ)
    (hψ : ∀ i x, MeromorphicAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hord : ∀ i x, ((-(D x : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) (extChartAt 𝓘(ℂ, ℂ) x x))
    (hcard : (D.sum fun _ n => n) + 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x : M, (fun z : ℂ => ∑ i, c i * ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] 0 := by
  obtain ⟨c, hc0, hc⟩ := bound (degN D) D rfl ψ (fun i x => ⟨hψ i x, hord i x⟩) hcard
  refine ⟨c, hc0, fun x => ?_⟩
  have : (fun z : ℂ => ∑ i, c i * ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) = rd (∑ i, c i • ψ i) x := by
    funext z
    simp [rd, Finset.sum_apply, smul_eq_mul]
  rw [this]
  exact hc x

end
end S_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card
end FermatProofs
end
section

open scoped Manifold ContDiff Topology

theorem Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [CompactSpace M] [ConnectedSpace M]
    (D : M →₀ ℕ) {ι : Type*} [Fintype ι] (ψ : ι → M → ℂ)
    (hψ : ∀ i x, MeromorphicAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      (extChartAt 𝓘(ℂ, ℂ) x x))
    (hord : ∀ i x, ((-(D x : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z : ℂ => ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z)) (extChartAt 𝓘(ℂ, ℂ) x x))
    (hcard : (D.sum fun _ n => n) + 1 < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ x : M, (fun z : ℂ => ∑ i, c i * ψ i ((extChartAt 𝓘(ℂ, ℂ) x).symm z))
      =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) x x)] 0 := by p2m_exact_reverting @_root_.FermatProofs.S_Manifold_exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none

set_option autoImplicit false
set_option maxHeartbeats 4800000

open AlgebraicCurve

theorem solution
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ConstantsAreBase K F := by

  haveI hICO : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx

  obtain ⟨t, htr_t, hfd_t, hsep_t⟩ :=
    exists_separating_transcendental_of_perfectField (K := K) (F := F) hx inferInstance
  haveI : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := hfd_t
  haveI : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F := hsep_t

  have hxIC : x ∉ (integralClosure K F).toSubring := fun h ↦ hx h.isAlgebraic

  obtain ⟨V, hICV, hxV⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure K F).toSubring) hxIC

  have hKV : ∀ a : K, (RingHom.id F) (algebraMap K F a) ∈ V := fun a ↦
    hICV (Subalgebra.algebraMap_mem (integralClosure K F) a)

  obtain ⟨v₀, -⟩ :=
    Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable (K := K) (F := F) (F' := F)
      t (RingHom.id F) V hKV ⟨x, hxV⟩

  exact constantsAreBase_of_deg_eq_one v₀ (IsCurveOver.deg_eq_one_of_isAlgClosed v₀)
end S_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one

open AlgebraicCurve

theorem AlgebraicCurve.constantsAreBase_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F] :
    ConstantsAreBase K F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists

set_option autoImplicit false
set_option maxHeartbeats 4000000

open AlgebraicCurve

theorem solution
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (Q : Place K F) :
    ∃ n : ℕ, RiemannGenusReachedAt γ ((n : ℤ) • Finsupp.single Q 1) := by
  classical
  obtain ⟨n, hn⟩ :=
    exists_indexOfSpecialty_nsmul_single_eq_zero_of_genusReached h Q
  refine ⟨n, ?_⟩
  have hidx := (indexOfSpecialty_eq_of_genusReached h
    ((n : ℤ) • Finsupp.single Q (1 : ℤ))).2
  rw [hn] at hidx
  have heq : Divisor.degree ((n : ℤ) • Finsupp.single Q (1 : ℤ)) -
      (ell ((n : ℤ) • Finsupp.single Q (1 : ℤ)) : ℤ) = γ - 1 := by
    push_cast at hidx ⊢
    linarith
  exact ⟨finiteDimensional_lSpace _, heq, h.isMax⟩
end S_AlgebraicCurve_exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists
end FermatProofs
end
section

theorem AlgebraicCurve.exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (Q : Place K F) :
    ∃ n : ℕ, RiemannGenusReachedAt γ ((n : ℤ) • Finsupp.single Q 1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
attribute [-instance] AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec
attribute [-simp] AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false
set_option maxHeartbeats 4800000

open AlgebraicCurve

theorem solution
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ell (0 : Divisor K F) = 1 ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - functionFieldGenus K F := by
  classical

  haveI hICO : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have hC : ConstantsAreBase K F := constantsAreBase_of_isAlgClosed_of_transcendental x hx
  haveI hEFT : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional hx inferInstance
  have hell0 : ell (0 : Divisor K F) = 1 := ell_zero_eq_one_of_constantsAreBase hC
  refine ⟨hell0, ?_⟩

  obtain ⟨hNon, hFD, γ, D₀, hRGA⟩ := stichtenothGenusExists_of_isCurveOver hC
  haveI : Nonempty (Place K F) := hNon
  haveI : FiniteDimensional K ↥(LSpace (0 : Divisor K F)) := hFD

  have hidx0 : (indexOfSpecialty (0 : Divisor K F) : ℤ)
      = (ell (0 : Divisor K F) : ℤ) - (Divisor.degree (0 : Divisor K F) + 1 - γ) :=
    (indexOfSpecialty_eq_of_genusReached hRGA 0).2
  have hγ : γ = (functionFieldGenus K F : ℤ) := by
    have hgFF : indexOfSpecialty (0 : Divisor K F) = functionFieldGenus K F := by
      rw [indexOfSpecialty_eq_finrank_H1]; rfl
    have hdeg0 : Divisor.degree (0 : Divisor K F) = 0 := map_zero _
    rw [hgFF, hdeg0, hell0] at hidx0
    push_cast at hidx0
    linarith

  have hDnn : ∀ v, 0 ≤ D v := fun v ↦ by rw [hD v]; exact le_max_left 0 _
  have hDne : D ≠ 0 := by
    intro h0

    have hxmem : x ∈ LSpace (0 : Divisor K F) := by
      rw [mem_lSpace_iff_ord]
      right
      intro v
      have hDv0 : max 0 (-v.ord x) = 0 := by
        have := hD v; rw [h0] at this; exact this.symm
      have : -v.ord x ≤ 0 := max_eq_left_iff.mp hDv0
      simpa using neg_nonpos.mp this
    rw [hC] at hxmem
    obtain ⟨a, ha⟩ := hxmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)

  obtain ⟨Q, hQ⟩ := Finsupp.support_nonempty_iff.mpr hDne
  have hDQ : 1 ≤ D Q := by
    have hne : D Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    have hnn := hDnn Q
    omega

  obtain ⟨n₀, hyp266⟩ :=
    exists_riemannGenusReachedAt_nsmul_single_of_stichtenothGenusExists hRGA Q

  refine ⟨max 1 n₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hNn₀ : n₀ ≤ N := (le_max_right _ _).trans hN
  have hle : (n₀ : ℤ) • Finsupp.single Q (1 : ℤ) ≤ N • D := by
    intro v
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      nsmul_eq_mul]
    split_ifs with h
    · subst h
      calc (n₀ : ℤ) * 1 = (n₀ : ℤ) := mul_one _
        _ ≤ (N : ℤ) := by exact_mod_cast hNn₀
        _ = (N : ℤ) * 1 := (mul_one _).symm
        _ ≤ (N : ℤ) * D Q := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDQ) (Nat.cast_nonneg N)
    · calc (n₀ : ℤ) * 0 = 0 := mul_zero _
        _ ≤ (N : ℤ) * D v := mul_nonneg (Nat.cast_nonneg N) (hDnn v)
  have heq : Divisor.degree (N • D) - (ell (N • D) : ℤ) = γ - 1 :=
    hyp266.eq_of_ge hle
  have hdegNsmul : Divisor.degree (N • D) = (N : ℤ) * Divisor.degree D := by
    rw [AddMonoidHom.map_nsmul, nsmul_eq_mul]
  rw [hdegNsmul, hγ] at heq
  linarith
end S_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open AlgebraicCurve

theorem AlgebraicCurve.exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x)) :
    ell (0 : Divisor K F) = 1 ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N, M ≤ N →
      (ell (N • D) : ℤ) = N * Divisor.degree D + 1 - functionFieldGenus K F := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_exists_eventuallyEq_evalAt_of_meromorphicAt
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen
attribute [-simp] ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

noncomputable section

p2m_open "AlgebraicCurve FermatProofs.S_AlgebraicCurve_exists_eventuallyEq_evalAt_of_meromorphicAt.AlgebraicCurve Filter Topology Set"
open scoped Manifold ContDiff Topology

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Place.FiniteResidue Divisor Divisor.degree HasPrincipalDivisors HasPrincipalDivisors.exists_divisor Place.FiniteResidue.finite IsCurveOver IsCurveOver.deg_eq_one_of_isAlgClosed Place.evalAt Place.evalAt_one mem_riemannRochSpace_iff functionFieldGenus LSpace ell exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental ell_sub_ell_le_degree_sub_degree"
namespace GAGAMeromorphicIsAlgebraic
p2m_open "AlgebraicCurve"

section Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_pos_of_not_isUnit (v : Place K F) {a : v.toValuationSubring} (ha : a ≠ 0)
    (hu : ¬IsUnit a) : 0 < v.ord (a : F) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hu (by rw [pow_zero, mul_one]; exact u.isUnit)
  have hcoe : (((u : v.toValuationSubring) * π ^ n : v.toValuationSubring) : F) =
      ((u : v.toValuationSubring) : F) * (π : F) ^ (n : ℤ) := by
    rw [zpow_natCast, Subring.coe_mul, SubmonoidClass.coe_pow]
  rw [hcoe, v.ord_unit_smul_zpow u hπ]
  exact_mod_cast Nat.pos_of_ne_zero hn

theorem ord_neg_of_not_mem (v : Place K F) {f : F} (hf : f ∉ v.toValuationSubring) :
    v.ord f < 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf (zero_mem _)
  have hinv : f⁻¹ ∈ v.toValuationSubring := (v.toValuationSubring.mem_or_inv_mem f).resolve_left hf
  have hu : ¬IsUnit (⟨f⁻¹, hinv⟩ : v.toValuationSubring) := by
    intro h
    obtain ⟨u, hu⟩ := h
    apply hf
    have : ((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring).val = f := by
      have h1 : ((u⁻¹ : v.toValuationSubringˣ) : v.toValuationSubring).val * f⁻¹ = 1 := by
        have := congrArg (fun a : v.toValuationSubring => (a : F)) (u.inv_mul)
        simpa [hu] using this
      have := congrArg (· * f) h1
      simpa [inv_mul_cancel_right₀ hf0, mul_assoc, inv_mul_cancel₀ hf0] using this
    rw [← this]
    exact SetLike.coe_mem _
  have ha : (⟨f⁻¹, hinv⟩ : v.toValuationSubring) ≠ 0 := by
    intro h
    exact inv_ne_zero hf0 (by simpa using congrArg Subtype.val h)
  have := ord_pos_of_not_isUnit v ha hu
  rw [show ((⟨f⁻¹, hinv⟩ : v.toValuationSubring) : F) = f⁻¹ from rfl, v.ord_inv] at this
  omega

theorem mem_of_ord_nonneg (v : Place K F) {f : F} (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring := by
  by_contra hf
  exact absurd (ord_neg_of_not_mem v hf) (not_lt.2 h)

theorem finite_setOf_not_mem [HasPrincipalDivisors K F] {f : F} (hf0 : f ≠ 0) :
    {w : Place K F | f ∉ w.toValuationSubring}.Finite := by
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  refine (D.support.finite_toSet).subset fun w hw => ?_
  have h := ord_neg_of_not_mem w hw
  rw [← hD w] at h
  simpa [Finsupp.mem_support_iff] using h.ne

theorem finite_setOf_ord_ne_zero [HasPrincipalDivisors K F] {f : F} (hf0 : f ≠ 0) :
    {w : Place K F | w.ord f ≠ 0}.Finite := by
  obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  refine (D.support.finite_toSet).subset fun w hw => ?_
  have h : w.ord f ≠ 0 := hw
  rw [← hD w] at h
  simpa [Finsupp.mem_support_iff] using h

theorem isRational_of_isAlgClosed [IsAlgClosed K] (w : Place K F) [w.FiniteResidue] :
    w.IsRational := by
  haveI : Module.Finite K w.ResidueField := Place.FiniteResidue.finite
  haveI : Algebra.IsIntegral K w.ResidueField := Algebra.IsIntegral.of_finite K _
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := w.ResidueField)).2

theorem residue_algebraMap (w : Place K F) (a : K) :
    IsLocalRing.residue w.toValuationSubring
        (⟨algebraMap K F a, w.algebraMap_mem' a⟩ : w.toValuationSubring) =
      algebraMap K w.ResidueField a := by
  have h : (⟨algebraMap K F a, w.algebraMap_mem' a⟩ : w.toValuationSubring) =
      algebraMap K w.toValuationSubring a := Subtype.ext (w.coe_algebraMap a).symm
  rw [h]
  exact (IsScalarTower.algebraMap_apply K w.toValuationSubring w.ResidueField a).symm

theorem evalAt_algebraMap' (w : Place K F) (a : K) : w.evalAt (algebraMap K F a) = a := by
  rw [w.evalAt_of_mem (w.algebraMap_mem' a), residue_algebraMap, w.residueInv_algebraMap]

theorem evalAt_zero' (w : Place K F) : w.evalAt (0 : F) = 0 := by
  simpa using evalAt_algebraMap' w (0 : K)

theorem evalAt_mul (w : Place K F) (hw : w.IsRational) {f g : F}
    (hf : f ∈ w.toValuationSubring) (hg : g ∈ w.toValuationSubring) :
    w.evalAt (f * g) = w.evalAt f * w.evalAt g := by
  apply w.algebraMap_residueField_injective
  rw [w.algebraMap_evalAt hw (mul_mem hf hg), map_mul, w.algebraMap_evalAt hw hf,
    w.algebraMap_evalAt hw hg, ← map_mul]
  rfl

theorem evalAt_add (w : Place K F) (hw : w.IsRational) {f g : F}
    (hf : f ∈ w.toValuationSubring) (hg : g ∈ w.toValuationSubring) :
    w.evalAt (f + g) = w.evalAt f + w.evalAt g := by
  apply w.algebraMap_residueField_injective
  rw [w.algebraMap_evalAt hw (add_mem hf hg), map_add, w.algebraMap_evalAt hw hf,
    w.algebraMap_evalAt hw hg, ← map_add]
  rfl

theorem evalAt_ne_zero_of_ord_eq_zero (w : Place K F) (hw : w.IsRational) {f : F} (hf0 : f ≠ 0)
    (h : w.ord f = 0) : w.evalAt f ≠ 0 := by
  intro h0
  have hf : f ∈ w.toValuationSubring := mem_of_ord_nonneg w h.ge
  have hres : IsLocalRing.residue w.toValuationSubring ⟨f, hf⟩ = 0 := by
    have h := w.algebraMap_evalAt hw hf
    rw [h0, map_zero] at h
    exact h.symm
  have ha : (⟨f, hf⟩ : w.toValuationSubring) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have hu : ¬IsUnit (⟨f, hf⟩ : w.toValuationSubring) := by
    rw [IsLocalRing.residue_eq_zero_iff] at hres
    exact (IsLocalRing.mem_maximalIdeal _).1 hres
  have key := ord_pos_of_not_isUnit w ha hu
  have key' : 0 < w.ord f := key
  omega

end Algebra

section Surface

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

abbrev φ (v : Place ℂ F) : PartialEquiv (Place ℂ F) ℂ := extChartAt 𝓘(ℂ, ℂ) v

abbrev ctr (v : Place ℂ F) : ℂ := extChartAt 𝓘(ℂ, ℂ) v v

abbrev pf (w : Place ℂ F) : Filter ℂ := 𝓝[≠] (ctr w)

abbrev read (v : Place ℂ F) (f : F) : ℂ → ℂ := fun z => Place.evalAt ((φ v).symm z) f

abbrev rd (ψ : Place ℂ F → ℂ) (v : Place ℂ F) : ℂ → ℂ := fun z => ψ ((φ v).symm z)

def ChartCompatible (F : Type*) [Field F] [Algebra ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] : Prop :=
  ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) ∧
    meromorphicOrderAt
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
        (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ)

theorem read_zero (w : Place ℂ F) : read w (0 : F) = 0 :=
  funext fun _ => evalAt_zero' _

theorem meromorphicAt_read (hF : ChartCompatible F) (w : Place ℂ F) (f : F) :
    MeromorphicAt (read w f) (ctr w) := by
  by_cases hf : f = 0
  · rw [hf, read_zero]; exact MeromorphicAt.const 0 _
  · exact (hF f hf w).1

theorem meromorphicOrderAt_read (hF : ChartCompatible F) (w : Place ℂ F) {f : F} (hf : f ≠ 0) :
    meromorphicOrderAt (read w f) (ctr w) = (w.ord f : ℤ) :=
  (hF f hf w).2

theorem eq_zero_of_read_eventuallyEq_zero (hF : ChartCompatible F) (w : Place ℂ F) {f : F}
    (h : read w f =ᶠ[pf w] 0) : f = 0 := by
  by_contra hf
  have h1 := meromorphicOrderAt_read hF w hf
  rw [meromorphicOrderAt_eq_top_iff.2 h] at h1
  exact WithTop.top_ne_coe h1

variable [IsCurveOver ℂ F]

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] in
theorem isRational (w : Place ℂ F) : w.IsRational := isRational_of_isAlgClosed w

variable [T2Space (Place ℂ F)]

omit [ChartedSpace ℂ (Place ℂ F)] [IsCurveOver ℂ F] in

theorem eventually_nhdsWithin_compl_not_mem {S : Set (Place ℂ F)} (hS : S.Finite)
    (w : Place ℂ F) : ∀ᶠ u in 𝓝[≠] w, u ∉ S := by
  have hfin : (S \ {w}).Finite := hS.subset diff_subset
  have hopen : IsOpen (S \ {w})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : w ∈ (S \ {w})ᶜ := fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hopen.mem_nhds hmem] with u hu hne
  intro huS
  exact hu ⟨huS, hne⟩

omit [IsCurveOver ℂ F] [T2Space (Place ℂ F)] in

theorem eventually_puncturedNhds_of_eventually_nhdsWithin {P : Place ℂ F → Prop} (w : Place ℂ F)
    (h : ∀ᶠ u in 𝓝[≠] w, P u) : ∀ᶠ z in pf w, P ((φ w).symm z) := by
  rw [eventually_nhdsWithin_iff] at h
  have h1 : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ≠ w → P ((φ w).symm z) := by
    have hc : ContinuousAt (φ w).symm (ctr w) := continuousAt_extChartAt_symm w
    have h' : ∀ᶠ u in 𝓝 ((φ w).symm (ctr w)), u ≠ w → P u := by
      rw [extChartAt_to_inv]; exact h
    exact hc.eventually h'
  have h2 : ∀ᶠ z in 𝓝 (ctr w), z ∈ (φ w).target := extChartAt_target_mem_nhds w
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2] with z hz hzt hne
  refine hz fun heq => hne ?_
  have : φ w ((φ w).symm z) = z := (φ w).right_inv hzt
  rw [mem_singleton_iff, ← this, heq]

theorem eventually_mem_punctured (f : F) (w : Place ℂ F) :
    ∀ᶠ z in pf w, f ∈ ((φ w).symm z).toValuationSubring := by
  by_cases hf0 : f = 0
  · exact Eventually.of_forall fun z => by rw [hf0]; exact zero_mem _
  refine eventually_puncturedNhds_of_eventually_nhdsWithin (P := fun u => f ∈ u.toValuationSubring) w ?_
  filter_upwards [eventually_nhdsWithin_compl_not_mem (finite_setOf_not_mem (K := ℂ) hf0) w]
    with u hu
  simpa using hu

theorem eventually_ord_eq_zero_punctured {f : F} (hf : f ≠ 0) (w : Place ℂ F) :
    ∀ᶠ z in pf w, ((φ w).symm z).ord f = 0 := by
  refine eventually_puncturedNhds_of_eventually_nhdsWithin (P := fun u => u.ord f = 0) w ?_
  filter_upwards [eventually_nhdsWithin_compl_not_mem (finite_setOf_ord_ne_zero (K := ℂ) hf) w]
    with u hu
  simpa using hu

theorem read_mul (w : Place ℂ F) (f g : F) : read w (f * g) =ᶠ[pf w] read w f * read w g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact evalAt_mul _ (isRational _) hf hg

theorem read_add (w : Place ℂ F) (f g : F) : read w (f + g) =ᶠ[pf w] read w f + read w g := by
  filter_upwards [eventually_mem_punctured f w, eventually_mem_punctured g w] with z hf hg
  exact evalAt_add _ (isRational _) hf hg

theorem read_smul (w : Place ℂ F) (a : ℂ) (f : F) : read w (a • f) =ᶠ[pf w] a • read w f := by
  rw [Algebra.smul_def]
  filter_upwards [read_mul w (algebraMap ℂ F a) f] with z hz
  rw [hz, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  simp only [read, evalAt_algebraMap']

theorem read_inv (w : Place ℂ F) {f : F} (hf : f ≠ 0) : read w f⁻¹ =ᶠ[pf w] (read w f)⁻¹ := by
  have h := read_mul w f⁻¹ f
  rw [inv_mul_cancel₀ hf] at h
  filter_upwards [h] with z hz
  simp only [read, Place.evalAt_one, Pi.mul_apply] at hz
  rw [Pi.inv_apply]
  exact eq_inv_of_mul_eq_one_left hz.symm

theorem read_neg (w : Place ℂ F) (f : F) : read w (-f) =ᶠ[pf w] -read w f := by
  have h := read_smul w (-1) f
  rw [neg_one_smul] at h
  filter_upwards [h] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul, neg_one_mul, Pi.neg_apply]

theorem read_ne_zero (w : Place ℂ F) {f : F} (hf : f ≠ 0) : ∀ᶠ z in pf w, read w f z ≠ 0 := by
  filter_upwards [eventually_ord_eq_zero_punctured hf w] with z hz
  exact evalAt_ne_zero_of_ord_eq_zero _ (isRational _) hf hz

theorem read_sum {ι : Type*} (s : Finset ι) (w : Place ℂ F) (c : ι → ℂ) (f : ι → F) :
    read w (∑ i ∈ s, c i • f i) =ᶠ[pf w] fun z => ∑ i ∈ s, c i * read w (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, read_zero]
    exact Eventually.of_forall fun _ => rfl
  | insert i s hi ih =>
    filter_upwards [ih, read_add w (c i • f i) (∑ j ∈ s, c j • f j), read_smul w (c i) (f i)]
      with z hz hadd hsmul
    rw [Finset.sum_insert hi, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hz,
      Finset.sum_insert hi]

end Surface

section Global

variable {F : Type*} [Field F] [Algebra ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]

theorem exists_ball_of_eventually_puncturedNhds (v : Place ℂ F) {P : ℂ → Prop} (h : ∀ᶠ z in pf v, P z) :
    ∃ r > 0, Metric.ball (ctr v) r ⊆ (φ v).target ∧
      ∀ z ∈ Metric.ball (ctr v) r, z ≠ ctr v → P z := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (extChartAt_target_mem_nhds v))
  exact ⟨r, hr, fun z hz => (hball z hz).2, fun z hz hne => (hball z hz).1 hne⟩

theorem eventually_mem_source_and_ball (v : Place ℂ F) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 v, w ∈ (φ v).source ∧ φ v w ∈ Metric.ball (ctr v) r ∧ (w ≠ v → φ v w ≠ ctr v) := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ, ℂ)) v,
    (continuousAt_extChartAt (I := 𝓘(ℂ, ℂ)) v).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
    with w hw hb
  exact ⟨hw, hb, fun hne heq => hne ((φ v).injOn hw (mem_extChartAt_source v) heq)⟩

theorem chartExpression_eq_comp (ψ : Place ℂ F → ℂ) {v w : Place ℂ F} {z : ℂ} (hz : (φ w).symm z ∈ (φ v).source) :
    rd ψ w z = rd ψ v (φ v ((φ w).symm z)) := by
  simp only [rd]
  rw [(φ v).left_inv hz]

theorem eventually_symm_mem_source {v w : Place ℂ F} {y : ℂ} (hy : y ∈ (φ w).target)
    (hv : (φ w).symm y ∈ (φ v).source) : ∀ᶠ z in 𝓝 y, (φ w).symm z ∈ (φ v).source :=
  (continuousAt_extChartAt_symm'' hy).preimage_mem_nhds (extChartAt_source_mem_nhds' hv)

variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]

theorem analyticAt_transition (u v : Place ℂ F) {y : ℂ} (hy : y ∈ (φ v).target)
    (hu : (φ v).symm y ∈ (φ u).source) : AnalyticAt ℂ (φ u ∘ (φ v).symm) y := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) u v
  have hsrc : ((φ v).symm ≫ φ u).source ∈ 𝓝 y := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine Filter.inter_mem (extChartAt_target_mem_nhds' hy) ?_
    exact (continuousAt_extChartAt_symm'' hy).preimage_mem_nhds (extChartAt_source_mem_nhds' hu)
  exact (hcd.contDiffAt hsrc).analyticAt

omit [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] in

theorem rd_eventuallyEq_comp_chartChange (ψ : Place ℂ F → ℂ) {v w : Place ℂ F} (hw : w ∈ (φ v).source) :
    rd ψ w =ᶠ[𝓝 (ctr w)] (rd ψ v ∘ (φ v ∘ (φ w).symm)) := by
  have hs : ∀ᶠ z in 𝓝 (ctr w), (φ w).symm z ∈ (φ v).source :=
    eventually_symm_mem_source (mem_extChartAt_target w) (by rw [extChartAt_to_inv]; exact hw)
  filter_upwards [hs] with z hz
  exact chartExpression_eq_comp ψ hz

theorem eventually_order_eq_top (ψ : Place ℂ F → ℂ) {v : Place ℂ F} (hv : rd ψ v =ᶠ[pf v] 0) :
    ∀ᶠ w in 𝓝 v, meromorphicOrderAt (rd ψ w) (ctr w) = ⊤ := by

  have h1 : ∀ᶠ z in pf v, ∀ᶠ z' in 𝓝 z, rd ψ v z' = 0 := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hv
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hv.eventually_nhds] with z hz hne
    have hne' : ∀ᶠ z' in 𝓝 z, z' ≠ ctr v := isOpen_compl_singleton.mem_nhds hne
    filter_upwards [hz, hne'] with z' h1 h2
    exact h1 h2
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually_puncturedNhds v h1
  filter_upwards [eventually_mem_source_and_ball v hr] with w ⟨hws, hwb, hwne⟩
  by_cases hwv : w = v
  · rw [hwv]; exact meromorphicOrderAt_eq_top_iff.2 hv
  · have hz := hball _ hwb (hwne hwv)

    have hchg := rd_eventuallyEq_comp_chartChange ψ hws
    have hτc : ContinuousAt (φ v ∘ (φ w).symm) (ctr w) :=
      (analyticAt_transition v w (mem_extChartAt_target w)
        (by rw [extChartAt_to_inv]; exact hws)).continuousAt
    have hτ0 : (φ v ∘ (φ w).symm) (ctr w) = φ v w := by
      show φ v ((φ w).symm (ctr w)) = φ v w
      rw [extChartAt_to_inv]
    have hz' : ∀ᶠ z' in 𝓝 ((φ v ∘ (φ w).symm) (ctr w)), rd ψ v z' = 0 := by rw [hτ0]; exact hz
    apply meromorphicOrderAt_eq_top_iff.2
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [hchg, hτc.eventually hz'] with z h1 h2
    rw [h1]
    exact h2

theorem eventually_order_eq_zero (ψ : Place ℂ F → ℂ) {v : Place ℂ F}
    (hv' : MeromorphicAt (rd ψ v) (ctr v)) (hv : ∀ᶠ z in pf v, rd ψ v z ≠ 0) :
    ∀ᶠ w in 𝓝 v, w ≠ v →
      MeromorphicAt (rd ψ w) (ctr w) ∧ meromorphicOrderAt (rd ψ w) (ctr w) = 0 := by
  obtain ⟨r, hr, hB, hball⟩ := exists_ball_of_eventually_puncturedNhds v (hv.and hv'.eventually_analyticAt)
  filter_upwards [eventually_mem_source_and_ball v hr] with w ⟨hws, hwb, hwne⟩ hwv
  obtain ⟨hne0, han⟩ := hball _ hwb (hwne hwv)
  have hchg := rd_eventuallyEq_comp_chartChange ψ hws
  have hτ : AnalyticAt ℂ (φ v ∘ (φ w).symm) (ctr w) :=
    analyticAt_transition v w (mem_extChartAt_target w) (by rw [extChartAt_to_inv]; exact hws)
  have hτ0 : (φ v ∘ (φ w).symm) (ctr w) = φ v w := by
    show φ v ((φ w).symm (ctr w)) = φ v w
    rw [extChartAt_to_inv]
  have hcomp : AnalyticAt ℂ (rd ψ v ∘ (φ v ∘ (φ w).symm)) (ctr w) := by
    refine AnalyticAt.comp ?_ hτ
    rw [hτ0]; exact han
  have han' : AnalyticAt ℂ (rd ψ w) (ctr w) := hcomp.congr hchg.symm
  refine ⟨han'.meromorphicAt, ?_⟩
  rw [han'.meromorphicOrderAt_eq, (han'.analyticOrderAt_eq_zero).2 ?_]
  · simp
  · rw [hchg.self_of_nhds, Function.comp_apply, hτ0]
    exact hne0

variable [ConnectedSpace (Place ℂ F)]

theorem forall_order_eq_top_or (ψ : Place ℂ F → ℂ) (hψ : ∀ v, MeromorphicAt (rd ψ v) (ctr v)) :
    (∀ v, meromorphicOrderAt (rd ψ v) (ctr v) = ⊤) ∨ ∀ v, meromorphicOrderAt (rd ψ v) (ctr v) ≠ ⊤ := by
  set A : Set (Place ℂ F) := {v | meromorphicOrderAt (rd ψ v) (ctr v) = ⊤} with hA
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact eventually_order_eq_top ψ (meromorphicOrderAt_eq_top_iff.1 hv)
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    have hne : ∀ᶠ z in pf v, rd ψ v z ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hψ v)).1 hv
    filter_upwards [eventually_order_eq_zero ψ (hψ v) hne] with w hw
    by_cases hwv : w = v
    · rw [hwv]; exact hv
    · intro hwA
      have := (hw hwv).2
      rw [show meromorphicOrderAt (rd ψ w) (ctr w) = ⊤ from hwA] at this
      exact WithTop.top_ne_zero this
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · right
    intro v hv
    have : v ∈ A := hv
    rw [h] at this
    exact this
  · left
    intro v
    have : v ∈ A := by rw [h]; exact mem_univ v
    exact this

variable [CompactSpace (Place ℂ F)]

omit [ConnectedSpace (Place ℂ F)] in

theorem finite_setOf_order_neg (ψ : Place ℂ F → ℂ) (hψ : ∀ v, MeromorphicAt (rd ψ v) (ctr v))
    (hfin : ∀ v, meromorphicOrderAt (rd ψ v) (ctr v) ≠ ⊤) :
    {v | meromorphicOrderAt (rd ψ v) (ctr v) < 0}.Finite := by

  have hU : ∀ v : Place ℂ F, ∃ U ∈ 𝓝 v, ∀ w ∈ U, w ≠ v → meromorphicOrderAt (rd ψ w) (ctr w) = 0 := by
    intro v
    have hne : ∀ᶠ z in pf v, rd ψ v z ≠ 0 :=
      (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hψ v)).1 (hfin v)
    exact ⟨_, eventually_order_eq_zero ψ (hψ v) hne, fun w hw hwv => (hw hwv).2⟩
  choose U hUn hUz using hU
  obtain ⟨t, -, hcover⟩ := isCompact_univ.elim_nhds_subcover U fun v _ => hUn v
  refine (t.finite_toSet).subset fun w hw => ?_
  obtain ⟨v, hv, hwU⟩ := mem_iUnion₂.1 (hcover (mem_univ w))
  by_contra hwt
  have hne : w ≠ v := fun h => hwt (h ▸ hv)
  have h0 := hUz v w hwU hne
  have hlt : meromorphicOrderAt (rd ψ w) (ctr w) < 0 := hw
  rw [h0] at hlt
  exact lt_irrefl _ hlt

end Global

section Degree

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

theorem degree_eq_sum (D : Divisor ℂ F) : Divisor.degree D = ∑ v ∈ D.support, D v := by
  rw [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [IsCurveOver.deg_eq_one_of_isAlgClosed v]

theorem degree_nonneg {D : Divisor ℂ F} (hD : 0 ≤ D) : 0 ≤ Divisor.degree D := by
  rw [degree_eq_sum]
  exact Finset.sum_nonneg fun v _ => hD v

theorem le_degree {D : Divisor ℂ F} (hD : 0 ≤ D) (v : Place ℂ F) : D v ≤ Divisor.degree D := by
  rw [degree_eq_sum]
  by_cases hv : v ∈ D.support
  · exact Finset.single_le_sum (fun w _ => hD w) hv
  · rw [Finsupp.notMem_support_iff.1 hv]
    exact Finset.sum_nonneg fun w _ => hD w

end Degree

section Main

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
variable [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
variable [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)] [T2Space (Place ℂ F)]
variable [ConnectedSpace (Place ℂ F)]

theorem withTop_coe_le_add_add {p m n k : ℤ} (h : p ≤ m + n + k) :
    ((p : ℤ) : WithTop ℤ) ≤ (m : WithTop ℤ) + (n : WithTop ℤ) + (k : WithTop ℤ) := by
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact h

theorem main
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    (hF : ChartCompatible F) (g : Place ℂ F → ℂ) (hg : ∀ v, MeromorphicAt (rd g v) (ctr v)) :
    ∃ f : F, ∀ v, rd g v =ᶠ[pf v] read v f := by
  classical

  rcases forall_order_eq_top_or g hg with htop | hfin
  · refine ⟨0, fun v => ?_⟩
    rw [read_zero]
    exact meromorphicOrderAt_eq_top_iff.1 (htop v)

  have hordZ : ∀ v, ∃ m : ℤ, meromorphicOrderAt (rd g v) (ctr v) = m := fun v => by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hfin v)
    exact ⟨m, hm.symm⟩
  choose og hog using hordZ
  have hEfin : (Function.support fun v => max 0 (-og v)).Finite := by
    refine (finite_setOf_order_neg g hg hfin).subset fun v hv => ?_
    have h1 : max 0 (-og v) ≠ 0 := hv
    show meromorphicOrderAt (rd g v) (ctr v) < 0
    rw [hog v]
    have : og v < 0 := by
      by_contra hcon
      exact h1 (max_eq_left (by omega))
    exact_mod_cast this
  obtain ⟨E, hE⟩ : ∃ E : Divisor ℂ F, ∀ v, E v = max 0 (-og v) :=
    ⟨Finsupp.ofSupportFinite _ hEfin, fun v => rfl⟩
  have hE0' : ∀ v, (0 : ℤ) ≤ E v := fun v => by rw [hE]; exact le_max_left _ _
  have hE0 : 0 ≤ E := fun v => hE0' v
  have hdegE : 0 ≤ Divisor.degree E := degree_nonneg hE0

  obtain ⟨x, hx, hxfd⟩ := hfg
  haveI := hxfd
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  have hBfin : (Function.support fun v : Place ℂ F => max 0 (-v.ord x)).Finite := by
    refine (finite_setOf_ord_ne_zero (K := ℂ) hx0).subset fun v hv => ?_
    have h1 : max 0 (-v.ord x) ≠ 0 := hv
    show v.ord x ≠ 0
    intro h0
    exact h1 (by rw [h0]; simp)
  obtain ⟨B, hB⟩ : ∃ B : Divisor ℂ F, ∀ v, B v = max 0 (-v.ord x) :=
    ⟨Finsupp.ofSupportFinite _ hBfin, fun v => rfl⟩
  have hB0' : ∀ v, (0 : ℤ) ≤ B v := fun v => by rw [hB]; exact le_max_left _ _
  have hB0 : 0 ≤ B := fun v => hB0' v
  obtain ⟨hℓ0, Mℓ, -, hMℓ'⟩ := exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental x hx B hB
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, γ = functionFieldGenus ℂ F := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = Divisor.degree B := ⟨_, rfl⟩
  have hMℓ : ∀ N : ℕ, Mℓ ≤ N → (ell (N • B) : ℤ) = N * d + 1 - γ := by
    intro N hN; rw [hMℓ' N hN, hγ, hd]
  clear hMℓ'

  have hd1 : 1 ≤ d := by

    by_contra hlt
    have hpole : ∀ v : Place ℂ F, 0 ≤ v.ord x := by
      intro v
      by_contra hneg
      have h1 : 1 ≤ B v := by rw [hB]; omega
      exact hlt (h1.trans (hd ▸ le_degree hB0 v))
    have hxL : x ∈ LSpace (0 : Divisor ℂ F) := by
      rw [mem_riemannRochSpace_iff]
      intro v
      right
      simpa using hpole v
    have h1L : (1 : F) ∈ LSpace (0 : Divisor ℂ F) := by
      rw [mem_riemannRochSpace_iff]
      intro v
      right
      simp [v.ord_one]
    haveI : Module.Finite ℂ ↥(LSpace (0 : Divisor ℂ F)) :=
      Module.finite_of_finrank_pos (by rw [show Module.finrank ℂ _ = ell (0 : Divisor ℂ F) from rfl, hℓ0]; exact one_pos)

    have hli : LinearIndependent ℂ ![(⟨1, h1L⟩ : ↥(LSpace (0 : Divisor ℂ F))), ⟨x, hxL⟩] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have hst' : algebraMap ℂ F s + t • x = 0 := by
        have := congrArg Subtype.val hst
        simpa [Algebra.smul_def] using this
      by_cases ht : t = 0
      · subst ht
        simp only [zero_smul, add_zero] at hst'
        exact ⟨(algebraMap ℂ F).injective (by rw [hst', map_zero]), rfl⟩
      · exfalso
        apply hx
        have hxeq : x = algebraMap ℂ F (-s / t) := by
          rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero _).2 ht)]
          rw [Algebra.smul_def] at hst'
          linear_combination hst'
        rw [hxeq]
        exact isAlgebraic_algebraMap _
    have := hli.fintype_card_le_finrank
    rw [show Module.finrank ℂ ↥(LSpace (0 : Divisor ℂ F)) = ell (0 : Divisor ℂ F) from rfl,
      hℓ0] at this
    simp at this

  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = Mℓ + γ + (Divisor.degree E).toNat := ⟨_, rfl⟩
  have hℓN₁ : (ell (N₁ • B) : ℤ) = N₁ * d + 1 - γ := hMℓ N₁ (by omega)
  have hN₁d : (N₁ : ℤ) ≤ N₁ * d := by nlinarith only [hd1, (Nat.cast_nonneg N₁ : (0 : ℤ) ≤ N₁)]
  have hdegEnat : ((Divisor.degree E).toNat : ℤ) = Divisor.degree E := Int.toNat_of_nonneg hdegE
  have hN₁z : (N₁ : ℤ) = Mℓ + γ + Divisor.degree E := by rw [hN₁]; push_cast; rw [hdegEnat]
  haveI : FiniteDimensional ℂ ↥(LSpace (N₁ • B)) := by
    refine Module.finite_of_finrank_pos ?_
    have : (0 : ℤ) < (ell (N₁ • B) : ℤ) := by
      rw [hℓN₁]; linarith only [hN₁d, hN₁z, hdegE, (Nat.cast_nonneg Mℓ : (0 : ℤ) ≤ Mℓ)]
    exact_mod_cast this
  have hle : N₁ • B - E ≤ N₁ • B := fun v => by
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    linarith only [hE0' v]
  have hsub := ell_sub_ell_le_degree_sub_degree (K := ℂ) hle
  rw [map_sub, sub_sub_cancel] at hsub
  have hℓ1 : (1 : ℤ) ≤ (ell (N₁ • B - E) : ℤ) := by
    linarith only [hsub, hℓN₁, hN₁d, hN₁z, (Nat.cast_nonneg Mℓ : (0 : ℤ) ≤ Mℓ)]
  obtain ⟨h, hhL, hh0⟩ : ∃ h ∈ LSpace (N₁ • B - E), h ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro hbot
    have : (ell (N₁ • B - E) : ℤ) = 0 := by
      rw [show ell (N₁ • B - E) = Module.finrank ℂ ↥(LSpace (N₁ • B - E)) from rfl, hbot,
        finrank_bot]
      rfl
    omega
  have hh_ord : ∀ v, -((N₁ : ℤ) * B v - E v) ≤ v.ord h := by
    intro v
    have := ((mem_riemannRochSpace_iff.1 hhL) v).resolve_left hh0
    simpa [Finsupp.smul_apply, nsmul_eq_mul] using this

  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, N₂ = Mℓ + 2 * γ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N₁ + N₂ := ⟨_, rfl⟩
  have h4 : (N : ℤ) = N₁ + N₂ := by rw [hN]; push_cast; ring
  have h5 : (N₂ : ℤ) = Mℓ + 2 * γ := by rw [hN₂]; push_cast; ring
  have hℓN : (ell (N • B) : ℤ) = N * d + 1 - γ := hMℓ N (by omega)
  have hℓN' : (ell (N₂ • B) : ℤ) = N₂ * d + 1 - γ := hMℓ N₂ (by omega)
  have hNd : (N : ℤ) ≤ N * d := by nlinarith only [hd1, (Nat.cast_nonneg N : (0 : ℤ) ≤ N)]
  have hN'd : (N₂ : ℤ) ≤ N₂ * d := by nlinarith only [hd1, (Nat.cast_nonneg N₂ : (0 : ℤ) ≤ N₂)]
  haveI hfinN : FiniteDimensional ℂ ↥(LSpace (N • B)) := by
    refine Module.finite_of_finrank_pos ?_
    have : (0 : ℤ) < (ell (N • B) : ℤ) := by
      rw [hℓN]
      linarith only [hNd, h4, h5, hN₁z, hdegE, (Nat.cast_nonneg Mℓ : (0 : ℤ) ≤ Mℓ),
        (Nat.cast_nonneg γ : (0 : ℤ) ≤ γ)]
    exact_mod_cast this
  haveI hfinN' : FiniteDimensional ℂ ↥(LSpace (N₂ • B)) := by
    refine Module.finite_of_finrank_pos ?_
    have : (0 : ℤ) < (ell (N₂ • B) : ℤ) := by
      rw [hℓN']
      linarith only [hN'd, h5, (Nat.cast_nonneg Mℓ : (0 : ℤ) ≤ Mℓ), (Nat.cast_nonneg γ : (0 : ℤ) ≤ γ)]
    exact_mod_cast this
  obtain ⟨a, bf, ha⟩ : ∃ (a : ℕ) (bf : Module.Basis (Fin a) ℂ ↥(LSpace (N • B))),
      (a : ℤ) = ell (N • B) := ⟨_, Module.finBasis ℂ _, rfl⟩
  obtain ⟨b, be, hb⟩ : ∃ (b : ℕ) (be : Module.Basis (Fin b) ℂ ↥(LSpace (N₂ • B))),
      (b : ℤ) = ell (N₂ • B) := ⟨_, Module.finBasis ℂ _, rfl⟩
  let ψ : Fin a ⊕ Fin b → Place ℂ F → ℂ :=
    Sum.elim (fun i P => Place.evalAt P (bf i : F))
      (fun j P => g P * Place.evalAt P h * Place.evalAt P (be j : F))

  obtain ⟨DN, hDN, hDNsum⟩ : ∃ DN : Place ℂ F →₀ ℕ, (∀ v, (DN v : ℤ) = N * B v) ∧
      ((DN.sum fun _ n => n : ℕ) : ℤ) = N * d := by
    refine ⟨Finsupp.mapRange Int.toNat (by simp) (N • B), fun v => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply, Finsupp.smul_apply, nsmul_eq_mul,
        Int.toNat_of_nonneg (mul_nonneg (by positivity) (hB0' v))]
    · rw [Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum, Nat.cast_sum, hd,
        show (N : ℤ) * Divisor.degree B = Divisor.degree (N • B) by rw [map_nsmul, nsmul_eq_mul],
        degree_eq_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact Int.toNat_of_nonneg (mul_nonneg (by positivity) (hB0' v))

  have hψmero : ∀ i v, MeromorphicAt (rd (ψ i) v) (ctr v) := by
    rintro (i | j) v
    · exact meromorphicAt_read hF v _
    · show MeromorphicAt (rd g v * read v h * read v (be j : F)) (ctr v)
      exact ((hg v).mul (meromorphicAt_read hF v h)).mul (meromorphicAt_read hF v _)
  have hψord : ∀ i v, ((-(DN v : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (rd (ψ i) v) (ctr v) := by
    rintro (i | j) v
    · show ((-(DN v : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (read v (bf i : F)) (ctr v)
      have htop0 : meromorphicOrderAt (0 : ℂ → ℂ) (ctr v) = ⊤ :=
        meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)
      by_cases h0 : (bf i : F) = 0
      · rw [h0, read_zero, htop0]
        exact le_top
      · rw [meromorphicOrderAt_read hF v h0, WithTop.coe_le_coe, hDN]
        have := ((mem_riemannRochSpace_iff.1 (bf i).2) v).resolve_left h0
        simpa [Finsupp.smul_apply, nsmul_eq_mul] using this
    · show ((-(DN v : ℤ) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (rd g v * read v h * read v (be j : F)) (ctr v)
      have htop0 : meromorphicOrderAt (0 : ℂ → ℂ) (ctr v) = ⊤ :=
        meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)
      by_cases h0 : (be j : F) = 0
      · have : rd g v * read v h * read v (be j : F) = 0 := by
          rw [h0, read_zero, mul_zero]
        rw [this, htop0]
        exact le_top
      · have hm1 : MeromorphicAt (rd g v * read v h) (ctr v) := (hg v).mul (meromorphicAt_read hF v h)
        have e1 := meromorphicOrderAt_mul hm1 (meromorphicAt_read hF v (be j : F))
        have e2 := meromorphicOrderAt_mul (hg v) (meromorphicAt_read hF v h)
        rw [e1, e2, hog v, meromorphicOrderAt_read hF v hh0, meromorphicOrderAt_read hF v h0, hDN]
        apply withTop_coe_le_add_add
        have h1 : -E v ≤ og v := by rw [hE]; exact neg_le.1 (le_max_right _ _)
        have h2 := hh_ord v
        have h3 : -((N₂ : ℤ) * B v) ≤ v.ord (be j : F) := by
          have := ((mem_riemannRochSpace_iff.1 (be j).2) v).resolve_left h0
          simpa [Finsupp.smul_apply, nsmul_eq_mul] using this
        rw [h4, add_mul]
        linarith only [h1, h2, h3]
  have hcard : (DN.sum fun _ n => n) + 1 < Fintype.card (Fin a ⊕ Fin b) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have key : ((DN.sum fun _ n => n : ℕ) : ℤ) + 1 < (a : ℤ) + b := by
      rw [hDNsum, ha, hb, hℓN, hℓN']
      linarith only [hN'd, h5, (Nat.cast_nonneg Mℓ : (0 : ℤ) ≤ Mℓ), (Nat.cast_nonneg γ : (0 : ℤ) ≤ γ)]
    exact_mod_cast key
  obtain ⟨c, hc0, hc⟩ :=
    Manifold.exists_ne_zero_and_sum_mul_eventuallyEq_zero_of_degree_lt_card DN ψ hψmero hψord hcard

  set wF : F := ∑ i, c (Sum.inl i) • (bf i : F) with hwF_def
  set uF : F := ∑ j, c (Sum.inr j) • (be j : F) with huF_def
  have hrel : ∀ v, ∀ᶠ z in pf v, read v wF z + rd g v z * read v h z * read v uF z = 0 := by
    intro v
    filter_upwards [hc v, read_sum Finset.univ v (fun i => c (Sum.inl i)) (fun i => (bf i : F)),
      read_sum Finset.univ v (fun j => c (Sum.inr j)) (fun j => (be j : F))] with z hz hw hu
    rw [hw, hu, Finset.mul_sum]
    simp only [Pi.zero_apply, Fintype.sum_sum_type] at hz
    rw [← hz]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ψ, rd, read, Sum.elim_inr]
    ring
  by_cases huF : uF = 0
  ·
    exfalso
    have hinr : ∀ j, c (Sum.inr j) = 0 := by
      have hli := be.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      refine hli (fun j => c (Sum.inr j)) ?_
      rw [← Submodule.coe_eq_zero, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact huF
    have hwF : wF = 0 := by
      obtain ⟨v⟩ := (inferInstance : Nonempty (Place ℂ F))
      apply eq_zero_of_read_eventuallyEq_zero hF v
      filter_upwards [hrel v] with z hz
      rw [huF, read_zero, Pi.zero_apply, mul_zero, add_zero] at hz
      exact hz
    have hinl : ∀ i, c (Sum.inl i) = 0 := by
      have hli := bf.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      refine hli (fun i => c (Sum.inl i)) ?_
      rw [← Submodule.coe_eq_zero, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      exact hwF
    apply hc0
    funext i
    rcases i with i | j
    · exact hinl i
    · exact hinr j
  ·
    refine ⟨-wF * (h * uF)⁻¹, fun v => ?_⟩
    filter_upwards [hrel v, read_mul v (-wF) (h * uF)⁻¹, read_neg v wF,
      read_inv v (mul_ne_zero hh0 huF), read_mul v h uF, read_ne_zero v hh0, read_ne_zero v huF]
      with z hz h1 h2 h3 h4 h5 h6
    rw [h1, Pi.mul_apply, h2, Pi.neg_apply, h3, Pi.inv_apply, h4, Pi.mul_apply]
    field_simp
    linear_combination hz

end Main

end AlgebraicCurve.GAGAMeromorphicIsAlgebraic

open AlgebraicCurve.GAGAMeromorphicIsAlgebraic in

theorem solution
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (g : Place ℂ F → ℂ)
    (hg : ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∃ f : F, ∀ v : Place ℂ F,
      (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v)]
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) :=
  main hfg hF g hg
end
end S_AlgebraicCurve_exists_eventuallyEq_evalAt_of_meromorphicAt
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open AlgebraicCurve
open scoped Manifold ContDiff Topology

theorem AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt
    (F : Type*) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (g : Place ℂ F → ℂ)
    (hg : ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∃ f : F, ∀ v : Place ℂ F,
      (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v)]
        (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_exists_eventuallyEq_evalAt_of_meromorphicAt.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_Place_existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory AlgebraicGeometry AlgebraicCurve~H1"
p2m_open_scoped "Manifold FermatProofs.S_AlgebraicCurve_Place_existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt.Manifold ContDiff Topology"

p2m_open_scoped "Manifold" in

theorem Manifold.exists_isOpen_differentiableOn_extChartAt_symm_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {O : Set M} (hO : IsOpen O) (G : M → ℂ)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∀ v ∈ O, ∃ S : Set ℂ, IsOpen S ∧ extChartAt 𝓘(ℂ, ℂ) v v ∈ S ∧
      DifferentiableOn ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) S := by
  intro v hv

  set S : Set ℂ := ((extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' (O ∩ (extChartAt 𝓘(ℂ, ℂ) v).source)) ∩
    (extChartAt 𝓘(ℂ, ℂ) v).target with hS
  have hSopen : IsOpen S := by
    rw [hS]
    have h1 : IsOpen ((extChartAt 𝓘(ℂ, ℂ) v).target ∩
        (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' (O ∩ (extChartAt 𝓘(ℂ, ℂ) v).source)) :=
      (continuousOn_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) v) (hO.inter (isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v))
    rwa [Set.inter_comm] at h1
  have hmem : extChartAt 𝓘(ℂ, ℂ) v v ∈ S := by
    rw [hS]
    refine ⟨?_, mem_extChartAt_target (I := 𝓘(ℂ, ℂ)) v⟩
    show (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) ∈ O ∩ (extChartAt 𝓘(ℂ, ℂ) v).source
    rw [extChartAt_to_inv]
    exact ⟨hv, mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v⟩

  have hdiff : DifferentiableOn ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) S := by
    intro z₁ hz₁
    rw [hS] at hz₁
    obtain ⟨⟨hO₁, hsrc₁⟩, htgt₁⟩ := hz₁
    apply DifferentiableAt.differentiableWithinAt
    set v₁ : M := (extChartAt 𝓘(ℂ, ℂ) v).symm z₁ with hv₁
    have hA1 : DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) (extChartAt 𝓘(ℂ, ℂ) v₁ v₁) :=
      hG v₁ hO₁
    have hy : z₁ ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm ≫ extChartAt 𝓘(ℂ, ℂ) v₁).source := by
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨htgt₁, ?_⟩
      show (extChartAt 𝓘(ℂ, ℂ) v).symm z₁ ∈ (extChartAt 𝓘(ℂ, ℂ) v₁).source
      exact mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁
    have hτ : ContDiffWithinAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (Set.range 𝓘(ℂ, ℂ)) z₁ :=
      contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) v₁ v hy
    have hτ' : DifferentiableAt ℂ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z₁ := by
      have h' : ContDiffAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z₁ :=
        hτ.contDiffAt (by simp)
      exact h'.differentiableAt (by simp)
    have heq : (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝 z₁]
        ((fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) ∘ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm)) := by
      have hn : (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' (extChartAt 𝓘(ℂ, ℂ) v₁).source ∈ 𝓝 z₁ :=
        (continuousAt_extChartAt_symm'' (I := 𝓘(ℂ, ℂ)) htgt₁).preimage_mem_nhds
          ((isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁).mem_nhds (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁))
      filter_upwards [hn] with z hz
      simp only [Function.comp_apply]
      rw [(extChartAt 𝓘(ℂ, ℂ) v₁).left_inv hz]
    refine (Filter.EventuallyEq.differentiableAt_iff heq).2 ?_
    exact DifferentiableAt.comp z₁ hA1 hτ'
  exact ⟨S, hSopen, hmem, hdiff⟩

p2m_open_scoped "Manifold" in
theorem Manifold.analyticAt_extChartAt_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    {O : Set M} (hO : IsOpen O) (G : M → ℂ)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∀ v ∈ O, AnalyticAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) := by
  intro v hv
  obtain ⟨S, hS, hmem, hdiff⟩ := Manifold.exists_isOpen_differentiableOn_extChartAt_symm_of_forall_differentiableAt hO G hG v hv
  exact hdiff.analyticAt (hS.mem_nhds hmem)

theorem eventually_analyticAt_extChartAt_symm_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (G : M → ℂ) (O : Set M) (hO : IsOpen O)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v))
    (v : M) (hv : v ∈ O) :
    ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v), AnalyticAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) z := by
  obtain ⟨S, hS, hmem, hdiff⟩ := Manifold.exists_isOpen_differentiableOn_extChartAt_symm_of_forall_differentiableAt hO G hG v hv
  filter_upwards [hS.mem_nhds hmem] with z hz
  exact hdiff.analyticAt (hS.mem_nhds hz)

theorem analyticAt_extChartAt_symm_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (G : M → ℂ) (O : Set M) (hO : IsOpen O)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v))
    (v : M) (hv : v ∈ O) :
    AnalyticAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) :=
  Manifold.analyticAt_extChartAt_of_forall_differentiableAt hO G hG v hv

theorem differentiableOn_extChartAt_symm_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (G : M → ℂ) (O : Set M) (hO : IsOpen O)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v))
    (v : M) :
    IsOpen ((extChartAt 𝓘(ℂ, ℂ) v).target ∩ (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' ((extChartAt 𝓘(ℂ, ℂ) v).source ∩ O)) ∧
    DifferentiableOn ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
      ((extChartAt 𝓘(ℂ, ℂ) v).target ∩ (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' ((extChartAt 𝓘(ℂ, ℂ) v).source ∩ O)) := by
  refine ⟨(continuousOn_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) v) ((isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v).inter hO), ?_⟩
  intro z₁ hz₁
  obtain ⟨htgt₁, hsrc₁, hO₁⟩ := hz₁
  apply DifferentiableAt.differentiableWithinAt
  set v₁ : M := (extChartAt 𝓘(ℂ, ℂ) v).symm z₁ with hv₁
  have hA1 : DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) (extChartAt 𝓘(ℂ, ℂ) v₁ v₁) :=
    hG v₁ hO₁
  have hy : z₁ ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm ≫ extChartAt 𝓘(ℂ, ℂ) v₁).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨htgt₁, ?_⟩
    show (extChartAt 𝓘(ℂ, ℂ) v).symm z₁ ∈ (extChartAt 𝓘(ℂ, ℂ) v₁).source
    exact mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁
  have hτ : ContDiffWithinAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (Set.range 𝓘(ℂ, ℂ)) z₁ :=
    contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) v₁ v hy
  have hτ' : DifferentiableAt ℂ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z₁ := by
    have h' : ContDiffAt ℂ ω (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z₁ :=
      hτ.contDiffAt (by simp)
    exact h'.differentiableAt (by simp)
  have heq : (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝 z₁]
      ((fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v₁).symm z)) ∘ (extChartAt 𝓘(ℂ, ℂ) v₁ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm)) := by
    have hn : (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' (extChartAt 𝓘(ℂ, ℂ) v₁).source ∈ 𝓝 z₁ :=
      (continuousAt_extChartAt_symm'' (I := 𝓘(ℂ, ℂ)) htgt₁).preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁).mem_nhds (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) v₁))
    filter_upwards [hn] with z hz
    simp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℂ, ℂ) v₁).left_inv hz]
  refine (Filter.EventuallyEq.differentiableAt_iff heq).2 ?_
  exact DifferentiableAt.comp z₁ hA1 hτ'

theorem analyticAt_extChartAt_symm_of_mem_of_forall_differentiableAt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (G : M → ℂ) (O : Set M) (hO : IsOpen O)
    (hG : ∀ v ∈ O, DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v))
    (v : M) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℂ, ℂ) v).target ∩ (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' ((extChartAt 𝓘(ℂ, ℂ) v).source ∩ O)) :
    AnalyticAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) z := by
  obtain ⟨hS, hd⟩ := differentiableOn_extChartAt_symm_of_forall_differentiableAt G O hO hG v
  exact hd.analyticAt (hS.mem_nhds hz)

namespace H2_16

variable {F : Type} [Field F] [Algebra ℂ F]

theorem mem_iff_adicValuation_le_one (v : Place ℂ F) (f : F) :
    f ∈ v.toValuationSubring ↔ v.adicValuation f ≤ 1 := by
  constructor
  · intro hf
    have := v.adicValuation_coe ⟨f, hf⟩
    rw [show ((⟨f, hf⟩ : v.toValuationSubring) : F) = f from rfl] at this
    rw [this]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  · intro hle
    by_contra hf
    have hf0 : f ≠ 0 := by rintro rfl; exact hf (zero_mem _)
    have hinv : f⁻¹ ∈ v.toValuationSubring := by
      rcases v.toValuationSubring.mem_or_inv_mem f with h | h
      · exact absurd h hf
      · exact h
    have hnu : ¬ IsUnit (⟨f⁻¹, hinv⟩ : v.toValuationSubring) := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hbF : f⁻¹ * (b : F) = 1 := by
        have := congrArg (fun x : v.toValuationSubring => (x : F)) hb
        simpa using this
      have hbf : (b : F) = f := by
        calc (b : F) = f * (f⁻¹ * (b : F)) := by rw [← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
          _ = f := by rw [hbF, mul_one]
      exact hf (hbf ▸ b.2)
    have hmem : (⟨f⁻¹, hinv⟩ : v.toValuationSubring) ∈ v.heightOneSpectrum.asIdeal := by
      rw [Place.heightOneSpectrum_asIdeal, IsLocalRing.mem_maximalIdeal]; exact hnu
    have hlt : v.adicValuation f⁻¹ < 1 := by
      have := v.adicValuation_coe ⟨f⁻¹, hinv⟩
      rw [show ((⟨f⁻¹, hinv⟩ : v.toValuationSubring) : F) = f⁻¹ from rfl] at this
      rw [this]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).2 hmem
    rw [map_inv₀] at hlt
    have hne : v.adicValuation f ≠ 0 := v.adicValuation_ne_zero hf0
    have : 1 < v.adicValuation f := by
      rwa [inv_lt_one₀ (zero_lt_iff.2 hne)] at hlt
    exact absurd hle (not_le.2 this)

theorem mem_iff_ord_nonneg (v : Place ℂ F) {f : F} (hf : f ≠ 0) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  rw [mem_iff_adicValuation_le_one]
  have hne : v.adicValuation f ≠ 0 := v.adicValuation_ne_zero hf
  show v.adicValuation f ≤ 1 ↔ 0 ≤ -(WithZero.log (v.adicValuation f))
  rw [neg_nonneg, WithZero.log_le_iff_le_exp hne, WithZero.exp_zero]

theorem isRational [IsCurveOver ℂ F] (v : Place ℂ F) : v.IsRational := by
  haveI : Module.Finite ℂ v.ResidueField := IsCurveOver.finiteResidue v
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := v.ResidueField)).2

theorem evalAt_sub_algebraMap (v : Place ℂ F) (hv : v.IsRational) {f : F} (hf : f ∈ v.toValuationSubring) (c : ℂ) :
    v.evalAt (f - algebraMap ℂ F c) = v.evalAt f - c := by
  have hc : algebraMap ℂ F c ∈ v.toValuationSubring := v.algebraMap_mem' c
  have hfc : f - algebraMap ℂ F c ∈ v.toValuationSubring := v.toValuationSubring.toSubring.sub_mem hf hc
  apply v.algebraMap_residueField_injective
  rw [map_sub, v.algebraMap_evalAt hv hfc, v.algebraMap_evalAt hv hf]
  have : (⟨f - algebraMap ℂ F c, hfc⟩ : v.toValuationSubring) = ⟨f, hf⟩ - algebraMap ℂ v.toValuationSubring c := by
    apply Subtype.ext; rfl
  rw [this, map_sub]
  rfl

theorem evalAt_algebraMap (v : Place ℂ F) (hv : v.IsRational) (c : ℂ) : v.evalAt (algebraMap ℂ F c) = c := by
  apply v.algebraMap_residueField_injective
  rw [v.algebraMap_evalAt hv (v.algebraMap_mem' c)]
  have : (⟨algebraMap ℂ F c, v.algebraMap_mem' c⟩ : v.toValuationSubring) = algebraMap ℂ v.toValuationSubring c :=
    Subtype.ext rfl
  rw [this]; rfl

end H2_16

open H2_16 in
theorem mem_toValuationSubring_and_evalAt_eq_of_eventuallyEq_analyticAt
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧ FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)] [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (f : F) (v : Place ℂ F) (A : ℂ → ℂ) (hA : AnalyticAt ℂ A (extChartAt 𝓘(ℂ, ℂ) v v))
    (h : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) =ᶠ[𝓝[≠] (extChartAt 𝓘(ℂ, ℂ) v v)] A) :
    f ∈ v.toValuationSubring ∧ Place.evalAt v f = A (extChartAt 𝓘(ℂ, ℂ) v v) := by
  classical
  haveI : HasPrincipalDivisors ℂ F := IsCurveOver.hasPrincipalDivisors
  set c₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) v v with hc₀
  have hsymm0 : (extChartAt 𝓘(ℂ, ℂ) v).symm c₀ = v := by rw [hc₀]; exact extChartAt_to_inv (I := 𝓘(ℂ, ℂ)) v
  have hrat : ∀ w : Place ℂ F, w.IsRational := fun w => isRational w

  have hAlim : Filter.Tendsto A (𝓝[≠] c₀) (𝓝 (A c₀)) := hA.continuousAt.continuousWithinAt.tendsto
  have huniq : ∀ d : ℂ, Filter.Tendsto (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) (𝓝[≠] c₀) (𝓝 d) →
      A c₀ = d := by
    intro d hd
    have h2 : Filter.Tendsto A (𝓝[≠] c₀) (𝓝 d) := hd.congr' h
    exact tendsto_nhds_unique hAlim h2
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨zero_mem _, ?_⟩
    have hz : ∀ w : Place ℂ F, Place.evalAt w (0 : F) = 0 := fun w => by
      rw [show (0 : F) = algebraMap ℂ F 0 from (map_zero _).symm, evalAt_algebraMap w (hrat w)]
    rw [hz]
    refine (huniq 0 ?_).symm
    simp only [hz]; exact tendsto_const_nhds
  · obtain ⟨hmer, hord⟩ := hF f hf0 v

    have hordA : meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) c₀ = meromorphicOrderAt A c₀ :=
      meromorphicOrderAt_congr h
    have hnn : (0 : WithTop ℤ) ≤ (v.ord f : WithTop ℤ) := by
      rw [← hord, hordA]; exact hA.meromorphicOrderAt_nonneg
    have hord0 : 0 ≤ v.ord f := by exact_mod_cast hnn
    have hmem : f ∈ v.toValuationSubring := (mem_iff_ord_nonneg v hf0).2 hord0
    refine ⟨hmem, ?_⟩
    set c : ℂ := Place.evalAt v f with hc

    obtain ⟨D, hD, -⟩ := HasPrincipalDivisors.exists_divisor (K := ℂ) f hf0
    have hfin : {w : Place ℂ F | f ∉ w.toValuationSubring}.Finite := by
      refine (D.support.finite_toSet).subset ?_
      intro w hw
      simp only [Set.mem_setOf_eq] at hw
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD]
      intro h0
      exact hw ((mem_iff_ord_nonneg w hf0).2 (by rw [h0]))
    have hopen : IsOpen {w : Place ℂ F | f ∈ w.toValuationSubring} := by
      have : {w : Place ℂ F | f ∈ w.toValuationSubring} = {w : Place ℂ F | f ∉ w.toValuationSubring}ᶜ := by
        ext w; simp
      rw [this]; exact hfin.isClosed.isOpen_compl
    have hnear : ∀ᶠ z in 𝓝 c₀, f ∈ ((extChartAt 𝓘(ℂ, ℂ) v).symm z).toValuationSubring := by
      have : (extChartAt 𝓘(ℂ, ℂ) v).symm ⁻¹' {w : Place ℂ F | f ∈ w.toValuationSubring} ∈ 𝓝 c₀ := by
        apply (continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) v).preimage_mem_nhds
        rw [hsymm0]; exact hopen.mem_nhds hmem
      exact this
    by_cases hg0 : f - algebraMap ℂ F c = 0
    ·
      have hfc : f = algebraMap ℂ F c := sub_eq_zero.1 hg0
      refine (huniq c ?_).symm
      have : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f) = fun _ => c := by
        funext z; rw [hfc, evalAt_algebraMap _ (hrat _)]
      rw [this]; exact tendsto_const_nhds
    · obtain ⟨hmer', hord'⟩ := hF (f - algebraMap ℂ F c) hg0 v
      have hmem' : f - algebraMap ℂ F c ∈ v.toValuationSubring :=
        v.toValuationSubring.toSubring.sub_mem hmem (v.algebraMap_mem' c)
      have hzero : v.evalAt (f - algebraMap ℂ F c) = 0 := by
        rw [evalAt_sub_algebraMap _ (hrat _) hmem c, hc]; ring
      have hord1 : 1 ≤ v.ord (f - algebraMap ℂ F c) :=
        (AlgebraicCurve.Place.evalAt_eq_zero_iff_one_le_ord v (hrat v) hg0 hmem').1 hzero
      have hpos : 0 < meromorphicOrderAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) (f - algebraMap ℂ F c)) c₀ := by
        rw [hc₀, hord']; exact_mod_cast hord1
      have htend0 := tendsto_zero_of_meromorphicOrderAt_pos hpos

      have heq : (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) (f - algebraMap ℂ F c)) =ᶠ[𝓝[≠] c₀]
          fun z => A z - c := by
        filter_upwards [h, mem_nhdsWithin_of_mem_nhds hnear] with z hz hzmem
        rw [evalAt_sub_algebraMap _ (hrat _) hzmem c, hz]
      have h3 : Filter.Tendsto (fun z => A z - c) (𝓝[≠] c₀) (𝓝 0) := htend0.congr' heq
      have h4 : Filter.Tendsto (fun z => A z - c) (𝓝[≠] c₀) (𝓝 (A c₀ - c)) := hAlim.sub_const c
      have := tendsto_nhds_unique h4 h3
      rw [hc] at this
      exact (sub_eq_zero.1 this).symm

namespace BasicOpenEvaluation

theorem top_le_preimage_basicOpen_iff {X : Scheme.{0}} (R : Spec (CommRingCat.of ℂ) ⟶ X) (W : X.Opens)
    (e : ⊤ ≤ R ⁻¹ᵁ W) (r : Γ(X, W)) :
    ⊤ ≤ R ⁻¹ᵁ X.basicOpen r ↔ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (R.appLE W ⊤ e r) ≠ 0 := by
  have key : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ R ⁻¹ᵁ X.basicOpen r ↔
      (default : ↥(Spec (CommRingCat.of ℂ))) ∈ (Spec (CommRingCat.of ℂ)).basicOpen (R.appLE W ⊤ e r) := by
    rw [Scheme.basicOpen_appLE]
    constructor
    · intro h; exact ⟨trivial, h trivial⟩
    · rintro ⟨-, h⟩ p _
      rw [Subsingleton.elim p default]; exact h
  rw [key, basicOpen_eq_of_affine']
  show (_ ∉ (default : ↥(Spec (CommRingCat.of ℂ))).asIdeal) ↔ _
  rw [Scheme.default_asIdeal, Ideal.mem_bot]

theorem eval_mul_pow_eq {X : Scheme.{0}} (U₀ U : X.Opens) (h : Γ(X, U₀)) (hDU : X.basicOpen h ≤ U)
    (s : Γ(X, U)) (a : Γ(X, U₀)) (m : ℕ)
    (hay : X.presheaf.map (homOfLE hDU).op s * (X.presheaf.map (homOfLE (X.basicOpen_le h)).op h) ^ m =
      X.presheaf.map (homOfLE (X.basicOpen_le h)).op a)
    (R : Spec (CommRingCat.of ℂ) ⟶ X) (eU : ⊤ ≤ R ⁻¹ᵁ U) (e₀ : ⊤ ≤ R ⁻¹ᵁ U₀) (eD : ⊤ ≤ R ⁻¹ᵁ X.basicOpen h) :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (R.appLE U ⊤ eU s) *
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (R.appLE U₀ ⊤ e₀ h) ^ m =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (R.appLE U₀ ⊤ e₀ a) := by
  have e1 : R.appLE (X.basicOpen h) ⊤ eD (X.presheaf.map (homOfLE hDU).op s) = R.appLE U ⊤ eU s := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have e2 : ∀ b : Γ(X, U₀), R.appLE (X.basicOpen h) ⊤ eD (X.presheaf.map (homOfLE (X.basicOpen_le h)).op b) =
      R.appLE U₀ ⊤ e₀ b := by
    intro b; rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have := congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (R.appLE (X.basicOpen h) ⊤ eD z)) hay
  simp only [map_mul, map_pow, e1, e2] at this
  exact this

end BasicOpenEvaluation

open BasicOpenEvaluation in

theorem solution
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated pY] [LocallyOfFiniteType pY]
    (w : Place ℂ F → {P : Spec (CommRingCat.of ℂ) ⟶ Y // P ≫ pY = 𝟙 _})
    (hw : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (φ : Γ(Y, U)),
      IsOpen {v : Place ℂ F | ⊤ ≤ (w v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
            (extChartAt 𝓘(ℂ, ℂ) v v))
    (U : Y.Opens) (hU : IsAffineOpen U) (hne : ∃ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U) (φ : Γ(Y, U)) :
    ∃! ξ : F, ∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
      ξ ∈ v.toValuationSubring ∧ Place.evalAt v ξ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ) := by
  classical
  set O : Set (Place ℂ F) := {v | ⊤ ≤ (w v).1 ⁻¹ᵁ U} with hO_def
  have hO : IsOpen O := (hw U hU 1).1
  obtain ⟨G, hG, hGd⟩ := (hw U hU φ).2

  have hfin : Set.Finite {v : Place ℂ F | ¬ (⊤ ≤ (w v).1 ⁻¹ᵁ U)} := by
    rcases AlgebraicCurve.Place.forall_not_le_preimage_or_finite_setOf_of_differentiableAt_appLE_of_isSeparated
      F hfg hF pY w hw U hU with h | h
    · obtain ⟨v, hv⟩ := hne; exact absurd hv (h v)
    · exact h

  let g : Place ℂ F → ℂ := fun v => if ⊤ ≤ (w v).1 ⁻¹ᵁ U then G v else 0
  have hgO : ∀ v ∈ O, g v = G v := fun v hv => if_pos hv

  have hGan : ∀ v ∈ O, AnalyticAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) :=
    fun v hv => analyticAt_extChartAt_symm_of_forall_differentiableAt G O hO hGd v hv

  have hgmer : ∀ v : Place ℂ F, MeromorphicAt (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) (extChartAt 𝓘(ℂ, ℂ) v v) := by
    intro v
    by_cases hvO : v ∈ O
    · have h1 : (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)]
          (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) := by
        have hc : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) := continuousAt_extChartAt_symm v
        have : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v), (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O := by
          apply hc.preimage_mem_nhds
          rw [extChartAt_to_inv]; exact hO.mem_nhds hvO
        exact this.mono (fun z hz => hgO _ hz)
      exact (hGan v hvO).meromorphicAt.congr (h1.symm.filter_mono nhdsWithin_le_nhds)
    ·
      set c := extChartAt 𝓘(ℂ, ℂ) v with hc_def

      obtain ⟨_, ⟨U'', hU'', rfl⟩, hyU'', -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((w v).1.base default)) isOpen_univ
      have hv'' : ⊤ ≤ (w v).1 ⁻¹ᵁ (U'' : Y.Opens) := by
        intro p _; rw [Subsingleton.elim p default]; exact hyU''
      have hO'' : IsOpen {u : Place ℂ F | ⊤ ≤ (w u).1 ⁻¹ᵁ (U'' : Y.Opens)} := (hw U'' hU'' 1).1

      have hOv : IsOpen {u : Place ℂ F | u ∈ O ∨ u = v} := by
        have : {u : Place ℂ F | u ∈ O ∨ u = v} = ({u : Place ℂ F | ¬ (⊤ ≤ (w u).1 ⁻¹ᵁ U)} \ {v})ᶜ := by
          ext u; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_diff, Set.mem_singleton_iff, not_and, not_not]
          show u ∈ O ∨ u = v ↔ (¬ (u ∈ O) → u = v)
          tauto
        rw [this, isOpen_compl_iff]
        exact (hfin.subset Set.diff_subset).isClosed

      have hN : c.target ∩ c.symm ⁻¹' (c.source ∩ ({u | ⊤ ≤ (w u).1 ⁻¹ᵁ (U'' : Y.Opens)} ∩ {u | u ∈ O ∨ u = v})) ∈ 𝓝 (c v) := by
        apply Filter.inter_mem (extChartAt_target_mem_nhds v)
        apply (continuousAt_extChartAt_symm v).preimage_mem_nhds
        rw [hc_def, extChartAt_to_inv]
        exact ((isOpen_extChartAt_source v).inter (hO''.inter hOv)).mem_nhds ⟨mem_extChartAt_source v, hv'', Or.inr rfl⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN

      set z₁ : ℂ := c v + ((r / 2 : ℝ) : ℂ) with hz₁
      have hz₁ball : z₁ ∈ Metric.ball (c v) r := by
        rw [Metric.mem_ball, hz₁, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        linarith
      have hz₁ne : z₁ ≠ c v := by
        intro h
        have h2 : ((r / 2 : ℝ) : ℂ) = 0 := add_left_cancel (a := c v) (by rw [← hz₁, h, add_zero])
        have : (r / 2 : ℝ) = 0 := by exact_mod_cast h2
        linarith
      obtain ⟨hz₁t, hz₁s, hz₁'', hz₁O⟩ := hball hz₁ball
      have hv₁ne : c.symm z₁ ≠ v := by
        intro h
        apply hz₁ne
        have h' : c.symm z₁ = c.symm (c v) := by rw [h, hc_def, extChartAt_to_inv]
        exact c.symm.injOn hz₁t (by rw [c.symm_source]; exact mem_extChartAt_target v) h'
      have hv₁O : ⊤ ≤ (w (c.symm z₁)).1 ⁻¹ᵁ U := hz₁O.resolve_right hv₁ne
      have hy₁U : (w (c.symm z₁)).1.base default ∈ U := hv₁O (show default ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)
      have hy₁U'' : (w (c.symm z₁)).1.base default ∈ (U'' : Y.Opens) :=
        hz₁'' (show default ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)
      obtain ⟨b, hbU, hy₁b⟩ := hU''.exists_basicOpen_le ⟨(w (c.symm z₁)).1.base default, hy₁U⟩ hy₁U''

      obtain ⟨Gb, hGb, hGbd⟩ := (hw U'' hU'' b).2
      have hGb_an : AnalyticAt ℂ (fun z : ℂ => Gb (c.symm z)) (c v) :=
        analyticAt_extChartAt_symm_of_forall_differentiableAt Gb _ hO'' hGbd v hv''
      have hGb_on : AnalyticOnNhd ℂ (fun z : ℂ => Gb (c.symm z)) (Metric.ball (c v) r) := by
        intro z hz
        obtain ⟨hzt, hzs, hz'', -⟩ := hball hz
        exact analyticAt_extChartAt_symm_of_mem_of_forall_differentiableAt Gb _ hO'' hGbd v ⟨hzt, hzs, hz''⟩
      have hGb_v₁ : Gb (c.symm z₁) ≠ 0 := by
        rw [hGb _ hz₁'']
        exact (top_le_preimage_basicOpen_iff (w (c.symm z₁)).1 U'' hz₁'' b).1
          (fun p _ => by rw [Subsingleton.elim p default]; exact hy₁b)
      have hne_ev : ∀ᶠ z in 𝓝[≠] (c v), Gb (c.symm z) ≠ 0 := by
        rcases hGb_an.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
        · exfalso
          have := hGb_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (c v) r).isPreconnected
            (Metric.mem_ball_self hr) h0 hz₁ball
          exact hGb_v₁ this
        · exact h1

      letI := hU''.isLocalization_basicOpen b
      obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hay⟩ :=
        IsLocalization.surj (Submonoid.powers b) (Y.presheaf.map (homOfLE hbU).op φ)
      have hay' : Y.presheaf.map (homOfLE hbU).op φ *
          (Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b) ^ m =
          Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op a := by
        have := hay; simp only [map_pow] at this; exact this
      obtain ⟨Ga, hGa, hGad⟩ := (hw U'' hU'' a).2
      have hGa_an : AnalyticAt ℂ (fun z : ℂ => Ga (c.symm z)) (c v) :=
        analyticAt_extChartAt_symm_of_forall_differentiableAt Ga _ hO'' hGad v hv''
      have key : ∀ᶠ z in 𝓝[≠] (c v), g (c.symm z) = Ga (c.symm z) / Gb (c.symm z) ^ m := by
        have hball' : ∀ᶠ z in 𝓝[≠] (c v), z ∈ Metric.ball (c v) r := nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)
        filter_upwards [hne_ev, hball'] with z hz hzb
        obtain ⟨hzt, hzs, hz'', -⟩ := hball hzb
        have hbval : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w (c.symm z)).1.appLE (U'' : Y.Opens) ⊤ hz'') b) ≠ 0 := by
          rw [← hGb _ hz'']; exact hz
        have huD : ⊤ ≤ (w (c.symm z)).1 ⁻¹ᵁ Y.basicOpen b := (top_le_preimage_basicOpen_iff _ _ hz'' b).2 hbval
        have huU : ⊤ ≤ (w (c.symm z)).1 ⁻¹ᵁ U := le_trans huD (fun p hp => hbU hp)
        have hgu : g (c.symm z) = G (c.symm z) := if_pos huU
        rw [hgu, hG _ huU, hGa _ hz'', hGb _ hz'', eq_div_iff (pow_ne_zero m hbval)]
        exact eval_mul_pow_eq (U'' : Y.Opens) U b hbU φ a m hay' (w (c.symm z)).1 huU hz'' huD
      refine ((hGa_an.meromorphicAt).div ((hGb_an.meromorphicAt).pow m)).congr ?_
      exact key.mono (fun z hz => by simp only [Pi.div_apply, Pi.pow_apply]; exact hz.symm)
  obtain ⟨ξ, hξ⟩ := AlgebraicCurve.exists_eventuallyEq_evalAt_of_meromorphicAt F hfg hF g hgmer

  have hex : ∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
      ξ ∈ v.toValuationSubring ∧ Place.evalAt v ξ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ) := by
    intro v hv
    have hvO : v ∈ O := hv

    have h1 : (fun z : ℂ => g ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) v v)]
        (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z)) := by
      have hc : ContinuousAt (extChartAt 𝓘(ℂ, ℂ) v).symm (extChartAt 𝓘(ℂ, ℂ) v v) := continuousAt_extChartAt_symm v
      have : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) v v), (extChartAt 𝓘(ℂ, ℂ) v).symm z ∈ O := by
        apply hc.preimage_mem_nhds
        rw [extChartAt_to_inv]; exact hO.mem_nhds hvO
      exact this.mono (fun z hz => hgO _ hz)
    have h2 := ((hξ v).symm.trans (h1.filter_mono nhdsWithin_le_nhds))
    have := mem_toValuationSubring_and_evalAt_eq_of_eventuallyEq_analyticAt F hfg hF ξ v _ (hGan v hvO) h2
    rw [extChartAt_to_inv, hG v hv] at this
    exact this

  refine ⟨ξ, hex, fun ξ' hξ' => ?_⟩

  by_contra hne'
  have hd0 : ξ' - ξ ≠ 0 := sub_ne_zero.2 hne'

  have hrat : ∀ v : Place ℂ F, v.IsRational := by
    intro v
    haveI : Module.Finite ℂ v.ResidueField := IsCurveOver.finiteResidue v
    haveI : Algebra.IsIntegral ℂ v.ResidueField := Algebra.IsIntegral.of_finite ℂ v.ResidueField
    exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := v.ResidueField)).2

  have hord : ∀ v ∈ O, v.ord (ξ' - ξ) ≠ 0 := by
    intro v hv
    obtain ⟨h1, h1v⟩ := hex v hv
    obtain ⟨h2, h2v⟩ := hξ' v hv
    have hmem : ξ' - ξ ∈ v.toValuationSubring := v.toValuationSubring.sub_mem h2 h1
    have hres : IsLocalRing.residue v.toValuationSubring ⟨ξ' - ξ, hmem⟩ = 0 := by
      have e : (⟨ξ' - ξ, hmem⟩ : v.toValuationSubring) = ⟨ξ', h2⟩ - ⟨ξ, h1⟩ := rfl
      rw [e, map_sub, ← Place.algebraMap_evalAt v (hrat v) h2, ← Place.algebraMap_evalAt v (hrat v) h1, h2v, h1v, sub_self]
    have hmax : (⟨ξ' - ξ, hmem⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring :=
      (IsLocalRing.residue_eq_zero_iff _).1 hres
    have hnu : ¬ IsUnit (⟨ξ' - ξ, hmem⟩ : v.toValuationSubring) := (IsLocalRing.mem_maximalIdeal _).1 hmax
    have hne1 : v.adicValuation (ξ' - ξ) ≠ 1 := fun h => hnu ((v.adicValuation_coe_eq_one_iff ⟨ξ' - ξ, hmem⟩).1 h)
    have hne0 : v.adicValuation (ξ' - ξ) ≠ 0 := v.adicValuation_ne_zero hd0
    intro h0
    apply hne1
    simp only [Place.ord, neg_eq_zero] at h0
    rw [← WithZero.exp_log hne0, h0, WithZero.exp_zero]

  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀O : v₀ ∈ O := hv₀
  have hOinf : O.Infinite := by
    let c := extChartAt 𝓘(ℂ, ℂ) v₀
    have hS : IsOpen (c.target ∩ c.symm ⁻¹' (c.source ∩ O)) :=
      (continuousOn_extChartAt_symm v₀).isOpen_inter_preimage (isOpen_extChartAt_target v₀)
        ((isOpen_extChartAt_source v₀).inter hO)
    have hmemS : c v₀ ∈ c.target ∩ c.symm ⁻¹' (c.source ∩ O) :=
      ⟨mem_extChartAt_target v₀, by
        show c.symm (c v₀) ∈ c.source ∩ O
        rw [extChartAt_to_inv]; exact ⟨mem_extChartAt_source v₀, hv₀O⟩⟩
    have hSinf : (c.target ∩ c.symm ⁻¹' (c.source ∩ O)).Infinite := infinite_of_mem_nhds (c v₀) (hS.mem_nhds hmemS)
    exact Set.infinite_of_injOn_mapsTo (f := c.symm) (fun x hx y hy hxy => c.symm.injOn hx.1 hy.1 hxy)
      (fun x hx => hx.2.2) hSinf

  obtain ⟨D, hD, -⟩ := (IsCurveOver.hasPrincipalDivisors (K := ℂ) (F := F)).exists_divisor (ξ' - ξ) hd0
  have hsub : O ⊆ (D.support : Set (Place ℂ F)) := fun v hv => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hD v]; exact hord v hv
  exact hOinf (D.support.finite_toSet.subset hsub)
end S_AlgebraicCurve_Place_existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-simp] ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry open AlgebraicCurve hiding exists_eventuallyEq_evalAt_of_meromorphicAt
open scoped Manifold ContDiff Topology

theorem AlgebraicCurve.Place.existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated pY] [LocallyOfFiniteType pY]
    (w : Place ℂ F → {P : Spec (CommRingCat.of ℂ) ⟶ Y // P ≫ pY = 𝟙 _})
    (hw : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (φ : Γ(Y, U)),
      IsOpen {v : Place ℂ F | ⊤ ≤ (w v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
            (extChartAt 𝓘(ℂ, ℂ) v v))
    (U : Y.Opens) (hU : IsAffineOpen U) (hne : ∃ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U) (φ : Γ(Y, U)) :
    ∃! ξ : F, ∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
      ξ ∈ v.toValuationSubring ∧ Place.evalAt v ξ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt.solution
end
section
namespace FermatProofs.S_AlgebraicCurve_CurveModel_existsUnique_hom_comp_eq_of_differentiableAt_appLE_of_isSeparated
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower
attribute [-instance] TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty TwoChartCech.Sections.mk.injEq
attribute [-simp] TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexClosedPoints

theorem top_le_preimage_iff {X : Scheme.{0}} (q : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens) :
    ⊤ ≤ q ⁻¹ᵁ U ↔ q.base (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h; exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h p _
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hp; exact h

theorem exists_mem_closedPoints {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType f] [Nonempty X] :
    ∃ x : X, x ∈ closedPoints X := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h := JacobsonSpace.closure_inter_closedPoints_eq_closure (isOpen_univ.isLocallyClosed (X := X))
  rw [Set.univ_inter, closure_univ] at h
  by_contra hne
  push Not at hne
  have h0 : closedPoints (X : Type) = ∅ := Set.eq_empty_iff_forall_notMem.mpr hne
  rw [h0, closure_empty] at h
  exact Set.empty_ne_univ h

end ComplexClosedPoints

open ComplexClosedPoints

theorem solution
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated pY] [LocallyOfFiniteType pY]
    (w : Place ℂ F → {P : Spec (CommRingCat.of ℂ) ⟶ Y // P ≫ pY = 𝟙 _})
    (hw : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (φ : Γ(Y, U)),
      IsOpen {v : Place ℂ F | ⊤ ≤ (w v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
            (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∃! W : M.C ⟶ Y, W ≫ pY = M.toBase ∧
      ∀ p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _},
        p.1 ≫ W = (w (M.pointEquivPlace p)).1 := by
  classical
  haveI : IsReduced M.C := inferInstance

  let I₀ : Type := {U : Y.Opens // IsAffineOpen U ∧ ∃ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U}

  have hA : ∀ i : I₀, Set.Finite {v : Place ℂ F | ¬ (⊤ ≤ (w v).1 ⁻¹ᵁ i.1)} := by
    intro i
    rcases AlgebraicCurve.Place.forall_not_le_preimage_or_finite_setOf_of_differentiableAt_appLE_of_isSeparated
        F hfg hF pY w hw i.1 i.2.1 with hall | hfin
    · obtain ⟨v, hv⟩ := i.2.2; exact absurd hv (hall v)
    · exact hfin

  have exists_opens_agree_mem := fun i : I₀ =>
    AlgebraicCurve.CurveModel.exists_opens_hom_comp_eq_of_existsUnique_evalAt_eq_appLE F M pY w i.1 i.2.1 (hA i)
      fun φ => AlgebraicCurve.Place.existsUnique_forall_mem_toValuationSubring_and_evalAt_eq_appLE_of_differentiableAt
        F hfg hF pY w hw i.1 i.2.1 i.2.2 φ
  choose V hVmem Wp hWp_over hWp_pt using exists_opens_agree_mem

  have hcov_closed : ∀ (x : M.C) (hx : x ∈ closedPoints M.C), ∃ i : I₀, x ∈ V i := by
    intro x hx
    set v : Place ℂ F := M.placeEquiv ⟨x, hx⟩ with hv
    obtain ⟨_, ⟨U, hUaff, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ ((w v).1.base (IsLocalRing.closedPoint ℂ))) isOpen_univ
    have hvU : ⊤ ≤ (w v).1 ⁻¹ᵁ U := (top_le_preimage_iff _ _).2 hyU
    refine ⟨⟨U, hUaff, v, hvU⟩, ?_⟩
    rw [hVmem]
    intro hx'
    exact hvU
  have hne : Nonempty I₀ := by
    obtain ⟨x, hx⟩ := exists_mem_closedPoints M.toBase
    obtain ⟨i, -⟩ := hcov_closed x hx
    exact ⟨i⟩
  have hcov : ∀ x : M.C, ∃ i : I₀, x ∈ V i := by
    intro x
    by_cases hx : x ∈ closedPoints M.C
    · exact hcov_closed x hx
    · obtain ⟨i⟩ := hne
      exact ⟨i, (hVmem i x).2 fun hx' => absurd hx' hx⟩

  let 𝒱 : M.C.OpenCover :=
    { I₀ := I₀
      X := fun i => (V i : Scheme.{0})
      f := fun i => (V i).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, inferInstance⟩
        obtain ⟨i, hi⟩ := hcov x
        exact ⟨i, by simpa using hi⟩ }

  have hcompat : ∀ i j : I₀, pullback.fst (𝒱.f i) (𝒱.f j) ≫ Wp i = pullback.snd (𝒱.f i) (𝒱.f j) ≫ Wp j := by
    intro i j
    haveI : IsReduced (pullback (𝒱.f i) (𝒱.f j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (𝒱.f i) (𝒱.f j) ≫ (V i).ι)
    have hfi : (pullback.fst (𝒱.f i) (𝒱.f j) ≫ Wp i) ≫ pY =
        pullback.fst (𝒱.f i) (𝒱.f j) ≫ (V i).ι ≫ M.toBase := by
      rw [Category.assoc, hWp_over]
    have hfj : (pullback.snd (𝒱.f i) (𝒱.f j) ≫ Wp j) ≫ pY =
        pullback.fst (𝒱.f i) (𝒱.f j) ≫ (V i).ι ≫ M.toBase := by
      rw [Category.assoc, hWp_over, ← Category.assoc, ← pullback.condition, Category.assoc]
    refine AlgebraicGeometry.ext_of_forall_comp_eq_of_isAlgClosed
      (pullback.fst (𝒱.f i) (𝒱.f j) ≫ (V i).ι ≫ M.toBase) pY hfi hfj fun x hx => ?_
    let p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _} :=
      ⟨x ≫ pullback.fst (𝒱.f i) (𝒱.f j) ≫ (V i).ι, by simpa [Category.assoc] using hx⟩
    have h1 := hWp_pt i p (x ≫ pullback.fst (𝒱.f i) (𝒱.f j)) (by simp [p])
    have h2 := hWp_pt j p (x ≫ pullback.snd (𝒱.f i) (𝒱.f j))
      (by simp only [p, Category.assoc]; rw [← pullback.condition])
    rw [← Category.assoc, h1, ← Category.assoc, h2]

  let W : M.C ⟶ Y := 𝒱.glueMorphisms Wp hcompat
  have hWι : ∀ i, 𝒱.f i ≫ W = Wp i := 𝒱.ι_glueMorphisms Wp hcompat
  have hWover : W ≫ pY = M.toBase := by
    refine 𝒱.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, hWι, hWp_over]
  have hWpt : ∀ p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _},
      p.1 ≫ W = (w (M.pointEquivPlace p)).1 := by
    intro p
    have hxc : p.1.base (IsLocalRing.closedPoint ℂ) ∈ closedPoints M.C := by
      rw [← pointEquivClosedPoint_apply_coe M.toBase p]; exact (pointEquivClosedPoint M.toBase p).2
    obtain ⟨i, hi⟩ := hcov_closed _ hxc
    have hrange : Set.range p.1.base ⊆ Set.range (V i).ι.base := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ), Scheme.Opens.range_ι]
      exact hi
    let q := IsOpenImmersion.lift (V i).ι p.1 hrange
    have hq : q ≫ (V i).ι = p.1 := IsOpenImmersion.lift_fac _ _ _
    rw [← hq, Category.assoc]
    change q ≫ (𝒱.f i ≫ W) = _
    rw [hWι, hWp_pt i p q hq]
  refine ⟨W, ⟨hWover, hWpt⟩, ?_⟩

  rintro W' ⟨hW'over, hW'pt⟩
  exact AlgebraicGeometry.ext_of_forall_comp_eq_of_isAlgClosed M.toBase pY hW'over hWover
    fun x hx => by rw [hW'pt ⟨x, hx⟩, hWpt ⟨x, hx⟩]
end
end S_AlgebraicCurve_CurveModel_existsUnique_hom_comp_eq_of_differentiableAt_appLE_of_isSeparated
end FermatProofs
end
section
attribute [-instance] AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy ModularCurve.Gamma0Pair.isElliptic AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower
attribute [-instance] TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] ModularCurve.coe_nodeEquivOfPlaces_apply ModularCurve.widthOfPlaces_mk ModularCurve.smulNodePairEmb_apply ModularCurve.card_nodePairsOfPlaces ModularCurve.smulNodePair_snd ModularCurve.smulNodePair_fst ModularCurve.coe_nodeEquivOfPlaces_symm_apply ModularCurve.coe_jGeomGen ModularCurve.coe_jNGeomGen ModularCurve.coe_uniformizerMod ModularCurve.qSeriesBar_jInvariantElement ModularCurve.qInftyPlaceMod_toValuationSubring ModularCurve.qInftyPlaceBar_toValuationSubring ModularCurve.qSeriesBar_zero ModularCurve.qSeriesBar_add ModularCurve.cuspInftyFull_toValuationSubring ModularCurve.qInftyPlaceRat_toValuationSubring ModularCurve.qSeriesBar_mul ModularCurve.qSeriesBar_div ModularCurve.qSeriesBar_eq_zero_iff ModularCurve.coe_uniformizerBar ModularCurve.qSeriesBar_pow ModularCurve.cuspInfty_toValuationSubring ModularCurve.qSeriesBar_one ModularCurve.qSeriesBar_inv ModularCurve.qSeriesBar_sub ModularCurve.qSeriesBar_neg ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat
attribute [-simp] ModularCurve.jExpansionAtQPowOverField_one AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
attribute [-simp] AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply ModularCurve.jValuesToDivisor_single ModularCurve.specializeModuli_single ModularCurve.specializePlace_def ModularCurve.gamma0PairMap_gen ModularCurve.moduliPointMapRingHom_mk ModularCurve.Gamma0Pair.mk.injEq ModularCurve.ModuliPoint.j_mk ModularCurve.Gamma0Pair.mk.sizeOf_spec ModularCurve.gamma0PairMap_toCurve WeierstrassCurve.Affine.variableChangeY_vcYInv WeierstrassCurve.Affine.vcXInv_variableChangeX WeierstrassCurve.Affine.Point.vcFun_zero
attribute [-simp] WeierstrassCurve.Affine.variableChangeX_vcXInv WeierstrassCurve.Affine.vcYInv_variableChangeY WeierstrassCurve.Affine.Point.vcInvFun_zero WeierstrassCurve.ratPointHom_apply WeierstrassCurve.ratPointMap_zero AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.Scheme.Modules.exteriorPower_obj AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty TwoChartCech.Sections.mk.injEq
attribute [-simp] TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0

set_option autoImplicit false

open CategoryTheory open AlgebraicGeometry hiding ext_of_forall_comp_eq_of_isAlgClosed open AlgebraicCurve hiding exists_eventuallyEq_evalAt_of_meromorphicAt
open scoped Manifold ContDiff Topology

theorem AlgebraicCurve.CurveModel.existsUnique_hom_comp_eq_of_differentiableAt_appLE_of_isSeparated
    (F : Type) [Field F] [Algebra ℂ F]
    (hfg : ∃ x : F, Transcendental ℂ x ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
    [IsCurveOver ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ f : F, f ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) f)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord f : WithTop ℤ))
    (M : CurveModel ℂ F)
    {Y : Scheme.{0}} (pY : Y ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated pY] [LocallyOfFiniteType pY]
    (w : Place ℂ F → {P : Spec (CommRingCat.of ℂ) ⟶ Y // P ≫ pY = 𝟙 _})
    (hw : ∀ (U : Y.Opens), IsAffineOpen U → ∀ (φ : Γ(Y, U)),
      IsOpen {v : Place ℂ F | ⊤ ≤ (w v).1 ⁻¹ᵁ U} ∧
      ∃ G : Place ℂ F → ℂ,
        (∀ (v : Place ℂ F) (h : ⊤ ≤ (w v).1 ⁻¹ᵁ U),
          G v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((w v).1.appLE U ⊤ h) φ)) ∧
        ∀ v : Place ℂ F, ⊤ ≤ (w v).1 ⁻¹ᵁ U →
          DifferentiableAt ℂ (fun z : ℂ => G ((extChartAt 𝓘(ℂ, ℂ) v).symm z))
            (extChartAt 𝓘(ℂ, ℂ) v v)) :
    ∃! W : M.C ⟶ Y, W ≫ pY = M.toBase ∧
      ∀ p : {p : Spec (CommRingCat.of ℂ) ⟶ M.C // p ≫ M.toBase = 𝟙 _},
        p.1 ≫ W = (w (M.pointEquivPlace p)).1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_CurveModel_existsUnique_hom_comp_eq_of_differentiableAt_appLE_of_isSeparated.solution
end
