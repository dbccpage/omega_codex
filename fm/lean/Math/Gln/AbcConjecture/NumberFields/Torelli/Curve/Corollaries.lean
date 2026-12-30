import Gln.AbcConjecture.NumberFields.Torelli.Curve.StatementGroups
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Integral
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.CauchyTransform

set_option linter.unusedVariables false
noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real
open Module (finrank)

theorem Surf.push_int [kit : PushforwardLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) (hi : S.AreaIntegrable h),
    Integrable (fun t : ℂ => ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ)) ∧
      S.int h = ∫ t : ℂ, ∑ᶠ P ∈ x ⁻¹' {t}, h P / (‖S.del 0 x P‖ ^ 2 : ℝ) :=
  @PushforwardLemmas.Surf_push_int kit
theorem Surf.push_lintegral [kit : PushforwardLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0) (hm : AEStronglyMeasurable (S.dens h) S.area) {V : Set ℂ} (hV : MeasurableSet V),
    ∫⁻ P in x ⁻¹' V, ‖S.dens h P‖ₑ ∂S.area =
      ∫⁻ t in V, ∑ᶠ P ∈ x ⁻¹' {t}, ‖h P / (‖S.del 0 x P‖ ^ 2 : ℝ)‖ₑ :=
  @PushforwardLemmas.Surf_push_lintegral kit
theorem Surf.IsIso.symm [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ),
    S'.IsIso S σ.symm :=
  @SurfaceIsoLemmas.Surf_IsIso_symm kit
theorem Surf.IsIso.pull_back [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U),
    S.pull p q (S.back S' σ p q a') ψ z = S'.pull p q a' (σ ∘ ψ) z :=
  @SurfaceIsoLemmas.Surf_IsIso_pull_back kit
theorem Surf.IsIso.back_back [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S'.back S σ.symm p q (S.back S' σ p q a') = a' :=
  @SurfaceIsoLemmas.Surf_IsIso_back_back kit
theorem Surf.IsIso.back_zero [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.back S' σ 0 0 a' = fun P => a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_back_zero kit
theorem Surf.IsIso.back_mul [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} {b' : S'.C → ℂ} {p' : ℤ} {q' : ℤ},
    S.back S' σ (p + p') (q + q') (fun Q => a' Q * b' Q) =
    fun P => S.back S' σ p q a' P * S.back S' σ p' q' b' P :=
  @SurfaceIsoLemmas.Surf_IsIso_back_mul kit
theorem Surf.IsIso.holAt_iff [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.HolAt p (S.back S' σ p 0 a') P ↔ S'.HolAt p a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_holAt_iff kit
theorem Surf.IsIso.merAt_iff [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.IsMeromorphicTensorAt p (S.back S' σ p 0 a') P ↔ S'.IsMeromorphicTensorAt p a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_meromorphicAt_iff kit
theorem Surf.IsIso.ord_eq [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {P : S.C} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.ord p (S.back S' σ p 0 a') P = S'.ord p a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_ord_eq kit
theorem Surf.IsIso.surfaceContDiffAt_pullback_iff [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {P : S.C} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ} {n : ℕ},
    S.SurfaceContDiffAt n p q (S.back S' σ p q a') P ↔ S'.SurfaceContDiffAt n p q a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_contDiffAt_iff kit
theorem Surf.IsIso.smoothAt_iff [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {P : S.C} {p : ℤ} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.SmoothAt p q (S.back S' σ p q a') P ↔ S'.SmoothAt p q a' (σ P) :=
  @SurfaceIsoLemmas.Surf_IsIso_smoothAt_iff kit
theorem Surf.IsIso.del_back [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {q : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.del q (S.back S' σ 0 q a') = S.back S' σ 1 q (S'.del q a') :=
  @SurfaceIsoLemmas.Surf_IsIso_del_back kit
theorem Surf.IsIso.delBar_pullback [kit : SurfaceIsoLemmas] : ∀ {S : Surf} {p : ℤ} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.delBar₂ p (S.back S' σ p 0 a') = S.back S' σ p 1 (S'.delBar₂ p a') :=
  @SurfaceIsoLemmas.Surf_IsIso_delBar_pullback kit
theorem Surf.IsIso.intble_iff [kit : SurfaceIsoIntegralLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.AreaIntegrable (S.back S' σ 1 1 a') ↔ S'.AreaIntegrable a' :=
  @SurfaceIsoIntegralLemmas.Surf_IsIso_integrable_iff kit
theorem Surf.IsIso.int_back [kit : SurfaceIsoIntegralLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.int (S.back S' σ 1 1 a') = S'.int a' :=
  @SurfaceIsoIntegralLemmas.Surf_IsIso_int_back kit
theorem Surf.IsIso.formNormSq_pullback_of_isIso [kit : SurfaceIsoIntegralLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.nsq (S.back S' σ 1 0 a') = S'.nsq a' :=
  @SurfaceIsoIntegralLemmas.Surf_IsIso_normSq_pullback kit
theorem Surf.IsIso.energy_back [kit : SurfaceIsoIntegralLemmas] : ∀ {S : Surf} {S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {a' : S'.C → ℂ},
    S.energy (S.back S' σ 1 1 a') = S'.energy a' :=
  @SurfaceIsoIntegralLemmas.Surf_IsIso_energy_back kit
theorem osgood [kit : OsgoodLemmas] : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (h : DifferentiableOn ℂ f U),
    AnalyticOnNhd ℂ f U :=
  @OsgoodLemmas.osgood kit
theorem osgood_lines [kit : OsgoodLemmas] : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U) (hc : ContinuousOn f U) (h : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0),
    AnalyticOnNhd ℂ f U :=
  @OsgoodLemmas.osgood_lines kit
theorem osgood_prod [kit : ParameterLemmas] : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ × E → F} {U : Set (ℂ × E)} (hU : IsOpen U) (hc : ContinuousOn f U) (h1 : ∀ x ∈ U, DifferentiableAt ℂ (fun t => f (t, x.2)) x.1) (h2 : ∀ x ∈ U, DifferentiableAt ℂ (fun y => f (x.1, y)) x.2),
    AnalyticOnNhd ℂ f U :=
  @ParameterLemmas.osgood_prod kit
theorem circle_param [kit : ParameterLemmas] : ∀ {E : Type} {F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : ℂ × E → F} {c : ℂ} {r : ℝ} {e : E} (hr : 0 ≤ r) (h : ∀ z ∈ sphere c r, AnalyticAt ℂ f (z, e)),
    AnalyticAt ℂ (fun y => ∮ z in C(c, r), f (z, y)) e ∧
      ∀ v, fderiv ℂ (fun y => ∮ z in C(c, r), f (z, y)) e v = ∮ z in C(c, r), fderiv ℂ f (z, e) (0, v) :=
  @ParameterLemmas.circle_param kit
theorem isPreconnected_ne_zero [kit : ParameterLemmas] : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ} (h : Differentiable ℂ f),
    IsPreconnected {z | f z ≠ 0} :=
  @ParameterLemmas.isPreconnected_ne_zero kit
theorem disc_sum [kit : DiscSumLemmas] : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : ℂ × E → ℂ} {c : ℂ} {e : E} {m : ℕ} (h : AnalyticAt ℂ f (c, e)) (hm : analyticOrderAt (fun z => f (z, e)) c = m),
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ A : E → Multiset ℂ,
      A e = Multiset.replicate m c ∧ (∀ᶠ y in 𝓝 e, (A y).card = m ∧ (∀ z ∈ A y, z ∈ ball c r) ∧
        ∀ z ∈ closedBall c r, analyticOrderAt (fun u => f (u, y)) z = ((A y).count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall c r) → AnalyticAt ℂ (fun y => ((A y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A y).map g).sum) e v =
          -planeResidue (fun z => fderiv ℂ f (z, e) (0, v) / f (z, e) * deriv g z) c :=
  @DiscSumLemmas.disc_sum kit
theorem multisetDivisor_apply [kit : MultisetDivisorLemmas] : ∀ {X : Type} (T : Multiset X) (P : X),
    divisorOfMultiset T P = (open Classical in T.count P : ℕ) :=
  @MultisetDivisorLemmas.multisetDivisor_apply kit
theorem multisetDivisor_add [kit : MultisetDivisorLemmas] : ∀ {X : Type} (T T' : Multiset X),
    divisorOfMultiset (T + T') = divisorOfMultiset T + divisorOfMultiset T' :=
  @MultisetDivisorLemmas.multisetDivisor_add kit
theorem multisetDivisor_degree [kit : MultisetDivisorLemmas] : ∀ {X : Type} (T : Multiset X),
    (divisorOfMultiset T).degree = T.card :=
  @MultisetDivisorLemmas.multisetDivisor_degree kit
theorem multisetDivisor_injective [kit : MultisetDivisorLemmas] : ∀ {X : Type},
    Function.Injective (divisorOfMultiset (X := X)) :=
  @MultisetDivisorLemmas.multisetDivisor_injective kit
theorem exists_multisetDivisor [kit : MultisetDivisorLemmas] : ∀ {X : Type} {D : X →₀ ℤ},
    (∃ T, divisorOfMultiset T = D) ↔ 0 ≤ D :=
  @MultisetDivisorLemmas.exists_multisetDivisor kit
theorem avoid [kit : AvoidanceLemmas] : ∀ {X A ι : Type} [AddCommGroup A] [Countable ι] (φ : X → A) (Θ : Set A) (h : ∀ a, {P | a + φ P ∈ Θ}.Finite ∨ ∀ P, a + φ P ∈ Θ) (m : ℕ) (O : Fin m → Set X) (hO : ∀ j, ¬(O j).Countable) (a : ι → A) (ha : ∀ i, ∃ y ∈ sums φ m, a i + y ∉ Θ),
    ∃ P : Fin m → X, Function.Injective P ∧ (∀ j, P j ∈ O j) ∧ ∀ i, a i + ∑ j, φ (P j) ∉ Θ :=
  @AvoidanceLemmas.avoid kit
theorem mem_sums [kit : AvoidanceLemmas] : ∀ {X A : Type} [AddCommGroup A] (φ : X → A) (m : ℕ) (a : A),
    a ∈ sums φ m ↔ ∃ P : Fin m → X, ∑ j, φ (P j) = a :=
  @AvoidanceLemmas.mem_sums kit
theorem mem_sums_add [kit : AvoidanceLemmas] : ∀ {X A : Type} [AddCommGroup A] (φ : X → A) (m n : ℕ) (a : A),
    a ∈ sums φ (m + n) ↔ ∃ b ∈ sums φ m, ∃ c ∈ sums φ n, b + c = a :=
  @AvoidanceLemmas.mem_sums_add kit
theorem Places.mem_L [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {f : F},
    f ∈ V.L D ↔ f = 0 ∨ 0 ≤ V.dv f + D :=
  @FunctionFieldPlaceLemmas.Places_mem_L kit
theorem Places.places_divisor_inv [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F),
    V.dv f⁻¹ = -V.dv f :=
  @FunctionFieldPlaceLemmas.Places_divisor_inv₂ kit
theorem Places.places_divisor_neg [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F),
    V.dv (-f) = V.dv f :=
  @FunctionFieldPlaceLemmas.Places_divisor_neg₂ kit
theorem Places.places_divisor_zpow [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F) (n : ℤ),
    V.dv (f ^ n) = n • V.dv f :=
  @FunctionFieldPlaceLemmas.Places_divisor_zpow₂ kit
theorem Places.places_divisor_smul [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (f : F) {r : ℂ} (hr : r ≠ 0),
    V.dv (r • f) = V.dv f :=
  @FunctionFieldPlaceLemmas.Places_divisor_smul₂ kit
theorem Places.places_divisor_add_of_lt [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} {g : F} {P : X} (hf : f ≠ 0) (hg : g ≠ 0) (h : V.dv f P < V.dv g P),
    f + g ≠ 0 ∧ V.dv (f + g) P = V.dv f P :=
  @FunctionFieldPlaceLemmas.Places_divisor_add_of_lt₂ kit
theorem Places.L_mono [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} (h : D ≤ E),
    V.L D ≤ V.L E :=
  @FunctionFieldPlaceLemmas.Places_L_mono kit
theorem Places.L_inf [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) (D E : X →₀ ℤ),
    V.L (D ⊓ E) = V.L D ⊓ V.L E :=
  @FunctionFieldPlaceLemmas.Places_L_inf kit
theorem Places.mul_mem_L [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} {f : F} {g : F} (hf : f ∈ V.L D) (hg : g ∈ V.L E),
    f * g ∈ V.L (D + E) :=
  @FunctionFieldPlaceLemmas.Places_mul_mem_L kit
theorem Places.L_eq_bot [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} (h : D.degree < 0),
    V.L D = ⊥ :=
  @FunctionFieldPlaceLemmas.Places_L_eq_bot kit
theorem Places.finite_L [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D : X →₀ ℤ),
    FiniteDimensional ℂ (V.L D) :=
  @FunctionFieldPlaceLemmas.Places_finite_L kit
theorem Places.l_mono [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} [Nonempty X] (h : D ≤ E),
    V.l D ≤ V.l E :=
  @FunctionFieldPlaceLemmas.Places_l_mono kit
theorem Places.l_add_single [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D : X →₀ ℤ) (P : X),
    V.l (D + Finsupp.single P 1) ≤ V.l D + 1 :=
  @FunctionFieldPlaceLemmas.Places_l_add_single kit
theorem Places.l_le_add [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} {E : X →₀ ℤ} [Nonempty X] (h : D ≤ E),
    (V.l E : ℤ) ≤ V.l D + (E - D).degree :=
  @FunctionFieldPlaceLemmas.Places_l_le_add kit
theorem Places.places_riemannRochDim_add_divisor [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} (hf : f ≠ 0) (D : X →₀ ℤ),
    V.l (D + V.dv f) = V.l D :=
  @FunctionFieldPlaceLemmas.Places_dimension_add_divisor kit
theorem Places.L_zero [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {f : F} [Nonempty X],
    f ∈ V.L 0 ↔ ∃ r : ℂ, f = algebraMap ℂ F r :=
  @FunctionFieldPlaceLemmas.Places_L_zero kit
theorem Places.l_zero [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X],
    V.l 0 = 1 :=
  @FunctionFieldPlaceLemmas.Places_l_zero kit
theorem Places.l_pos_iff [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X],
    0 < V.l D ↔ ∃ f ≠ 0, 0 ≤ V.dv f + D :=
  @FunctionFieldPlaceLemmas.Places_l_pos_iff kit
theorem Places.l_lt_iff [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] (P : X),
    V.l (D - Finsupp.single P 1) < V.l D ↔ ∃ f ≠ 0, 0 ≤ V.dv f + D ∧ V.dv f P + D P = 0 :=
  @FunctionFieldPlaceLemmas.Places_l_lt_iff kit
theorem Places.l_inf_sup [kit : FunctionFieldPlaceLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] (D E : X →₀ ℤ),
    V.l D + V.l E ≤ V.l (D ⊓ E) + V.l (D ⊔ E) :=
  @FunctionFieldPlaceLemmas.Places_l_inf_sup kit
theorem Places.riemannRoch_of_canonical_divisor [kit : RiemannRochLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Infinite X] {g : ℕ} (hg : 0 < g) (K : X →₀ ℤ) (h1 : ∀ D : X →₀ ℤ, D.degree = g → 0 < V.l D) (h2 : ∀ P, V.L (K + Finsupp.single P 1) ≤ V.L K) (h3 : V.l K = g),
    V.PlacesRiemannRoch g K :=
  @RiemannRochLemmas.Places_riemannRoch_of kit
theorem Places.PlacesRiemannRoch.large [kit : RiemannRochLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (hD : 2 * (g : ℤ) - 2 < D.degree),
    (V.l D : ℤ) = D.degree + 1 - g :=
  @RiemannRochLemmas.Places_riemannRoch_large kit
theorem Places.PlacesRiemannRoch.l_canonical [kit : RiemannRochLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K),
    V.l K = g :=
  @RiemannRochLemmas.Places_riemannRoch_dim_canonical kit
theorem Places.PlacesRiemannRoch.canonical [kit : RiemannRochLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {D : X →₀ ℤ} [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (hD : D.degree = 2 * g - 2) (hl : g ≤ V.l D),
    ∃ f ≠ 0, V.dv f + K = D :=
  @RiemannRochLemmas.Places_riemannRoch_canonical kit
theorem Places.PlacesRiemannRoch.approx [kit : RiemannRochLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (D : X →₀ ℤ) (T : Finset X) (R : X) (hR : R ∉ T),
    ∃ f ≠ 0, (∀ P ∈ T, V.dv f P = D P) ∧ ∀ P ≠ R, D P ≤ V.dv f P :=
  @RiemannRochLemmas.Places_riemannRoch_approx kit
theorem Places.PlacesRiemannRoch.finrank_adjoin [kit : DivisorDegreeLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) {x : F} (hx : V.dv x ≠ 0),
    Transcendental ℂ x ∧ FiniteDimensional (IntermediateField.adjoin ℂ {x}) F ∧
      (finrank (IntermediateField.adjoin ℂ {x}) F : ℤ) = ((-V.dv x) ⊔ 0).degree :=
  @DivisorDegreeLemmas.Places_riemannRoch_finrank_adjoin kit
theorem Places.exists_sys [kit : DivisorClassLemmas] : ∀ {F : Type} {X : Type} [Field F] [Algebra ℂ F] (V : Places F X) {A : Type} [AddCommGroup A] [Uncountable X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) (φ : X → A) (hi : Function.Injective φ) (hj : sums φ g = univ) (ha : ∀ D : X →₀ ℤ, D.degree = 0 → ((∃ f ≠ 0, V.dv f = D) ↔ (D.sum fun P n => n • φ P) = 0)),
    ∃ M : Sys X A g, M.φ = φ ∧ M.k = (K.sum fun P n => n • φ P) ∧
      ∀ D : X →₀ ℤ, M.h D.degree (D.sum fun P n => n • φ P) = V.l D :=
  @DivisorClassLemmas.Places_exists_sys kit
theorem Sys.sums_top [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)),
    sums M.φ (g + 1) = univ :=
  @DivisorClassSystemLemmas.Sys_sums_top kit
theorem Sys.symm [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (a : A),
    a ∈ sums M.φ g ↔ M.k - a ∈ sums M.φ g :=
  @DivisorClassSystemLemmas.Sys_symm kit
theorem Sys.unique [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {T T' : Multiset X} (h : M.h T.card (T.map M.φ).sum = 1) (hc : T'.card = T.card) (hs : (T'.map M.φ).sum = (T.map M.φ).sum),
    T' = T :=
  @DivisorClassSystemLemmas.Sys_unique kit
theorem Sys.meet [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {T : Multiset X} (hc : T.card = g + 1),
    (∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g) ∨
    (M.h (g + 1) (T.map M.φ).sum = 1 ∧ ∀ P, (T.map M.φ).sum - M.φ P ∈ sums M.φ g ↔ P ∈ T) :=
  @DivisorClassSystemLemmas.Sys_meet kit
theorem Sys.finite_or_all [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (a : A),
    {P | a + M.φ P ∈ sums M.φ g}.Finite ∨ ∀ P, a + M.φ P ∈ sums M.φ g :=
  @DivisorClassSystemLemmas.Sys_finite_or_all kit
theorem Sys.mem_iff [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) {r m : ℕ} (h : r + m = g) (a : A),
    a ∈ sums M.φ r ↔ ∀ y ∈ sums M.φ m, a + y ∈ sums M.φ g :=
  @DivisorClassSystemLemmas.Sys_mem_iff kit
theorem Sys.exists_neg [kit : DivisorClassSystemLemmas] : ∀ {X : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)),
    ∃ N : Sys X A (g + 1), N.φ = fun P => -M.φ P :=
  @DivisorClassSystemLemmas.Sys_exists_neg kit
theorem Sys.descent [kit : ClassSystemDescentLemmas] : ∀ {X : Type} {X' : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c a : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g) {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 ≤ g) (ha : ∀ Q, M'.φ Q - a ∈ sums M.φ (r + 1)),
    ∃ b, (∀ Q, M'.φ Q - b ∈ sums M.φ r) ∨ ∀ Q, b - M'.φ Q ∈ sums M.φ r :=
  @ClassSystemDescentLemmas.Sys_descent kit
theorem Sys.martens [kit : MartensLemmas] : ∀ {X : Type} {X' : Type} {A : Type} [AddCommGroup A] {g : ℕ} (M : Sys X A (g + 1)) (M' : Sys X' A (g + 1)) {c : A} (h : ∀ y, y ∈ sums M'.φ g ↔ y - c ∈ sums M.φ g),
    ∃ e, range M'.φ = (· + e) '' range M.φ ∨ range M'.φ = (e - ·) '' range M.φ :=
  @MartensLemmas.Sys_martens kit
theorem eq_one_of_trace_le [kit : TraceAmGmLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (hs : Submodule.span ℝ (Λ : Set W) = ⊤) {α : W →L[ℂ] W} (hp : α.IsPositive) (hi : Function.Injective α) (hl : ∀ l ∈ Λ, α l ∈ Λ) (ht : (LinearMap.trace ℂ W α.toLinearMap).re ≤ finrank ℂ W),
    α = 1 :=
  @TraceAmGmLemmas.eq_one_of_trace_le kit
theorem projection_of_le_one [kit : OrthogonalIdempotentLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (hs : Submodule.span ℝ (Λ : Set W) = ⊤) {α : W →L[ℂ] W} (hp : α.IsPositive) (hq : (1 - α).IsPositive) (hl : ∀ l ∈ Λ, α l ∈ Λ),
    ∃ K : Submodule ℂ W, α = K.starProjection :=
  @OrthogonalIdempotentLemmas.projection_of_le_one kit
theorem orth_of_sum [kit : OrthogonalIdempotentLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {n : ℕ} (K : Fin n → Submodule ℂ W) (h : ∀ w, ∑ k, (K k).starProjection w = w),
    (∀ k l, k ≠ l → K k ⟂ K l) ∧ ∑ k, finrank ℂ (K k) = finrank ℂ W :=
  @OrthogonalIdempotentLemmas.orth_of_sum kit
theorem Surf.stokes [kit : SurfaceStokesLemmas] : ∀ {S : Surf} {a : S.C → ℂ} (T : Finset S.C) (hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 a P) (hi : S.AreaIntegrable (S.delBar₂ 1 a)) (r : S.C → ℂ) (hr : ∀ P ∈ T, S.HasRes a P (r P)),
    S.int (S.delBar₂ 1 a) = -π * ∑ P ∈ T, r P :=
  @SurfaceStokesLemmas.Surf_stokes kit
theorem Surf.integral_delBar_eq_zero [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 1 0 a P),
    S.int (S.delBar₂ 1 a) = 0 :=
  @IntegrationByPartsLemmas.Surf_integral_delBar kit
theorem Surf.int_del [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 1 0 1 a P),
    S.int (S.del 1 a) = 0 :=
  @IntegrationByPartsLemmas.Surf_int_del kit
theorem Surf.integral_mul_delBar [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 p 0 a P) (hb : ∀ P, S.SurfaceContDiffAt 1 (1 - p) 0 b P),
    S.int (fun P => a P * S.delBar₂ (1 - p) b P) = -S.int fun P => S.delBar₂ p a P * b P :=
  @IntegrationByPartsLemmas.Surf_integral_mul_delBar kit
theorem Surf.int_mul_del [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {q : ℤ} (ha : ∀ P, S.SurfaceContDiffAt 1 0 q a P) (hb : ∀ P, S.SurfaceContDiffAt 1 0 (1 - q) b P),
    S.int (fun P => a P * S.del (1 - q) b P) = -S.int fun P => S.del q a P * b P :=
  @IntegrationByPartsLemmas.Surf_int_mul_del kit
theorem Surf.stokes_poles [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} (T : Finset S.C) (hc : ∀ P ∉ T, S.SurfaceContDiffAt 1 1 0 a P) (m : S.C → ℂ → ℂ) (hm : ∀ P ∈ T, S.PoleAt 1 a P (m P)),
    S.AreaIntegrable (S.delBar₂ 1 a) ∧ S.int (S.delBar₂ 1 a) = -π * ∑ P ∈ T, planeResidue (m P) (S.pt P) :=
  @IntegrationByPartsLemmas.Surf_stokes_poles kit
theorem Surf.sum_res [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} (ha : S.IsMeromorphicTensor 1 a) (T : Finset S.C) (hT : ∀ P ∉ T, 0 ≤ S.ord 1 a P),
    ∑ P ∈ T, S.res a P = 0 :=
  @IntegrationByPartsLemmas.Surf_sum_res kit
theorem Surf.IsDiv.degree_zero [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D),
    D.degree = 0 :=
  @IntegrationByPartsLemmas.Surf_IsDiv_degree_zero kit
theorem Surf.IsDiv.degree_eq [kit : IntegrationByPartsLemmas] : ∀ {S : Surf} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {D E : S.C →₀ ℤ} (ha : S.IsDiv p a D) (hb : S.IsDiv p b E),
    D.degree = E.degree :=
  @IntegrationByPartsLemmas.Surf_IsDiv_degree_eq kit
theorem Surf.fibres [kit : SurfaceFibreLemmas] : ∀ {S : Surf} {x : S.C → ℂ} (hx : S.Nice 0 x) (h0 : ¬ S.del 0 x =ᶠ[cofinite] 0),
    ∃ E : Multiset S.C, E ≠ 0 ∧
    (∀ P, P ∉ E ↔ S.HolAt 0 x P) ∧ ∀ t : ℂ, ∃ Z : Multiset S.C, Z.card = E.card ∧
      S.IsDiv 0 (fun P => x P - t) (divisorOfMultiset Z - divisorOfMultiset E) ∧ (∀ P, P ∈ Z ↔ P ∉ E ∧ x P = t) ∧
        (Z.Nodup ↔ ∀ P ∈ Z, S.del 0 x P ≠ 0) :=
  @SurfaceFibreLemmas.Surf_fibres kit
theorem Surf.const_of_del [kit : SurfaceFibreLemmas] : ∀ {S : Surf} {x : S.C → ℂ} (hx : S.IsMeromorphicTensor 0 x) (h0 : S.del 0 x =ᶠ[cofinite] 0),
    ∃ r, x =ᶠ[cofinite] fun _ => r :=
  @SurfaceFibreLemmas.Surf_const_of_del kit
theorem Surf.logFn_zero [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {h : S.C → ℂ},
    S.LogFn h 0 ↔ ∀ P, S.SurfaceContDiffAt 2 0 0 h P :=
  @LogSingularFunctionLemmas.Surf_logFn_zero kit
theorem Surf.LogFn.surfaceContDiffAt_two_of_logFn [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {P : S.C} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (h0 : m P = 0),
    S.SurfaceContDiffAt 2 0 0 h P :=
  @LogSingularFunctionLemmas.Surf_LogFn_contDiffAt kit
theorem Surf.LogFn.add [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (e : ∀ P, m P + n P = 0 → m P = 0),
    S.LogFn (fun P => h P + k P) (m + n) :=
  @LogSingularFunctionLemmas.Surf_LogFn_add kit
theorem Surf.LogFn.add' [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n),
    ∃ u, S.LogFn u (m + n) ∧ ∀ P, m P = 0 → n P = 0 → u P = h P + k P :=
  @LogSingularFunctionLemmas.Surf_LogFn_add' kit
theorem Surf.LogFn.const_mul [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (r : ℂ),
    S.LogFn (fun P => r * h P) (r • m) :=
  @LogSingularFunctionLemmas.Surf_LogFn_const_mul kit
theorem Surf.LogFn.intble_mul [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {b : S.C → ℂ} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m) (hb : ∀ P, S.SurfaceContDiffAt 0 1 1 b P),
    S.AreaIntegrable fun P => h P * b P :=
  @LogSingularFunctionLemmas.Surf_LogFn_integrable_mul kit
theorem Surf.LogFn.intble_lap [kit : LogSingularFunctionLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n),
    S.AreaIntegrable fun P => h P * S.lap k P :=
  @LogSingularFunctionLemmas.Surf_LogFn_integrable_laplacian kit
theorem Surf.LogFn.int_lap [kit : GreenFormulaLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {m : S.C →₀ ℂ} (hh : S.LogFn h m),
    S.int (S.lap h) = -π * m.sum fun _ r => r :=
  @GreenFormulaLemmas.Surf_LogFn_int_lap kit
theorem Surf.green [kit : GreenFormulaLemmas] : ∀ {S : Surf} {h : S.C → ℂ} {k : S.C → ℂ} {m : S.C →₀ ℂ} {n : S.C →₀ ℂ} (hh : S.LogFn h m) (hk : S.LogFn k n) (hd : Disjoint m.support n.support),
    S.int (fun P => h P * S.lap k P) + π * n.sum (fun P r => r * h P) =
      S.int (fun P => k P * S.lap h P) + π * m.sum fun P r => r * k P :=
  @GreenFormulaLemmas.Surf_green kit
theorem Surf.IsDiv.logFn [kit : GreenFormulaLemmas] : ∀ {S : Surf} {a : S.C → ℂ} {D : S.C →₀ ℤ} (ha : S.IsDiv 0 a D) (hn : S.Nice 0 a),
    S.LogFn (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) (D.mapRange (↑) Int.cast_zero) ∧
      ∀ P, D P = 0 → S.lap (fun P => (Real.log (‖a P‖ ^ 2) : ℝ)) P = 0 :=
  @GreenFormulaLemmas.Surf_IsDiv_logFn kit
theorem Surf.formNormSq_del_eq_neg_int_lap [kit : DirichletIntegralLemmas] : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P),
    (S.nsq (S.del 0 h) : ℂ) = -S.int fun P => S.lap h P * conj (h P) :=
  @DirichletIntegralLemmas.Surf_normSq_del kit
theorem Surf.const_of_lap [kit : DirichletIntegralLemmas] : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SurfaceContDiffAt 2 0 0 h P) (h0 : S.lap h = 0),
    ∃ r, h = fun _ => r :=
  @DirichletIntegralLemmas.Surf_const_of_lap kit
theorem Surf.energy_lap [kit : DirichletIntegralLemmas] : ∀ {S : Surf} {h : S.C → ℂ} (hc : ∀ P, S.SmoothAt 0 0 h P),
    S.energy (S.lap h) = S.nsq (S.del 0 h) :=
  @DirichletIntegralLemmas.Surf_energy_lap kit
theorem Surf.exists_functionField₂ [kit : FunctionFieldExistenceLemmas] : ∀ (S : Surf),
    Nonempty S.MeromorphicFunctionField₃ :=
  @FunctionFieldExistenceLemmas.Surf_exists_functionField kit
theorem Principal.span [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} (h : Principal Λ),
    Submodule.span ℝ (Λ : Set W) = ⊤ :=
  @ThetaLevelLemmas.Principal_span kit
theorem Theta.level [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {s : W → ℂ} (h : Theta Λ s),
    Level Λ 1 s :=
  @ThetaLevelLemmas.Theta_level kit
theorem Level.analytic [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (z : W),
    AnalyticAt ℂ (hol n s) z :=
  @ThetaLevelLemmas.Level_analytic kit
theorem Level.continuous [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Continuous s :=
  @ThetaLevelLemmas.Level_continuous kit
theorem Level.norm_add [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ) (z : W),
    ‖s (z + l)‖ = ‖s z‖ :=
  @ThetaLevelLemmas.Level_norm_add kit
theorem Level.hol_add [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ),
    ∃ r : ℂ, r ≠ 0 ∧ ∀ z, hol n s (z + l) = r * exp (π * n * ⟪l, z⟫_ℂ) * hol n s z :=
  @ThetaLevelLemmas.Level_hol_add kit
theorem Level.correctedLogDeriv_add_lattice [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) {l : W} (hl : l ∈ Λ) (v : W) {z : W} (hz : s z ≠ 0),
    logNormSqDeriv n s v (z + l) = logNormSqDeriv n s v z :=
  @ThetaLevelLemmas.Level_logDerivFunction_add kit
theorem Level.dense [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Dense {z | s z ≠ 0} :=
  @ThetaLevelLemmas.Level_dense kit
theorem Level.neg [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s),
    Level Λ n fun z => s (-z) :=
  @ThetaLevelLemmas.Level_neg kit
theorem Level.shift [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W),
    Level Λ n fun z => exp (π * I * n * sy e z) * s (z - e) :=
  @ThetaLevelLemmas.Level_shift kit
theorem Level.restrict [kit : ThetaLevelLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (K : Submodule ℂ W) {w : W} (hw : w ∈ Kᗮ) (h0 : ∃ y ∈ K, s (y + w) ≠ 0),
    Level (Λ.comap K.subtype.toAddMonoidHom) n fun y : K => s (y + w) :=
  @ThetaLevelLemmas.Level_restrict kit
theorem Curve.curve_localLift_near [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (P : c.C),
    ∀ᶠ z in 𝓝 (c.pt P), c.lf P z - c.x (c.loc P z) ∈ Λ ∧
    deriv (c.lf P) z = c.jac (c.loc P) z • c.vel (c.loc P z) :=
  @CurveLocalLiftLemmas.Curve_localLift_near₂ kit
theorem Curve.curve_chartCoeff_form [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (w : W) (P : c.C),
    c.rd 1 0 (c.form w) P =ᶠ[𝓝 (c.pt P)] fun z => ⟪w, deriv (c.lf P) z⟫_ℂ :=
  @CurveLocalLiftLemmas.Curve_inChart_form kit
theorem Curve.form_hol [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (w : W) (P : c.C),
    c.HolAt 1 (c.form w) P :=
  @CurveLocalLiftLemmas.Curve_form_hol kit
theorem Curve.mu_smooth [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (P : c.C),
    c.SmoothAt 1 1 c.mu P :=
  @CurveLocalLiftLemmas.Curve_mu_smooth kit
theorem Curve.continuous_mk [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    Continuous fun P => (c.x P : W ⧸ Λ) :=
  @CurveLocalLiftLemmas.Curve_continuous_mk kit
theorem Curve.isClosed_image [kit : CurveLocalLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    IsClosed c.image :=
  @CurveLocalLiftLemmas.Curve_isClosed_image kit
theorem Curve.lift_analytic [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} (h : c.Param ψ U) (hz : z ∈ U) {y : ℂ → W} (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ),
    AnalyticAt ℂ y z ∧ deriv y z = c.jac ψ z • c.vel (ψ z) :=
  @CurveLiftLemmas.Curve_lift_analytic kit
theorem Curve.exists_lift [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {ψ : ℂ → c.C} {z : ℂ} {r : ℝ} (h : c.Param ψ (ball z r)),
    ∃ y : ℂ → W, y z = c.x (ψ z) ∧ ∀ u ∈ ball z r,
    AnalyticAt ℂ y u ∧ y u - c.x (ψ u) ∈ Λ ∧ deriv y u = c.jac ψ u • c.vel (ψ u) :=
  @CurveLiftLemmas.Curve_exists_lift kit
theorem Curve.curve_chartCoeff_periodic [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {f : W → ℂ} (hf : ∀ l ∈ Λ, ∀ y, f (y + l) = f y) (P : c.C),
    c.rd 0 0 (fun Q => f (c.x Q)) P =ᶠ[𝓝 (c.pt P)] fun z => f (c.lf P z) :=
  @CurveLiftLemmas.Curve_inChart_periodic kit
theorem Curve.curve_velocity_push [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] (Λ' : AddSubgroup W') (T : W →L[ℂ] W') (h : ∀ l ∈ Λ, T l ∈ Λ') (e : W') (P : c.C),
    (c.push Λ' T h e).vel P = T (c.vel P) :=
  @CurveLiftLemmas.Curve_tangent_pushforward kit
theorem Curve.curve_sub_mem_of_velocity_eq_zero [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (h : ∀ P, c.vel P = 0) (P Q : c.C),
    c.x P - c.x Q ∈ Λ :=
  @CurveLiftLemmas.Curve_const_of_tangent_eq_zero kit
theorem Curve.curve_abelJacobi_divisorOfMultiset [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (T : Multiset c.C),
    c.aj (divisorOfMultiset T) = c.sum T :=
  @CurveLiftLemmas.Curve_abelJacobi_multisetDivisor kit
theorem Curve.curve_abelJacobi_add [kit : CurveLiftLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) (D E : c.C →₀ ℤ),
    c.aj (D + E) = c.aj D + c.aj E :=
  @CurveLiftLemmas.Curve_abelJacobi_add₂ kit
theorem Curve.Emb.param [kit : CurveEmbeddingLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {U : Set ℂ} {c : Curve Λ} (h : c.Emb) {y : ℂ → W} (hU : IsOpen U) (ha : AnalyticOnNhd ℂ y U) (hm : MapsTo y U c.image) (hi : ∀ u ∈ U, ∀ v ∈ U, y u - y v ∈ Λ → u = v),
    ∃ ψ, c.Param ψ U ∧ ∀ u ∈ U, y u - c.x (ψ u) ∈ Λ :=
  @CurveEmbeddingLemmas.Curve_Emb_param kit
theorem Curve.Emb.finite_or_subset [kit : CurveEmbeddingLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {c' : Curve Λ} (h : c'.Emb),
    {P | c.x P ∈ c'.image}.Finite ∨ c.image ⊆ c'.image :=
  @CurveEmbeddingLemmas.Curve_Emb_finite_or_subset kit
theorem Curve.Emb.iso [kit : CurveEmbeddingLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c c' : Curve Λ} (h : c.Emb) (h' : c'.Emb) (e : c.image = c'.image),
    ∃ σ : c.C ≃ₜ c'.C,
    c.IsIso c'.toSurf σ ∧ (∀ P, c'.x (σ P) - c.x P ∈ Λ) ∧ (∀ w, c.back c'.toSurf σ 1 0 (c'.form w) = c.form w) ∧
      c.back c'.toSurf σ 1 1 c'.mu = c.mu :=
  @CurveEmbeddingLemmas.Curve_Emb_iso kit
theorem Curve.exists_class [kit : CurveClassLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    ∃ α : W →L[ℂ] W, α.IsPositive ∧ (∀ v w, c.gram v w = ⟪v, α w⟫_ℂ) ∧
    c.deg = LinearMap.trace ℂ W α.toLinearMap ∧ ∀ w, α w = 0 ↔ c.form w = 0 :=
  @CurveClassLemmas.Curve_exists_class kit
theorem Curve.minimal_iff [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ),
    c.Minimal ↔ c.MinimalIn ⊤ :=
  @MinimalCurveRestrictionLemmas.Curve_minimal_iff kit
theorem Curve.Minimal.shift [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Minimal) (e : W),
    (c.shift e).Minimal :=
  @MinimalCurveRestrictionLemmas.Curve_Minimal_shift kit
theorem Curve.Minimal.neg [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Minimal),
    c.neg.Minimal :=
  @MinimalCurveRestrictionLemmas.Curve_Minimal_neg kit
theorem Curve.MinimalIn.deg [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K),
    c.deg = Module.finrank ℂ K :=
  @MinimalCurveRestrictionLemmas.Curve_MinimalIn_deg kit
theorem Curve.MinimalIn.velocity_mem_of_minimalIn [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (P : c.C),
    c.vel P ∈ K :=
  @MinimalCurveRestrictionLemmas.Curve_MinimalIn_tangent_mem kit
theorem Curve.form_restrict [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K) (w : K),
    (c.restrict K hK).form w = c.form w :=
  @MinimalCurveRestrictionLemmas.Curve_form_restrict kit
theorem Curve.minimal_restrict [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {K : Submodule ℂ W} (hK : Splits Λ K) (h : ∀ v ∈ K, ∀ w ∈ K, c.gram v w = ⟪v, w⟫_ℂ),
    (c.restrict K hK).Minimal :=
  @MinimalCurveRestrictionLemmas.Curve_minimal_restrict kit
theorem Curve.MinimalIn.x_restrict [kit : MinimalCurveRestrictionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (h : c.MinimalIn K) (hK : Splits Λ K),
    ∃ w ∈ Kᗮ, ∀ P, c.x P - (c.restrict K hK).x P - w ∈ Λ :=
  @MinimalCurveRestrictionLemmas.Curve_MinimalIn_x_restrict kit
theorem Curve.exists_zeros [kit : SectionZerosLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] (c : Curve Λ) {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (e : W),
    (∃ Z, c.Zeros n s e Z) ↔ ∃ P, s (c.x P - e) ≠ 0 :=
  @SectionZerosLemmas.Curve_exists_zeros kit
theorem Curve.Zeros.unique [kit : SectionZerosLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {Z' : Multiset c.C} (hZ : c.Zeros n s e Z) (hZ' : c.Zeros n s e Z'),
    Z = Z' :=
  @SectionZerosLemmas.Curve_Zeros_unique kit
theorem Curve.Zeros.mem_iff [kit : SectionZerosLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (P : c.C),
    P ∈ Z ↔ s (c.x P - e) = 0 :=
  @SectionZerosLemmas.Curve_Zeros_mem_iff kit
theorem Curve.Zeros.add [kit : SectionZerosLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {l : W} (hl : l ∈ Λ),
    c.Zeros n s (e + l) Z :=
  @SectionZerosLemmas.Curve_Zeros_add kit
theorem Curve.Zeros.order [kit : SectionZerosLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {ψ : ℂ → c.C} {U : Set ℂ} {z : ℂ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (hψ : c.Param ψ U) (hz : z ∈ U) {y : ℂ → W} (hy : ∀ᶠ u in 𝓝 z, ContinuousAt y u ∧ y u - c.x (ψ u) ∈ Λ),
    analyticOrderAt (fun u => hol n s (y u - e)) z = (open Classical in Z.count (ψ z) : ℕ) :=
  @SectionZerosLemmas.Curve_Zeros_order kit
theorem Curve.Zeros.logFn [kit : LogNormSectionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z),
    c.LogFn (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) ((divisorOfMultiset Z).mapRange (↑) Int.cast_zero) ∧ ∀ P ∉ Z,
      c.del 0 (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = logNormSqDeriv n s (c.vel P) (c.x P - e) ∧
      c.lap (fun P => (Real.log (‖s (c.x P - e)‖ ^ 2) : ℝ)) P = -π * n * c.mu P :=
  @LogNormSectionLemmas.Curve_Zeros_logFn kit
theorem Curve.Zeros.card [kit : LogNormSectionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z),
    (Z.card : ℂ) = n * c.deg :=
  @LogNormSectionLemmas.Curve_Zeros_card kit
theorem Curve.Zeros.smoothAt_and_delb_translate_on_curve [kit : LogDerivFunctionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (v : W) (P : c.C),
    (c.rd 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P =ᶠ[𝓝[≠] (c.pt P)] fun z => logNormSqDeriv n s v (c.lf P z - e)) ∧ (P ∉ Z →
      c.SmoothAt 0 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P ∧
        c.delBar₂ 0 (fun Q => logNormSqDeriv n s v (c.x Q - e)) P = -π * n * conj (c.form v P)) :=
  @LogDerivFunctionLemmas.Curve_Zeros_logDerivFunction kit
theorem Curve.Zeros.div [kit : LogDerivFunctionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {Z' : Multiset c.C} {χ s' : W → ℂ} (h : Sec Λ n χ s) (h' : Sec Λ n χ s') (a : Hol n s) (a' : Hol n s') (hZ : c.Zeros n s e Z) (hZ' : c.Zeros n s' e Z'),
    c.IsDiv 0 (fun P => s (c.x P - e) / s' (c.x P - e)) (divisorOfMultiset Z - divisorOfMultiset Z') :=
  @LogDerivFunctionLemmas.Curve_Zeros_div kit
theorem Surf.MeromorphicFunctionField₃.eq_of_r [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {g : Φ.F} (h : Φ.r f =ᶠ[cofinite] Φ.r g),
    f = g :=
  @FunctionFieldValueLemmas.Surf_Fns_eq_of_r kit
theorem Surf.MeromorphicFunctionField₃.r_zero [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃),
    Φ.r 0 = fun _ => 0 :=
  @FunctionFieldValueLemmas.Surf_Fns_r_zero kit
theorem Surf.MeromorphicFunctionField₃.r_one [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃),
    Φ.r 1 = fun _ => 1 :=
  @FunctionFieldValueLemmas.Surf_Fns_r_one kit
theorem Surf.MeromorphicFunctionField₃.r_smul [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (t : ℂ) (f : Φ.F),
    Φ.r (t • f) =ᶠ[cofinite] fun P => t * Φ.r f P :=
  @FunctionFieldValueLemmas.Surf_Fns_r_smul kit
theorem Surf.MeromorphicFunctionField₃.r_sub [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f g : Φ.F),
    Φ.r (f - g) =ᶠ[cofinite] fun P => Φ.r f P - Φ.r g P :=
  @FunctionFieldValueLemmas.Surf_Fns_r_sub kit
theorem Surf.MeromorphicFunctionField₃.r_inv [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F),
    Φ.r f⁻¹ =ᶠ[cofinite] fun P => (Φ.r f P)⁻¹ :=
  @FunctionFieldValueLemmas.Surf_Fns_r_inv kit
theorem Surf.MeromorphicFunctionField₃.r_sum [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {ι : Type} (s : Finset ι) (F : ι → Φ.F),
    Φ.r (∑ i ∈ s, F i) =ᶠ[cofinite] fun P => ∑ i ∈ s, Φ.r (F i) P :=
  @FunctionFieldValueLemmas.Surf_Fns_r_sum kit
theorem Surf.MeromorphicFunctionField₃.r_aeval [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (q : Polynomial ℂ) (f : Φ.F),
    Φ.r (Polynomial.aeval f q) =ᶠ[cofinite] fun P => q.eval (Φ.r f P) :=
  @FunctionFieldValueLemmas.Surf_Fns_r_aeval kit
theorem Surf.MeromorphicFunctionField₃.holAt_iff [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) (f : Φ.F) (P : S.C),
    S.HolAt 0 (Φ.r f) P ↔ 0 ≤ Φ.V.dv f P :=
  @FunctionFieldValueLemmas.Surf_Fns_holAt_iff kit
theorem Surf.MeromorphicFunctionField₃.divisor_pos_iff [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} (hf : f ≠ 0) {P : S.C} (h : 0 ≤ Φ.V.dv f P),
    0 < Φ.V.dv f P ↔ Φ.r f P = 0 :=
  @FunctionFieldValueLemmas.Surface_functions_divisor_pos_iff kit
theorem Surf.MeromorphicFunctionField₃.isDiv_iff [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {D : S.C →₀ ℤ},
    (∃ a, S.IsDiv 0 a D) ↔ ∃ f ≠ 0, Φ.V.dv f = D :=
  @FunctionFieldValueLemmas.Surf_Fns_isDiv_iff kit
theorem Surf.MeromorphicFunctionField₃.exists_ratio [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hb : S.IsMeromorphicTensor p b),
    ∃ f, b =ᶠ[cofinite] fun P => Φ.r f P * a P :=
  @FunctionFieldValueLemmas.Surf_Fns_exists_ratio kit
theorem Surf.MeromorphicFunctionField₃.mem_L_iff [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {a : S.C → ℂ} {b : S.C → ℂ} {p : ℤ} {D : S.C →₀ ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hb : b =ᶠ[cofinite] fun P => Φ.r f P * a P),
    f ∈ Φ.V.L (K + D) ↔ ∀ P, ((-D P : ℤ) : WithTop ℤ) ≤ S.ord p b P :=
  @FunctionFieldValueLemmas.Surf_Fns_mem_L_iff kit
theorem Surf.MeromorphicFunctionField₃.exists_tensor [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {f : Φ.F} {a : S.C → ℂ} {p : ℤ} {K : S.C →₀ ℤ} (ha : S.IsDiv p a K) (hf : f ≠ 0),
    ∃ b, S.Nice p b ∧ S.IsDiv p b (Φ.V.dv f + K) ∧
    b =ᶠ[cofinite] fun P => Φ.r f P * a P :=
  @FunctionFieldValueLemmas.Surf_Fns_exists_tensor kit
theorem Surf.MeromorphicFunctionField₃.no_simple_pole [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {a : S.C → ℂ} {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K) (P : S.C),
    Φ.V.L (K + Finsupp.single P 1) ≤ Φ.V.L K :=
  @FunctionFieldValueLemmas.Surf_Fns_no_simple_pole kit
theorem Surf.MeromorphicFunctionField₃.exists_aut [kit : FunctionFieldValueLemmas] : ∀ {S : Surf} (Φ : S.MeromorphicFunctionField₃) {σ : S.C ≃ₜ S.C} (i : S.IsIso S σ),
    ∃ τ : Φ.F ≃ₐ[ℂ] Φ.F, ∀ f,
    (Φ.r (τ f) =ᶠ[cofinite] fun P => Φ.r f (σ P)) ∧ ∀ P, Φ.V.dv (τ f) P = Φ.V.dv f (σ P) :=
  @FunctionFieldValueLemmas.Surf_Fns_exists_aut kit
theorem Surf.enoughFunctions_of_riemannRoch [kit : EnoughFunctionsLemmas] : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.HasEnoughFunctions :=
  @EnoughFunctionsLemmas.Surf_rich_of_riemannRoch kit
theorem Surf.mittagLefflerForm_of_riemannRoch [kit : MittagLefflerFormLemmas] : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.MLForm :=
  @MittagLefflerFormLemmas.Surf_mittagLefflerForm_of_riemannRoch kit
theorem Surf.mittagLefflerFun_of_rr [kit : MittagLefflerFunctionLemmas] : ∀ {S : Surf} {g : ℕ} {a : S.C → ℂ} (h : S.SurfaceRiemannRoch g) {K : S.C →₀ ℤ} (ha : S.IsDiv 1 a K),
    S.MittagLefflerFunctionStatement :=
  @MittagLefflerFunctionLemmas.Surf_mittagLefflerFun_of_riemannRoch kit
theorem Surf.HasEnoughFunctions.sheet [kit : SheetSeparationLemmas] : ∀ {S : Surf} (h : S.HasEnoughFunctions) (Q : S.C),
    ∃ (x y : S.C → ℂ) (ψ : ℂ → S.C) (r : ℝ) (n : ℕ) (k : ℕ → ℂ → ℂ),
    0 < r ∧ S.Nice 0 x ∧ S.Nice 0 y ∧ S.Param ψ (ball 0 r) ∧ ψ 0 = Q ∧ (∀ z ∈ ball (0 : ℂ) r, x (ψ z) = z) ∧
    (∀ j, AnalyticOnNhd ℂ (k j) (ball 0 r)) ∧ ∀ P, S.HolAt 0 x P → x P ∈ ball (0 : ℂ) r → S.HolAt 0 y P ∧
      S.del 0 x P ≠ 0 ∧ ∑ j ∈ Finset.range n, k j (x P) * y P ^ j = indicator (ψ '' ball 0 r) 1 P :=
  @SheetSeparationLemmas.Exists_sheet_indicator_polynomial kit
theorem Surf.Polar.sum [kit : PolarPartLemmas] : ∀ {S : Surf} {p : ℤ} {ι : Type} (s : Finset ι) (A : ι → S.C → ℂ) (h : ∀ i ∈ s, ∃ T m, S.Polar p (A i) T m),
    ∃ T m, S.Polar p (fun P => ∑ i ∈ s, A i P) T m :=
  @PolarPartLemmas.Surf_Polar_sum kit
theorem Surf.Polar.exists_smoothAt_delb_eq_of_hasParts [kit : PolarPartLemmas] : ∀ {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (h : S.Polar p a T m) {b β : S.C → ℂ} (hb : S.HasParts p b T m) (hβ : ∀ P, S.SurfaceContDiffAt 0 p 1 β P) (e : S.delBar₂ p a =ᶠ[cofinite] β),
    ∃ u, (∀ P, S.SmoothAt p 0 u P) ∧ S.delBar₂ p u = β :=
  @PolarPartLemmas.Surf_Polar_modify kit
theorem Surf.Polar.pair [kit : PolarPartLemmas] : ∀ {S : Surf} {p : ℤ} {a : S.C → ℂ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (h : S.Polar p a T m) {b : S.C → ℂ} (hb : ∀ P, S.HolAt (1 - p) b P),
    S.int (fun P => b P * S.delBar₂ p a P) = -π * ∑ P ∈ T, planeResidue (m P * S.rd (1 - p) 0 b P) (S.pt P) :=
  @PolarPartLemmas.Surf_Polar_pair kit
theorem Surf.exists_polar [kit : PolarPartLemmas] : ∀ {S : Surf} {p : ℤ} {T : Finset S.C} {m : S.C → ℂ → ℂ} (hm : ∀ P ∈ T, MeromorphicAt (m P) (S.pt P)),
    ∃ a β, (∀ P ∉ T, S.SmoothAt p 0 a P) ∧
    (∀ P ∈ T, S.rd p 0 a P =ᶠ[𝓝[≠] S.pt P] m P) ∧ (∀ P, S.SmoothAt p 1 β P) ∧ ∀ P ∉ T, S.delBar₂ p a P = β P :=
  @PolarPartLemmas.Surf_exists_polar kit
theorem Surf.HasEnoughFunctions.solve_local [kit : LocalDelBarSolutionLemmas] : ∀ {S : Surf} (h : S.HasEnoughFunctions) (p : ℤ) (Q : S.C),
    ∃ O ∈ 𝓝 Q, ∀ β, (∀ P, S.SmoothAt p 1 β P) → tsupport β ⊆ O →
    ∃ a T m, S.Polar p a T m ∧ S.delBar₂ p a =ᶠ[cofinite] β :=
  @LocalDelBarSolutionLemmas.Surf_Rich_solve_delBar_local kit
theorem Surf.HasEnoughFunctions.solve [kit : SurfacePoissonLemmas] : ∀ {S : Surf} {p : ℤ} (h : S.HasEnoughFunctions) {β : S.C → ℂ} (hβ : ∀ P, S.SmoothAt p 1 β P),
    ∃ a T m, S.Polar p a T m ∧ S.delBar₂ p a =ᶠ[cofinite] β :=
  @SurfacePoissonLemmas.Surf_Rich_solve_delBar kit
theorem Surf.HasEnoughFunctions.dbar [kit : SurfacePoissonLemmas] : ∀ {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MittagLefflerFunctionStatement),
    S.Dbar :=
  @SurfacePoissonLemmas.Dbar_solvable_of_mittagLeffler kit
theorem Surf.HasEnoughFunctions.exists_delBar_eq_of_integral_eq_zero [kit : SurfacePoissonLemmas] : ∀ {S : Surf} (h : S.HasEnoughFunctions) (hm : S.MLForm) {ν : S.C → ℂ} (hν : ∀ P, S.SmoothAt 1 1 ν P) (h0 : S.int ν = 0),
    ∃ a, (∀ P, S.SmoothAt 1 0 a P) ∧ S.delBar₂ 1 a = ν :=
  @SurfacePoissonLemmas.Surf_Rich_delBar_onto_integral_zero kit
theorem Curve.Zeros.res_sum [kit : ResidueSumLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P ∈ Z, P ∈ T) {a : c.C → ℂ} (ha : ∀ P, c.HolAt 1 a P) (v : W),
    ∑ P ∈ T, planeResidue (c.dlog n s e v P * c.rd 1 0 a P) (c.pt P) =
      n * c.int fun P => a P * conj (c.form v P) :=
  @ResidueSumLemmas.Curve_Zeros_res_sum kit
theorem Curve.Zeros.dual [kit : ResidueSumLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} (h : Level Λ n s) {T : Finset c.C} (hZ : c.Zeros n s e T.val),
    ∃ ρ : c.C → W →L[ℂ] ℂ,
    (∀ P ∈ T, ρ P (c.vel P) = 1) ∧ ∀ a, (∀ P, c.HolAt 1 a P) → ∀ v,
      ∑ P ∈ T, ρ P v * a P = n * c.int fun P => a P * conj (c.form v P) :=
  @ResidueSumLemmas.Curve_Zeros_dual kit
theorem Curve.finite_or_all [kit : ResidueSumLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (a : W),
    ({P | s (a + c.x P) = 0}.Finite ∨ ∀ P, s (a + c.x P) = 0) ∧
    ({P | s (a - c.x P) = 0}.Finite ∨ ∀ P, s (a - c.x P) = 0) :=
  @ResidueSumLemmas.Curve_finite_or_all kit
theorem Curve.Zeros.eq_of_subset [kit : ResidueSumLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {K : Submodule ℂ W} (h : Level Λ 1 s) (hm : c.MinimalIn K) (hZ : c.Zeros 1 s e Z) {T : Multiset c.C} (hT : T.Nodup) (h0 : ∀ P ∈ T, s (c.x P - e) = 0),
    Z.card = finrank ℂ K ∧ T ≤ Z ∧ (T.card = finrank ℂ K → Z = T) :=
  @ResidueSumLemmas.Curve_Zeros_eq_of_subset kit
theorem Curve.Zeros.track [kit : ZeroContinuationLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P, P ∈ T ↔ P ∈ Z) (O : c.C → Set ℂ) (hO : ∀ P, O P ∈ 𝓝 (c.pt P)),
    ∃ A : c.C → W → Multiset ℂ,
      (∀ P ∈ T, A P e = Multiset.replicate (A P e).card (c.pt P) ∧ A P e ≠ 0) ∧
      (∀ᶠ y in 𝓝 e, c.Zeros n s y (∑ P ∈ T, (A P y).map (c.loc P)) ∧
        ∀ P ∈ T, (A P y).card = (A P e).card ∧ ∀ z ∈ A P y, z ∈ O P) ∧
      ∀ P ∈ T, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (O P) → AnalyticAt ℂ (fun y => ((A P y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A P y).map g).sum) e v = planeResidue (c.dlog n s e v P * deriv g) (c.pt P) :=
  @ZeroContinuationLemmas.Curve_Zeros_track kit
theorem Curve.Zeros.local_sum [kit : LocalZeroSumLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {Λ' : AddSubgroup W'} [DiscreteTopology Λ'] (h : Level Λ n s) (hZ : c.Zeros n s e Z) (m : c.toSurf.Map Λ') {β : W →L[ℂ] W'} (hβ : ∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P)),
    ∃ G : W → W', AnalyticAt ℂ G e ∧ fderiv ℂ G e = (n : ℂ) • β ∧
      ∀ᶠ y in 𝓝 e, ∃ Y, c.Zeros n s y Y ∧ m.curve.sum Y - G y ∈ Λ' :=
  @LocalZeroSumLemmas.Curve_Zeros_local_sum kit
theorem Curve.zeroSum [kit : CurveZeroSumLemmas] : ZeroSum :=
  @CurveZeroSumLemmas.Curve_zeroSum kit
theorem Curve.integral [kit : CurveZeroSumLemmas] : ∀ (h : HasTheta),
    Integral :=
  @CurveZeroSumLemmas.Curve_integral kit
theorem Curve.sumOne [kit : CurveSplittingLemmas] : ∀ (h : HasTheta),
    SumOne :=
  @CurveSplittingLemmas.Curve_sumOne kit
theorem Curve.split [kit : CurveSplittingLemmas] : ∀ (h : HasTheta),
    Split :=
  @CurveSplittingLemmas.Curve_split kit
theorem Curve.cycleOrth [kit : CurveSplittingLemmas] : CycleOrth :=
  @CurveSplittingLemmas.Curve_cycleOrth kit
theorem Curve.simple [kit : CurveSimpleLemmas] : Simple :=
  @CurveSimpleLemmas.Curve_simple kit
theorem Curve.vanish [kit : RiemannVanishingLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (h : Level Λ 1 s) (hm : c.Minimal) (hκ : ∀ e Z, c.Zeros 1 s e Z → c.sum Z + κ - e ∈ Λ) {T : Multiset c.C} (hT : T.card + 1 = finrank ℂ W),
    s (-(c.sum T + κ)) = 0 :=
  @RiemannVanishingLemmas.Curve_vanish kit
theorem Curve.onto [kit : RiemannConstantLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} (h : Level Λ 1 s) (hm : c.Minimal),
    sums c.cl (finrank ℂ W) = univ ∧ c.Jacobi ⊤ :=
  @RiemannConstantLemmas.Curve_onto kit
theorem Curve.exists_riemannConstant [kit : RiemannConstantLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} (h : Level Λ 1 s) (hm : c.Minimal),
    ∃ κ, c.RConst s κ :=
  @RiemannConstantLemmas.Curve_exists_riemannConstant kit
theorem Curve.RConst.good [kit : AllHolomorphicFormsLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} [Nontrivial W] (hκ : c.RConst s κ) (h : Level Λ 1 s) (hm : c.Minimal),
    c.Good s κ :=
  @AllHolomorphicFormsLemmas.Curve_RConst_good kit
theorem Curve.Good.emb [kit : AllHolomorphicFormsLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s),
    c.Emb :=
  @AllHolomorphicFormsLemmas.Curve_Good_emb kit
theorem Curve.Good.forms [kit : AllHolomorphicFormsLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s) (hm : c.Minimal),
    c.AllForms ⊤ :=
  @AllHolomorphicFormsLemmas.Curve_Good_forms kit
theorem Curve.Zeros.mul [kit : AbelSufficiencyLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {n' : ℕ} {χ χ' s' : W → ℂ} {Z' : Multiset c.C} (h : Sec Λ n χ s) (h' : Sec Λ n' χ' s') (a : Hol n s) (a' : Hol n' s'),
    Sec Λ (n + n') (χ * χ') (s * s') ∧ Hol (n + n') (s * s') ∧
      (c.Zeros n s e Z → c.Zeros n' s' e Z' → c.Zeros (n + n') (s * s') e (Z + Z')) :=
  @AbelSufficiencyLemmas.Curve_Zeros_mul kit
theorem Curve.Zeros.shift [kit : AbelSufficiencyLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C} {χ : W → ℂ} (h : Sec Λ n χ s) (a : Hol n s) (d : W),
    Sec Λ n (fun l => χ l * exp (2 * π * I * n * sy d l)) (fun z => exp (π * I * n * sy d z) * s (z - d)) ∧
      (c.Zeros n s (e + d) Z → c.Zeros n (fun z => exp (π * I * n * sy d z) * s (z - d)) e Z) :=
  @AbelSufficiencyLemmas.Curve_Zeros_shift kit
theorem Curve.Good.abelIf [kit : AbelSufficiencyLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} {κ : W} (hg : c.Good s κ) (h : Level Λ 1 s),
    c.AbelIf :=
  @AbelSufficiencyLemmas.Curve_Good_abelIf kit
theorem Curve.MinimalIn.exists_div [kit : CanonicalDivisorLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K) {w : W} (hw : w ∈ K) (h0 : w ≠ 0),
    ∃ D, c.IsDiv 1 (c.form w) D ∧ 0 ≤ D :=
  @CanonicalDivisorLemmas.Curve_MinimalIn_exists_div kit
theorem Curve.MinimalIn.general [kit : CanonicalDivisorLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K),
    c.General (finrank ℂ K) :=
  @CanonicalDivisorLemmas.Curve_MinimalIn_general kit
theorem Curve.AllForms.l_sub [kit : CanonicalDivisorLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (Φ : c.MeromorphicFunctionField₃) {a : c.C → ℂ} {D : c.C →₀ ℤ} (ha : c.IsDiv 1 a D) {T : Finset c.C} (hT : LinearIndepOn ℂ c.vel T),
    Φ.V.l (D - divisorOfMultiset T.val) + T.card = finrank ℂ K :=
  @CanonicalDivisorLemmas.Curve_AllForms_l_sub kit
theorem Curve.AbelIf.rr [kit : AbelTheoremLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} [Nontrivial W] (ha : c.AbelIf) (hm : c.Minimal) (hf : c.AllForms ⊤) (hj : c.Jacobi ⊤),
    c.SurfaceRiemannRoch (finrank ℂ W) ∧ c.Rigid ∧ c.Abel :=
  @AbelTheoremLemmas.Curve_abelIf_riemannRoch kit
theorem Curve.AllForms.project [kit : CurveHodgeLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) {β : c.C → ℂ} (hβ : ∀ P, c.SurfaceContDiffAt 0 0 1 β P),
    ∃ w ∈ K, ∀ b, (∀ P, c.HolAt 1 b P) → c.int (fun P => b P * (β P - conj (c.form w P))) = 0 :=
  @CurveHodgeLemmas.Curve_AllForms_project kit
theorem Curve.AllForms.poisson [kit : CurveHodgeLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (hr : c.HasEnoughFunctions) (h1 : c.MLForm) (h2 : c.Dbar),
    c.Poisson :=
  @CurveHodgeLemmas.Curve_AllForms_poisson kit
theorem Curve.AllForms.mittag [kit : CurveHodgeLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hf : c.AllForms K) (hm : c.MinimalIn K) (h2 : c.Dbar),
    c.Mittag K :=
  @CurveHodgeLemmas.Curve_AllForms_mittag kit
theorem Curve.Minimal.theory [kit : OneCurveLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {s : W → ℂ} [Nontrivial W] (hm : c.Minimal) (h : Level Λ 1 s),
    c.Theory ⊤ :=
  @OneCurveLemmas.Curve_Minimal_theory kit
theorem Curve.theory_of_restrict [kit : OneCurveLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} (hm : c.MinimalIn K) (hK : Splits Λ K) (h : (c.restrict K hK).Theory ⊤),
    c.Theory K :=
  @OneCurveLemmas.Curve_theory_of_restrict kit
theorem Curve.oneCurve [kit : OneCurveLemmas] : ∀ (h : HasTheta),
    OneCurve :=
  @OneCurveLemmas.Curve_oneCurve kit
theorem Curve.notProduct [kit : OneCurveLemmas] : ∀ (h : HasTheta),
    NotProduct :=
  @OneCurveLemmas.Curve_notProduct kit
theorem Curve.albanese [kit : AlbaneseLemmas] : ∀ (h : HasTheta),
    Albanese :=
  @AlbaneseLemmas.Curve_albanese kit
theorem Curve.Theory.sys [kit : RiemannTorelliLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} (h : c.Theory ⊤) (hm : c.Minimal) {g : ℕ} (hg : finrank ℂ W = g + 1),
    ∃ M : Sys c.C (W ⧸ Λ) (g + 1), M.φ = c.cl ∧ ∀ a D, c.IsDiv 1 a D → M.k = c.aj D :=
  @RiemannTorelliLemmas.Curve_Theory_sys kit
theorem Curve.riemann [kit : RiemannTorelliLemmas] : Riemann :=
  @RiemannTorelliLemmas.Curve_riemann kit
theorem Curve.torelliLaw [kit : RiemannTorelliLemmas] : ∀ (h : HasTheta),
    TorelliLaw :=
  @RiemannTorelliLemmas.Curve_torelliLaw kit
theorem Curve.symLaws [kit : CurveSymmetryLemmas] : ∀ (h : HasTheta),
    SymLaws :=
  @CurveSymmetryLemmas.Curve_symLaws kit
theorem Curve.Emb.invol [kit : CurveInvolutionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} (h : c.Emb) (he : (e - ·) '' c.image ⊆ c.image),
    ∃ σ, c.Invol e σ :=
  @CurveInvolutionLemmas.Curve_Emb_invol kit
theorem Curve.Invol.pencil [kit : CurveInvolutionLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) (hc : c.Theory K) {R : c.C} (hR : σ R ≠ R),
    ∃ X, c.Nice 0 X ∧ (∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) ∧
      ∀ t, ∃ P, P ≠ R ∧ P ≠ σ R ∧ X P = t :=
  @CurveInvolutionLemmas.Curve_Invol_pencil kit
theorem Curve.Invol.canonical [kit : InvolutionOddLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} {σ : c.C ≃ₜ c.C} (hm : c.MinimalIn K) (hc : c.Theory K) {g : ℕ} (hg : finrank ℂ K = g + 1) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.IsMeromorphicTensor 0 X) (h1 : c.ord 0 X R = (-1 : ℤ)) (h2 : c.ord 0 X (σ R) = (-1 : ℤ)) (h3 : ∀ P, P ≠ R → P ≠ σ R → 0 ≤ c.ord 0 X P),
    ∃ w ∈ K, c.IsDiv 1 (c.form w) (g • divisorOfMultiset {R, σ R}) :=
  @InvolutionOddLemmas.Curve_Invol_canonical kit
theorem Curve.Invol.facts [kit : InvolutionOddLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X) (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})),
    (∀ P, P = R ∨ P = σ R → c.ord 0 X P = (-1 : ℤ) ∧ c.ord 1 (c.del 0 X) P = (-2 : ℤ)) ∧
    (c.back c.toSurf σ 1 0 (c.del 0 X) =ᶠ[cofinite] c.del 0 X) ∧ ∀ P, P ≠ R → P ≠ σ R → c.HolAt 0 X P ∧
      X (σ P) = X P ∧ (σ P ≠ P → c.ord 1 (c.del 0 X) P = 0) ∧ (σ P = P → c.ord 1 (c.del 0 X) P = 1) ∧
      ∀ Q, Q ≠ R → Q ≠ σ R → X P = X Q → Q = P ∨ Q = σ P :=
  @InvolutionOddLemmas.Curve_Invol_facts kit
theorem Curve.Invol.even [kit : InvolutionEvenLemmas] : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {e : W} {σ : c.C ≃ₜ c.C} (h : c.Invol e σ) {R : c.C} (hR : σ R ≠ R) {X : c.C → ℂ} (hX : c.Nice 0 X) (hd : ∀ P, P ≠ R → P ≠ σ R → c.IsDiv 0 (fun Q => X Q - X P) (divisorOfMultiset {P, σ P} - divisorOfMultiset {R, σ R})) {a : c.C → ℂ} (ha : c.IsMeromorphicTensor 0 a) (hσ : (fun P => a (σ P)) =ᶠ[cofinite] a),
    (∃ p d : Polynomial ℂ, d ≠ 0 ∧ a =ᶠ[cofinite] fun P => p.eval (X P) / d.eval (X P)) ∧
      ((∀ P, P ≠ R → P ≠ σ R → 0 ≤ c.ord 0 a P) → ∃ p : Polynomial ℂ, (a =ᶠ[cofinite] fun P => p.eval (X P)) ∧
        (p ≠ 0 → c.ord 0 a R = (-p.natDegree : ℤ))) :=
  @InvolutionEvenLemmas.Curve_Invol_even kit
theorem Curve.hyper [kit : HyperellipticLemmas] : Hyper :=
  @HyperellipticLemmas.Curve_hyper kit
theorem Curve.energyBound [kit : EnergyBoundLemmas] : EnergyBound :=
  @EnergyBoundLemmas.Curve_energyBound kit
theorem Curve.seesForm [kit : EnergyBoundLemmas] : SeesForm :=
  @EnergyBoundLemmas.Curve_seesForm kit

end AbcNumberFields.Torelli
