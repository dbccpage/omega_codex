import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open FormsAsCovers.Graph (Pair IsChains IsDivisor IsGauss Meets)
open GaussianFoundations.Laurent (OpField)
open Grand (HasField Fld frank fdeg PolyFun)
open Grand.Limit (Divisors IsConvex units)
open Near.Copy (whole isWhole)
open Near.Line (pt stages)
open Tests (Stage)
open Tests.Space (under)
open Tests.Cusp (weight)
open scoped Classical

noncomputable section

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {X P : Type} [Divisors X] {pr : X → Pair n} {υ : X → ℝ}

theorem IsFamily.line (h : IsFamily pr) : IsFamily fun x : X × ℝ => pr x.1 := by
  have up {m} [HasField m] {c : X → Grand.Chain m} (k : IsChains c) : IsChains fun x : X × ℝ => c x.1 := by
    obtain ⟨j, C, l⟩ := k.3
    refine ⟨(k.1 ·.1), fun f => Submodule.mem_sup_left ⟨_, k.2 f, rfl⟩, j, |C|, fun f x => (l f x.1).trans ?_⟩
    have := Grand.Limit.majorant_pos x.1; have : 0 ≤ f.gauge j := Grand.Test.gauge_nonneg ..
    gcongr
    exacts [le_abs_self C, le_add_of_nonneg_right (abs_nonneg _)]
  exact ⟨up h.1, up h.2, h.3.imp fun _ k => ⟨k.1, (k.2 ·.1)⟩⟩

theorem unit_snd : Prod.snd ∈ units (X × ℝ) := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem continuous_of_gen {u : X × ℝ → ℝ} (h : Near.Line.Gen u) (p) : ContinuousAt (fun t => u (p, t)) 0 := by
  induction h with
  | old => exact continuousAt_const (y := _)
  | unit c => exact continuousAt_id.const_mul c
  | add _ _ a b => exact a.add b
  | smul _ _ a => exact a.const_mul _
  | sup _ _ a b => exact a.max b
  | limit v _ l a =>
    refine continuousAt_of_locally_uniform_approx_of_continuousAt fun _ m => ?_
    obtain ⟨ε, pos, k⟩ := Metric.mem_uniformity_dist.1 m
    obtain ⟨δ, pδ, lt⟩ := exists_pos_mul_lt pos (Grand.Limit.majorant p + 1)
    exact ⟨_, Metric.closedBall_mem_nhds 0 one_pos, _, a δ pδ, fun t m => k ((l δ pδ _).trans_lt (lt.trans_le' (by
      rw [mul_comm]; gcongr; simpa using m)))⟩

variable [NeZero n] [IsGauss (Fld n)]

variable (d υ) in
def TendsToDivisorClass [NeZero d] [NeZero N] (K : FiniteCharts N pr) (F : Tests.Global.Lattices n N → ℝ) (D : X → ℝ) (ζ : ℕ → Tests.Poly X) : Prop :=
  letI z p := (pr p).chain.z
  ∃ (τ W Z : X → ℝ) (B : ℝ), IsBasic (fun p => (pr p).det) υ Z ∧ 0 ≤ Z ∧ (∀ j, ζ j ∈ MvPolynomial.supported ℝ (whole X).Div) ∧
    (∀ Q : Tests.Sheaves X → Prop, (∀ᶠ S in (whole X).rich, Q S) → AtScales d (z + τ ⊔ 0) Z fun N S => Q S ∧ IsExact ζ N B S) ∧
    D ≤ W ⊔ 0 ∧ K.atlas.Admits {x | |Tests.Global.spot x| ≤ 1 / 5} (fun p => max (W p) 0) 1 ∧ Extends K id ζ F z W D

omit [NeZero n] [IsGauss (Fld n)] in
theorem IsClass.supported {C L B τ W D Z ζ} (h : IsClass pr υ C L B τ W D Z ζ) (j) : ζ j ∈ MvPolynomial.supported ℝ (whole X).Div :=
  let ⟨_, _, _, _, _, k, _⟩ := h.near; MvPolynomial.supported_mono (fun _ => Norm.Setup.tame_div) (k.mem j)

variable (d) in
theorem eventually_bandTest [NeZero d] [NeZero N] (h : IsFamily pr) (K : FiniteCharts N pr) : ∀ᶠ L in atTop, ∀ {υ B τ W D Z ζ F e M},
    IsClass pr υ (Tests.Cox.const d 0) L B τ W D Z ζ → IsDivisor W → Near.Copy.IsQuarter pr N e M W → D ≤ W ⊔ 0 → Extends K id ζ F (fun p => (pr p).chain.z) W D →
      TendsToDivisorClass d υ K F D ζ := by
  filter_upwards [eventually_exact d] with L exact υ B τ W D Z ζ F e M k dW quarter le ext
  obtain ⟨F, π, u, ez, dim, near, dom⟩ := k.near
  exact ⟨τ, W, Z, B, k.basic, k.nonneg, k.supported, fun Q q => ez ▸ exact near dim k.depth dom q, le, admits K (fun _ => id) h.dets (fun p _ => h.tropical p) dW quarter, ext⟩

open Near.Line Near.Lift in
def HasModule [Meets d P] (K : Type) [OpField K] [Algebra ℚ K] (s : RamanujanBound.Scale (d + 1 + 1)) (ζ : ℕ → Tests.Poly (P × ℝ)) (Z : P × ℝ → ℝ) (w : P → ℝ) : Prop :=
  ∃ a b : P × ℝ → ℝ, a - b = w ∘ Prod.fst - pt ⊓ w ∘ Prod.fst ∧ ∃ ε > 0, ∀ H : P → ℝ, IsConvex H → 0 < Tests.volume (H ⊔ 0) →
    ∃ H₁, ∀ᶠ S in stages K P, ∃ (big : _) (m : H ∈ (Stage.tower S big).space.Convex), ∀ N ≥ (1 : ℝ),
      ∃ (H' : (Near.Line.tower S big).space.Convex) (dom : H ∘ Prod.fst ∈ under H') (a' b' : under H') (V : PolyFun (under H')) (ν : _),
        H'.1 = H₁ + N • Z ∧ a'.1 = N • a ∧ b'.1 = N • b ∧ (∀ g : (frame _ H').nef, V g = (Near.Line.tower S big).vol g) ∧ Represents H' ζ ν ∧
        ∀ e, |e| ≤ ε → ∀ μ, μ = standardChargeRe ((Near.Line.tower S big).whole.axes H') s + (e * N) • ν → (Grand.GradedComplexes.charge s).eval 1 / 2 ≤ μ Near.Lift.point ∧
          ∃ M : Near.Line.Pair (Stage.tower S big) ⟨H, m⟩ (N • w), ∀ g, M.M₀.chi g = μ (.shift (pullDeg (hom S big) dom g + a') V) / μ Near.Lift.point ∧
            M.M₁.chi g = μ (.shift (pullDeg (hom S big) dom g + b') V) / μ Near.Lift.point

variable {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n)
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)
include hi two rank e

variable (d) in
theorem exists_global [NeZero d] (h : IsFamily pr) : ∀ᶠ N in atTop, ∀ [NeZero N] {μ φ}, IsSmoothCusp ι N μ φ → IsAllowed ι μ φ → ∀ K : FiniteCharts N pr,
    ∃ m ≠ 0, ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V ζ, IsTransform pr ψ N m V ∧ TendsToDivisorClass d 0 K (weight N φ (ρ ·)) (V ⊔ 0) ζ := by
  filter_upwards [exists_class hi two e rank h (zero_mem _) h] with N main _ μ φ form free K
  obtain ⟨m, ne, W, M, dW, quarter, main⟩ := main form free K K
  obtain ⟨L, test⟩ := (eventually_bandTest d h K).exists
  refine ⟨m, ne, main.mono fun η main ψ ρ pro => ?_⟩
  obtain ⟨V, le, band, -, main⟩ := main pro
  obtain ⟨B, τ, Z, ζ, ⟨k, -⟩, ext, -⟩ := main _ (.inl rfl) (Tests.Cox.const d 0) L
  exact ⟨V, ζ, band, test k dW quarter (sup_le_sup_right le _) ext⟩

theorem exists_exact [Meets d P] {pr : P → Pair n} (h : IsFamily pr) : ∃ s : RamanujanBound.Scale (d + 1 + 1), s.b₀ = 0 ∧
    ∀ᶠ N in atTop, ∀ [NeZero N] {μ φ}, IsSmoothCusp ι N μ φ → IsAllowed ι μ φ → ∀ K : FiniteCharts N fun x : P × ℝ => pr x.1,
      ∃ m ≠ 0, ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ (V : P → ℝ) (ζ : _), IsTransform (fun x : P × ℝ => pr x.1) ψ N m (V ∘ Prod.fst) ∧
        TendsToDivisorClass (d + 1 + 1) Prod.snd K (weight N φ (ρ ·)) (pt ⊓ (V ⊔ 0) ∘ Prod.fst) ζ ∧
        ∃ Z, IsBasic (fun x : P × ℝ => (pr x.1).det) Prod.snd Z ∧ ∀ (K : Type) [OpField K] [Algebra ℚ K], HasModule K s ζ Z (V ⊔ 0) := by
  obtain ⟨L₀, s, b₀, lift⟩ := Near.Line.exists_module d
  refine ⟨s, b₀, ?_⟩
  filter_upwards [exists_class hi two e rank h.line unit_snd h.line] with N main _ μ φ form free K
  obtain ⟨m, ne, W, M, dW, quarter, main⟩ := main form free K K
  obtain ⟨L, test, large⟩ := ((eventually_bandTest (d + 1 + 1) h.line K).and (eventually_ge_atTop L₀)).exists
  refine ⟨m, ne, main.mono fun η main ψ ρ pro => ?_⟩
  obtain ⟨V, le, band, same, main⟩ := main pro
  obtain ⟨B, τ, Z, ζ, ⟨k, -⟩, ext, -⟩ := main _ (.inr (.inl rfl)) (Tests.Cox.const (d + 1 + 1) 0) L
  have dV : V ⊔ 0 ∈ (whole (P × ℝ)).Div := Tests.Space.sup_div (neg_neg V ▸ neg_mem (Tests.Space.mem_div (Y := whole _) band.concave)) (zero_mem _)
  obtain ⟨b, cb, ca⟩ := Tests.mem_span_cone.1 (sub_mem dV
    (Tests.Space.inf_div (Tests.Space.sup_div (Tests.Space.mem_div (Y := whole _) (IsConvex.of_unit unit_snd)) (zero_mem _)) dV))
  obtain ⟨V, rfl⟩ : ∃ U : P → ℝ, U ∘ Prod.fst = V := ⟨fun p => V (p, 1), funext fun ⟨p, t⟩ => by
    obtain rfl | z := eq_or_ne t 0
    · exact neg_injective (tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) tendsto_const_nhds ((continuous_of_gen band.concave p).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun t z => congrArg (-·) (same (p, 1) (p, t) rfl one_ne_zero z)))
    exact same _ _ rfl one_ne_zero z⟩
  refine ⟨V, ζ, band, test k dW quarter (inf_le_right.trans (sup_le_sup_right le _)) ext, Z, k.basic, fun K _ _ => ?_⟩
  obtain ⟨F, π, u, -, dim, near, dom⟩ := k.near
  obtain ⟨ε, pos, lift⟩ := lift (K := K) (isNear_mono near large) dim (fun _ => id) (isWhole.div.2 k.depth) k.nonneg dom
  exact ⟨_, b, add_sub_cancel_left .., ε, pos, fun H c big => lift c big le_sup_right ca cb (add_sub_cancel_left ..)⟩

end

end FormsAsCovers.Infinity.True
