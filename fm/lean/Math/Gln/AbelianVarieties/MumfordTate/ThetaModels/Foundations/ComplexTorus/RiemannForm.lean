import Mathlib.Analysis.InnerProductSpace.OfNorm
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Conjugate
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.FlatMetric
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.CommonDenominator
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Morphism

section

open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Metric
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (E → F) → E → Prop}
  (congr : ∀ f f' x, L f x → f =ᶠ[𝓝 x] f' → L f' x)
  (fit : ∀ f f' x, L f x → L f' x → ∃ f'', (∀ y, L f' y → L f'' y) ∧ f'' =ᶠ[𝓝 x] f)
  (ident : ∀ (U : Set E) f f' x, IsPreconnected U → (∀ y ∈ U, L f y ∧ L f' y) → x ∈ U →
    f =ᶠ[𝓝 x] f' → ∀ y ∈ U, f =ᶠ[𝓝 y] f')
include congr fit ident

theorem exists_section_of_chain {V G : Set E} {U : E → Set E} (hV : Convex ℝ V) (hU : ∀ y,
    Convex ℝ (U y))
    {f : E → F} (hf : ∀ x ∈ V, L f x) (h₁ : ∀ y ∈ G, y ∈ U y ∧ ∃ f, ∀ x ∈ U y, L f x)
    (h₂ : ∀ y ∈ G, ∀ᶠ y' in 𝓝 y, y' ∈ G ∧ y' ∈ U y ∧ (U y ∩ U y' ∩ V).Nonempty) :
    ∃ f, ∀ x ∈ G, L f x := by
  have k : ∀ y, ∃ f', y ∈ G → (∀ x ∈ U y, L f' x) ∧ ∀ x ∈ U y ∩ V, f' =ᶠ[𝓝 x] f := fun y => by
    by_cases hy : y ∈ G
    swap
    · exact ⟨f, fun a => (hy a).elim⟩
    obtain ⟨f₁, a⟩ := (h₁ y hy).2
    obtain ⟨w, ⟨b, -⟩, c⟩ := (h₂ y hy).self_of_nhds.2.2
    obtain ⟨f₂, d, e⟩ := fit f f₁ w (hf w c) (a w b)
    exact ⟨f₂, fun _ => ⟨fun x hx => d x (a x hx), ident _ _ _ w ((hU y).inter hV).isPreconnected
      (fun x hx => ⟨d x (a x hx.1), hf x hx.2⟩) ⟨b, c⟩ e⟩⟩
  choose u hu using k
  refine ⟨fun y => u y y, fun y hy => congr (u y) _ y ((hu y hy).1 y (h₁ y hy).1) ?_⟩
  filter_upwards [h₂ y hy] with y' ⟨a, b, w, ⟨c, d⟩, e⟩
  exact (ident _ _ _ w ((hU y).inter (hU y')).isPreconnected
    (fun x hx => ⟨(hu y hy).1 x hx.1, (hu y' a).1 x hx.2⟩) ⟨c, d⟩
    (((hu y hy).2 w ⟨c, e⟩).trans ((hu y' a).2 w ⟨d, e⟩).symm) y' ⟨b, (h₁ y' a).1⟩).self_of_nhds

theorem exists_global_section [ProperSpace E] (ex : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, L f y) :
    ∃ f, ∀ x, L f x := by
  have k : ∀ ρ : ℝ, 0 ≤ ρ → ∃ f, ∀ x ∈ ball (0 : E) ρ, L f x := fun ρ hρ => by
    choose f hf using ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : E) (ρ + 1))
      (c := fun x => interior {y | L (f x) y}) (fun _ => isOpen_interior)
      fun x _ => Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hf x)⟩
    obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε + ε ≤ δ :=
      ⟨min 1 (δ / 2), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 2)]⟩
    have a : ∀ y : E, ‖y‖ ≤ ρ + 1 → ∃ f, ∀ x ∈ ball y (ε + ε), L f x := fun y hy =>
      (hδ y (mem_closedBall_zero_iff.2 hy)).elim fun i hi =>
        ⟨f i, fun x hx => interior_subset (hi (ball_subset_ball ε2 hx))⟩
    have b : ∀ n : ℕ, (n + 1) * ε ≤ ρ + 1 → ∃ f, ∀ x ∈ ball (0 : E) ((n + 1) * ε), L f x := by
      intro n hn
      induction n with
      | zero =>
        obtain ⟨f, hf⟩ := a 0 (by simp; linarith)
        exact ⟨f, fun x hx => hf x (ball_subset_ball (by simp [ε0.le]) hx)⟩
      | succ n ih =>
        push_cast at hn ⊢
        obtain ⟨f, hf⟩ := ih (by linarith)
        refine exists_section_of_chain congr fit ident (convex_ball _ _) (fun y =>
          convex_ball y (ε + ε)) hf
          (fun y hy => ⟨mem_ball_self (by positivity), a y ((mem_ball_zero_iff.1 hy).le.trans hn)⟩)
          fun y hy => ?_
        obtain ⟨w, c, d⟩ := exists_dist_lt_lt (x := y) (z := 0) ε0
          (by positivity : 0 < (n + 1 : ℝ) * ε) (by rwa [← add_one_mul])
        filter_upwards [isOpen_ball.mem_nhds hy, ball_mem_nhds y ε0] with y' e e'
        refine ⟨e, ball_subset_ball (by linarith) e', w, ⟨mem_ball'.2 (by linarith), ?_⟩, d⟩
        exact mem_ball'.2 ((dist_triangle _ y _).trans_lt (add_lt_add e' c))
    have c := Nat.floor_le (div_nonneg hρ ε0.le)
    have d := Nat.lt_floor_add_one (ρ / ε)
    rw [le_div_iff₀ ε0] at c
    rw [div_lt_iff₀ ε0] at d
    obtain ⟨f, hf⟩ := b ⌊ρ / ε⌋₊ (by linarith)
    exact ⟨f, fun x hx => hf x (ball_subset_ball d.le hx)⟩
  obtain ⟨f, hf⟩ := k 1 zero_le_one
  obtain ⟨f', h'⟩ := exists_section_of_chain congr fit ident (G := Set.univ) (convex_ball _ _)
    (fun y => convex_ball 0 (‖y‖ + 1)) hf (fun y _ => ⟨by simp, k _ (by positivity)⟩) fun y _ => by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball 0 (‖y‖ + 1) by simp)] with y' e
      exact ⟨trivial, e, 0, ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩,
        mem_ball_self one_pos⟩
  exact ⟨f', fun x => h' x trivial⟩

end

variable {φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ} {f f' : (Fin g → ℂ) → I →
    ℂ}
  {x : Fin g → ℂ}

variable (R φ H) in
def IsFlatSectionAt (f : (Fin g → ℂ) → I → ℂ) (x : Fin g → ℂ) : Prop :=
  ∃ W q, ∃ c : (Fin g → ℂ) → ℂ, R W q ∧ ∀ᶠ z in 𝓝 x, z ∈ W ∧ DifferentiableAt ℂ c z ∧ c z ≠ 0 ∧
    f z = c z • q z ∧
      ‖f z‖ * Real.exp (φ W q z) = Real.exp (Real.pi / 2 * (hermitianForm H z z).re) * ‖q z‖

theorem IsFlatSectionAt.eventually (a : IsFlatSectionAt R H φ f x) :
    ∀ᶠ y in 𝓝 x, IsFlatSectionAt R H φ f y := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact b.eventually_nhds.mono fun y d => ⟨W, q, c, a, d⟩

theorem IsFlatSectionAt.frequently_ne_zero (h : IsCartierData Λ R) (a : IsFlatSectionAt R H φ f x) :
    ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact (((h.hol W q a).2.2 x b.self_of_nhds.1).and_eventually b).mono fun y d =>
    d.2.2.2.2.1 ▸ smul_ne_zero d.2.2.2.1 d.1

theorem IsFlatSectionAt.smul (a : IsFlatSectionAt R H φ f x) {u : ℂ} (hu : ‖u‖ = 1) :
    IsFlatSectionAt R H φ (u • f) x := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact ⟨W, q, fun z => u * c z, a, b.mono fun z d => ⟨d.1, d.2.1.const_mul u,
    mul_ne_zero (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)) d.2.2.1,
    by rw [Pi.smul_apply, d.2.2.2.1, smul_smul], by
      rw [Pi.smul_apply, norm_smul, hu, one_mul, d.2.2.2.2]⟩⟩

theorem IsFlatSectionAt.exists_smul_eventuallyEq (h : IsCartierData Λ R) (m : IsBundleMetric Λ R φ)
    (a : IsFlatSectionAt R H φ f x) (a' : IsFlatSectionAt R H φ f' x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u • f =ᶠ[𝓝 x] f' := by
  have e := a.eventually
  obtain ⟨W, q, c, a, b⟩ := a
  obtain ⟨W', q', c', a', b'⟩ := a'
  obtain ⟨d, d₁, d₂⟩ := h.rel W q W' q' a a'
  have k : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun z => c' z * d z / c z) z ∧
      f' z = (c' z * d z / c z) • f z ∧ ‖f' z‖ = ‖f z‖ := by
    filter_upwards [b, b'] with z ⟨p₁, p₂, p₃, p₄, p₅⟩ ⟨r₁, r₂, r₃, r₄, r₅⟩
    refine ⟨(r₂.mul (d₁.differentiableAt
      (((h.hol W q a).1.inter (h.hol W' q' a').1).mem_nhds ⟨p₁, r₁⟩))).mul (p₂.inv p₃), by
      rw [p₄, r₄, d₂ z ⟨p₁, r₁⟩, smul_smul, smul_smul, div_mul_cancel₀ _ p₃], ?_⟩
    have := m.rel W q W' q' a a' 0 (zero_mem _) z p₁ (by rwa [add_zero])
    rw [add_zero] at this
    refine mul_right_cancel₀ (mul_pos (Real.exp_pos (φ W q z)) (Real.exp_pos (φ W' q' z))).ne' ?_
    linear_combination Real.exp (φ W q z) * r₅ - Real.exp (φ W' q' z) * p₅ +
      Real.exp (Real.pi / 2 * (hermitianForm H z z).re) * this
  have n : ∀ᶠ z in 𝓝 x, ‖c' z * d z / c z‖ = 1 := by
    filter_upwards [k.eventually_nhds, e] with z p₁ p₂
    refine tendsto_nhds_unique_of_frequently_eq p₁.self_of_nhds.1.continuousAt.norm
      tendsto_const_nhds (((p₂.frequently_ne_zero h).and_eventually p₁).mono fun y r => ?_)
    have := r.2.2.2
    rwa [r.2.2.1, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 r.1)] at this
  refine ⟨_, n.self_of_nhds, ?_⟩
  filter_upwards [k, Complex.eventually_eq_of_isLocalMax_norm (k.mono fun _ p => p.1)
    (n.mono fun z p => (p.trans n.self_of_nhds.symm).le)] with z p₁ p₂
  rw [p₁.2.1, p₂, Pi.smul_apply]

theorem eventuallyEq_of_isPreconnected (h : IsCartierData Λ R) (m : IsBundleMetric Λ R φ)
    (U : Set (Fin g → ℂ)) (f f' x) (hU : IsPreconnected U)
    (a : ∀ y ∈ U, IsFlatSectionAt R H φ f y ∧ IsFlatSectionAt R H φ f' y) (hx : x ∈ U)
      (e : f =ᶠ[𝓝 x] f') :
    ∀ y ∈ U, f =ᶠ[𝓝 y] f' := by
  refine hU.subset_of_closure_inter_subset (u := {y | f =ᶠ[𝓝 y] f'})
    (isOpen_iff_mem_nhds.2 fun y b => b.eventually_nhds) ⟨x, hx, e⟩ fun y ⟨b, c⟩ => ?_
  obtain ⟨u, -, d⟩ := (a y c).1.exists_smul_eventuallyEq h m (a y c).2
  obtain ⟨z, p₁, p₂, p₃⟩ := ((mem_closure_iff_frequently.1 b).and_eventually
    (d.eventually_nhds.and (a y c).1.eventually)).exists
  obtain ⟨w, r₁, r₂, r₃⟩ :=
    ((p₃.frequently_ne_zero h).and_eventually (Filter.Eventually.and p₁ p₂)).exists
  obtain rfl : u = 1 := smul_left_injective ℂ r₁ (by simpa using r₃.trans r₂.symm)
  simpa using d

omit [Fintype I] in
theorem re_hermitianForm_add (h : H.IsHermitian) (z l : Fin g → ℂ) :
    (hermitianForm H (z + l) (z + l)).re = (hermitianForm H z z).re + 2 *
      (hermitianForm H z l + hermitianForm H l l / 2).re := by
  have : hermitianForm H l z = star (hermitianForm H z l) := by
    rw [hermitianForm, hermitianForm, star_dotProduct, star_mulVec, h.eq, dotProduct_mulVec]
  have e : hermitianForm H (z + l) (z + l) = hermitianForm H z z + hermitianForm H z l +
    hermitianForm H l z + hermitianForm H l l := by
    simp only [hermitianForm, star_add, mulVec_add, add_dotProduct, dotProduct_add]
    ring
  rw [e, this]
  simp
  ring

end

theorem IsCartierData.exists_thetaFunction (h : IsCartierData Λ R) (k : IsFullLattice Λ) :
    ∃ H ϑ, IsNormalisedTheta Λ H ϑ ∧ ∀ W q, R W q →
    ∀ z ∈ W, ∃ c : ℂ, c ≠ 0 ∧ ϑ z = c • q z := by
  obtain ⟨φ, H, m, hH, fl⟩ := h.exists_flat_metric k
  obtain ⟨ϑ, hϑ⟩ := exists_global_section (L := IsFlatSectionAt R H φ)
    (fun f f' x ⟨W, q, c, a, b⟩ e => ⟨W, q, c, a, (b.and e).mono fun z d => d.2 ▸ d.1⟩)
    (fun f f' x a a' => (a'.exists_smul_eventuallyEq h m a).elim fun u b =>
      ⟨_, fun y d => d.smul b.1, b.2⟩)
    (eventuallyEq_of_isPreconnected h m) fun x => by
      obtain ⟨W, q, a, b⟩ := h.ex x
      obtain ⟨f, hf⟩ := fl W q b x a
      refine ⟨fun z => Complex.exp (-f z) • q z, IsFlatSectionAt.eventually ⟨W, q, fun z =>
        Complex.exp (-f z), b, ?_⟩⟩
      filter_upwards [hf, (h.hol W q b).1.mem_nhds a] with z c d
      refine ⟨d, c.1.neg.cexp, Complex.exp_ne_zero _, rfl, ?_⟩
      rw [norm_smul, Complex.norm_exp, c.2, mul_right_comm, ← Real.exp_add]
      simp
  refine ⟨H, ϑ, ⟨hH, fun x => ?_, fun l hl => ?_⟩, fun W q a z hz => ?_⟩
  · obtain ⟨W, q, c, a, b⟩ := hϑ x
    obtain ⟨d, e, -⟩ := h.hol W q a
    exact (b.self_of_nhds.2.1.smul (e.differentiableAt
      (d.mem_nhds b.self_of_nhds.1))).congr_of_eventuallyEq
      (b.mono fun z p => p.2.2.2.1)
  · have a : ∀ x, IsFlatSectionAt R H φ (fun z =>
      Complex.exp (-(Real.pi * (hermitianForm H z l + hermitianForm H l l / 2))) •
        ϑ (z + l)) x := fun x => by
      obtain ⟨W, q, c, a, b⟩ := hϑ (x + l)
      refine ⟨_, _, fun z =>
        Complex.exp (-(Real.pi * (hermitianForm H z l + hermitianForm H l l / 2))) * c (z + l),
        h.per l hl W q a, ?_⟩
      filter_upwards [(continuous_add_const l).continuousAt.tendsto.eventually b]
        with z ⟨p₁, p₂, p₃, p₄, p₅⟩
      refine ⟨p₁, DifferentiableAt.mul (by
        simp only [hermitianForm, dotProduct, mulVec]
        fun_prop) (p₂.comp z (differentiableAt_id.add_const l)),
        mul_ne_zero (Complex.exp_ne_zero _) p₃, by rw [p₄, smul_smul], ?_⟩
      have := m.rel _ _ W q (h.per l hl W q a) a l hl z p₁ p₁
      rw [re_hermitianForm_add hH, mul_add, Real.exp_add] at p₅
      rw [norm_smul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Real.exp_neg]
      by_cases e : ‖q (z + l)‖ = 0
      · rw [p₄, norm_smul, e]
        simp
      rw [mul_right_cancel₀ e this, mul_assoc, p₅,
        show Real.pi / 2 * (2 * (hermitianForm H z l + hermitianForm H l l / 2).re) =
        Real.pi * (hermitianForm H z l + hermitianForm H l l / 2).re by ring]
      field_simp
    obtain ⟨u, b, c⟩ := (hϑ 0).exists_smul_eventuallyEq h m (a 0)
    refine ⟨u, b, fun z => ?_⟩
    have := (eventuallyEq_of_isPreconnected h m Set.univ _ _ 0 isPreconnected_univ (fun y _ =>
      ⟨(hϑ y).smul b, a y⟩) trivial c
      z trivial).self_of_nhds
    rw [mul_comm, mul_smul, ← Pi.smul_apply u ϑ z, this, smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  · obtain ⟨W', q', c, a', b⟩ := hϑ z
    obtain ⟨p₁, -, p₃, p₄, -⟩ := b.self_of_nhds
    obtain ⟨d, -, d₂⟩ := h.rel W q W' q' a a'
    obtain ⟨d', -, d₃⟩ := h.rel W' q' W q a' a
    by_cases e : q' z = 0
    · exact ⟨1, one_ne_zero, by simp [p₄, d₃ z ⟨p₁, hz⟩, e]⟩
    · exact ⟨c z * d z, mul_ne_zero p₃ (left_ne_zero_of_smul (d₂ z ⟨hz, p₁⟩ ▸ e)), by
        rw [p₄, d₂ z ⟨hz, p₁⟩, smul_smul]⟩

end Abc.ComplexTorus

end

section

section
open Abc.AbelianVariety Abc.Galois Abc.Holomorphic Abc.ProjectiveModel Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
open Filter Topology
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : IsExponential (σ := i) t u)
include hu

theorem frequently_exponential_mem_open {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty)
    (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).toSchemeHom ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).toSchemeHom ⁻¹ᵁ O} :=
    isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).toSchemeHom ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, w1, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).toSchemeHom default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.hol W 0).1 x (top_le_preimage_iff_mem.2 w1)
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v hv c => ?_
    obtain ⟨s, s1, s2⟩ :=
      hW.exists_basicOpen_le ⟨_, top_le_preimage_iff_mem.1 c⟩ (top_le_preimage_iff_mem.1 (hε hv))
    refine (preimage_basicOpen_iff_value_ne_zero (hε hv) s).1 (top_le_preimage_iff_mem.2 s2)
      ((analyticOnNhd_of_differentiableOn_open Metric.isOpen_ball
      ((hu.hol W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected y1 ?_ hv)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds y1] with w a b
    exact by_contra fun e => a fun q hq =>
      s1 ((preimage_basicOpen_iff_value_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ :=
    dense_range_points_of_isAlgClosed i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (top_le_preimage_iff_mem.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_denominator_exponential (x : Fin g → ℂ) :
    ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ U ∧ p z = b z • fun k =>
      sectionValue (u z).toSchemeHom U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, w1, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).toSchemeHom default) trivial
  obtain ⟨q, q1, q2⟩ :=
    nonempty_preirreducible_inter W.2 U.2 ⟨_, w1⟩ ⟨_, top_le_preimage_iff_mem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, q2⟩ q1
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.hol W 0).1
  refine ⟨_, fun z => sectionValue (u z).toSchemeHom W s ^ (∑ k, n k + 1), fun z k =>
    sectionValue (u z).toSchemeHom W (p k) *
    sectionValue (u z).toSchemeHom W s ^ (∑ k, n k + 1 - n k), o, top_le_preimage_iff_mem.2 w1,
      (hu.hol W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.hol W _).2.mul ((hu.hol W s).2.pow _), fun z hz =>
      (frequently_exponential_mem_open hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basicOpen_iff_value_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1
          hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basicOpen_iff_value_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (evaluationMorphism _ h1) (hp k)
  rw [map_mul, map_pow, ← value_eq_evaluation, ← value_eq_evaluation, ← value_eq_evaluation,
    value_restrict s1 h1] at this
  erw [value_restrict (B.X.left.basicOpen_le s) h1,
    value_restrict (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add,
    Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem exists_polynomial_relation_of_quasiPeriodic {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g →
    Γ(B.X.left, U)} {u}
    (hu : IsExponential (σ := i) t u) (k : IsFullLattice Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) →
      Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i =>
          sectionValue (u z).toSchemeHom U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine IsMeromorphicData.exists_polynomial_relation (A := {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => sectionValue (u z).toSchemeHom U (t k))
    ⟨(hu.hol U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.hol U _).2, hy, fun z => ?_, fun l hl => ?_,
        exists_local_denominator_exponential hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end Abc.ComplexTorus

end

section
open Abc.AbelianVariety Abc.Galois Abc.Holomorphic Abc.ProjectiveModel Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : IsExponential (σ := i) t u)
include hu

private theorem exists_local_fraction (k : Fin g) (x : Fin g → ℂ) :
    ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ U ∧
      p z = b z * sectionValue (u z).toSchemeHom U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, w1, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).toSchemeHom default) trivial
  obtain ⟨q, q1, q2⟩ :=
    nonempty_preirreducible_inter W.2 U.2 ⟨_, w1⟩ ⟨_, top_le_preimage_iff_mem.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, q2⟩ q1
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.hol W 0).1
  refine ⟨_, fun z => sectionValue (u z).toSchemeHom W s ^ (n + 1), fun z =>
    sectionValue (u z).toSchemeHom W p *
    sectionValue (u z).toSchemeHom W s, o, top_le_preimage_iff_mem.2 w1, (hu.hol W s).2.pow _,
    (hu.hol W _).2.mul (hu.hol W s).2, fun z hz =>
      (frequently_exponential_mem_open hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basicOpen_iff_value_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1
          hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basicOpen_iff_value_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (evaluationMorphism _ h1) hp
  rw [map_mul, map_pow, ← value_eq_evaluation, ← value_eq_evaluation, ← value_eq_evaluation,
    value_restrict s1 h1] at this
  erw [value_restrict (B.X.left.basicOpen_le s) h1,
    value_restrict (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def IsLeastDenominator (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem eqOn_of_eq_off_zeros {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

private theorem lineBundle_of_meromorphic {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) →
    ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : IsCartierData Λ (IsLeastDenominator A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, b1, p1, b2, b3⟩ := hl x
    obtain ⟨W, q, p', w1, w2, w3, q1, q2, q3, q4⟩ := exists_least_denominator v1 v2 p1 b1 (b2 x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← q3 z hz, (b3 z (w3 hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := q4 W subset_rfl w1 b p (b1.mono w3) (p1.mono w3) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], w2, w1, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [q1, q2], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((b2 z (w3 hz)).and_eventually (w1.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact eqOn_of_eq_off_zeros (w1.inter hA) (q2.mono Set.inter_subset_left)
        ((hτ.mono Set.inter_subset_right).mul
        (q1.mono Set.inter_subset_left)) (fun z hz => b2 z (w3 hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans w3
      obtain ⟨c, c1, c2⟩ := q4 W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (eqOn_of_eq_off_zeros o ((p1.mono s').mul (a0 0)) ((a0 1).mul (b1.mono s')) (fun z hz =>
          b2 z (s' hz))
          fun z hz h => by
            rw [a2 z hz (b3 z (s' hz) h).1, (b3 z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact eqOn_of_eq_off_zeros o (a0 1) (c1.mul (q2.mono s)) (fun z hz =>
          b2 z (s' hz)) (fun z hz h => by
          rw [a2 z hz (b3 z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

private theorem exists_posSemidef_of_meromorphic {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) →
    ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : IsCartierData Λ (IsLeastDenominator A τ))
      (k : IsFullLattice Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianForm H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 →
        τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.exists_thetaFunction k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, p3⟩ := h1.posSemidef k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v hv h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨y1, y2⟩, y3⟩ => by
      have a := e _ y3
      rw [p3 v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => y1 (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem exists_riemannForm {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : IsExponential (σ := i) t u) (k : IsFullLattice u.ker) :
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (hermitianForm H l l').im = n := by
  classical
  have o := (hu.hol U 0).1
  choose H h1 h2 h3 using fun a : Fin g =>
    exists_posSemidef_of_meromorphic o (hu.hol U (t a)).2 hu.mem
    (lineBundle_of_meromorphic (Λ := u.ker) o (hu.hol U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (exists_local_fraction hu a)) k
  have ps : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨ps.isHermitian, fun v hv =>
    (ps.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => hv ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a =>
      sectionValue (u 0).toSchemeHom U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [hermitianForm] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end Abc.ComplexTorus

end

end
