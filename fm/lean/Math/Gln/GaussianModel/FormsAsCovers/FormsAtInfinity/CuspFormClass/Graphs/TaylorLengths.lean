import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.NonresonantCuspForms

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Size by₁ Atlas Setup Same Jet)
open Capelli (extend Weights)
open Polar (Words vectors inFrame)
open ResonantSeries (DecaysGeometrically ratio Derived)
open scoped MatrixGroups

variable {P κ : Type} {Y : Tests.Space P} {F : Setup Y} {n m d q : ℕ} {A : Atlas (m + 2) F.toFibre} {y₀ ρ u : ℝ}

def HasDecayingCoefs (ht : SL(n, ℂ) → ℝ) (ρ : ℝ) (X : κ → Forms n) : Prop := ∀ L H, ∃ C, ∀ i γ l x, 1 ≤ l → Tail.Natural H l x →
  ‖Tail.word l x L (right γ (X i) x)‖ ≤ C * (ht γ / l ^ ρ)

theorem damped_sums {ht : SL(n, ℂ) → ℝ} {X : ℕ → κ → Forms n} (θ : ratio u ∈ Set.Ioo 0 1) (pos : ∀ g, 0 < ht g)
    (first : DecaysGeometrically 0 u d fun j (a : SL(n, ℂ) × κ) => ((ratio u ^ j / ht a.1 : ℝ) : ℂ) • right a.1 (X 0 a.2))
    (step : DecaysGeometrically q u d fun j (a : SL(n, ℂ) × κ) => (ht a.1 : ℂ)⁻¹ • right a.1 (X (j + 1) a.2 - X j a.2)) : HasDecayingCoefs ht (d + (2⁻¹ - u)) fun i : ℕ × κ => X i.1 i.2 := fun L H => by
  obtain ⟨⟨B, b⟩, C, c⟩ := And.intro (first [] le_rfl L H) (step [] (by simp) L H)
  refine ⟨B + |C| / (1 - ratio u), fun ⟨j, i⟩ γ l x one nat => ?_⟩
  have := pos γ; have := θ.1; have := sub_pos.2 θ.2; have := one_pos.trans_le one
  replace b : ‖Tail.word l x L (right γ (X 0 i) x)‖ ≤ ht γ * (B * (1 / l ^ (d + (2⁻¹ - u)))) := by
    simpa [Tail.naturalDerivativeProd, abs_of_pos (pos γ), inv_mul_le_iff₀ (pos γ)] using b 0 (γ, i) l x one nat
  replace c j : ‖Tail.word l x L (right γ (X (j + 1) i - X j i) x)‖ ≤ ht γ * (C * (ratio u ^ j / l ^ (d + (2⁻¹ - u)))) := by
    simpa [Tail.naturalDerivativeProd, abs_of_pos (pos γ), inv_mul_le_iff₀ (pos γ), -map_sub] using c j (γ, i) l x one nat
  dsimp only
  rw [Finset.eq_sum_range_sub (X · i) j]
  simp only [map_add, map_sum, Forms.add_apply, Forms.sum_apply]
  refine (norm_add_le_of_le b (norm_sum_le_of_le _ fun j _ => c j)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
  nth_grw 1 [le_abs_self C]
  grw [sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one θ.1.le θ.2)]; apply le_of_eq; ring

structure Rates (A : Atlas (m + 2) F.toFibre) (ht : SL(m + 2, ℂ) → ℝ) (d : ℕ) (ρ : ℝ) (Q : ℝ → Point (m + 2) → Prop) : Prop where
  label {t x} : Beside A t x → ∃ y c, Same A.Γ x y ∧ c ∈ Set.Ioc 0 1 ∧ Q c y
  modest : ∀ ε > 0, ∃ R, ∀ {c y}, Q c y → ε ≤ c → Modest R y
  size {κ : Type} {X : κ → Forms (m + 2)} : (∀ i, IsHorizontalForm d (X i)) → HasDecayingCoefs ht ρ X → ∀ᶠ C in atTop, ∀ {c y}, Q c y → ∀ i, Size (A.short y) d (X i y) (C * c)

theorem same_right {Γ} {g γ : SL(n, ℂ)} {x z} (m : γ ∈ Γ) : Same Γ z (rightAt g x) → Same Γ z (rightAt (g * γ) x) := fun ⟨δ, k, c, d, e, h⟩ => ⟨δ * γ, mul_mem k m, c, d, e, by
  have mul (g) (x : Point n) : rightAt (g * γ) x = rightAt γ (rightAt g x) := by simp [Polar.rightAt_eq, Polar.move_move]
  rw [mul, ← h]; exact (congrArg (rescale c d) (mul δ z)).trans (Prod.ext rfl (Prod.ext rfl (Matrix.smul_vecMul d _ γ.1).symm))⟩

theorem eventually_rates [Grand.Limit.Divisors P] {L : Polar.Labels (m + 2) P} {N κ} (h : L.IsAtlas A N κ y₀) (fit : Fit A y₀) (even : IsUniform A) (lt : d < ρ) :
    ∀ᶠ a in atTop, ∀ {ht}, (∀ g, 0 < ht g) → Polar.Reduces A.Γ ht a → ∃ Q, Rates A ht d ρ Q := by
  obtain ⟨H, cartan⟩ := Polar.exists_cartan (m + 2) 9
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (sub_pos.2 lt) d
  obtain ⟨η, pη, rfl⟩ := exists_pos_add_of_lt' (show (1 + ε) * d < ρ by linarith)
  obtain ⟨a, far, near⟩ := ((h.exists_size d ε0 H 1).and (ResonantSeries.eventually_near h.crude d H)).exists
  filter_upwards [eventually_ge_atTop (a + 1)] with b big ht pos ⟨E, reduces⟩
  refine ⟨fun c y => ∃ l ≥ 1, ∃ R ≥ 2, ∃ x δ, Tail.Natural H l x ∧ (∀ i k, ‖δ.1 i k‖ ≤ R) ∧ (∀ i k, ‖δ.1⁻¹ i k‖ ≤ R) ∧ ht δ * R ^ (a + 1) ≤ E ∧ y ∈ A.Ω ∧ ‖x.2.1‖ = 1 ∧
    c = (R * l ^ η)⁻¹ ∧ y = rightAt δ x, fun {t z} s => ?_, fun r p => ⟨max 2 ((m + 2 : ℕ) * (|H| * r⁻¹ ^ η⁻¹ * r⁻¹)), ?_⟩, fun {κ X} hor damped => ?_⟩
  · obtain ⟨y, same, -, unit⟩ := exists_unit s.inDom (one_mem A.Γ)
    replace s := s.same fit same
    obtain ⟨l, l1, x, g, nat, rfl⟩ := cartan y s.inDom (s.size_le unit)
    obtain ⟨γ, m, R, two, g₁, g₂, le⟩ := reduces g
    have := one_pos.trans_le l1; have := pos (g * γ)
    exact ⟨_, _, same_right m same,
      ⟨by positivity, inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_two.trans two) (Real.one_le_rpow l1 pη.le))⟩, l, l1, R, two, x, g * γ, nat, g₁, g₂,
        by grw [← le, pow_le_pow_right₀ (one_le_two.trans two) big], h.domain ▸ ResonantSeries.domain_right (g * γ) (h.domain ▸ s.mem), unit, rfl, rfl⟩
  · rintro _ _ ⟨l, l1, R, two, x, δ, nat, g₁, g₂, -, -, unit, rfl, rfl⟩ le
    have l0 := one_pos.trans_le l1; have := Real.one_le_rpow l1 pη.le
    replace le := le_inv_of_le_inv₀ p le
    refine ResonantSeries.modest_right nat l0 g₁ g₂ unit le_sup_left (le_sup_of_le_right ?_)
    gcongr; exacts [le_abs_self H, (Real.le_rpow_inv_iff_of_pos l0.le (by positivity) pη).2 (by nlinarith), by nlinarith]
  obtain ⟨C, C0, words⟩ := ((eventually_ge_atTop 0).and (Polar.words_of_word (I := κ × SL(m + 2, ℂ) × {a : ℝ × Point (m + 2) // 1 ≤ a.1 ∧ Tail.Natural H a.1 a.2})
    (w := fun a => right a.2.1 (X a.1) a.2.2.1.2) (l := (·.2.2.1.1)) (x := (·.2.2.1.2)) (b := fun a => ht a.2.1 / a.2.2.1.1 ^ ((1 + ε) * d + η))
    (fun a => by have := a.2.2.2.1; have := pos a.2.1; positivity) (fun L => (damped L H).imp fun _ h a => h _ _ _ _ a.2.2.2.1 a.2.2.2.2)
    (fun a u => (Polar.per_inverse (by linarith [a.2.2.2.1]) a.2.2.2.2.mem.2 u).1) d)).exists
  filter_upwards [eventually_ge_atTop (C * E)]
  rintro B large _ _ ⟨l, l1, R, two, x, δ, nat, g₁, g₂, le, mem, unit, rfl, rfl⟩ i
  have := pos δ; have l0 := one_pos.trans_le l1
  replace words := words (i, δ, ⟨(l, x), l1, nat⟩)
  simp only [right_apply] at words
  have weighs : Polar.Weighs l x d _ _ := ⟨words.mono le_rfl (le_mul_of_one_le_left (by positivity) l1), words.mono (fun _ => And.left) le_rfl⟩
  refine Size.of_le (c := R ^ a * (l ^ ((1 + ε) * d) * (C * (ht δ / l ^ ((1 + ε) * d + η))))) ?_ (by grw [← large, ← le, Real.rpow_add l0, pow_succ]; apply le_of_eq; field_simp)
  obtain k | k := le_total 1 ‖Matrix.vecMul x.2.2 (Matrix.of x.1)⁻¹‖
  · exact far _ two l l1 x δ nat (by rwa [one_mul]) g₁ g₂ mem _ _ (by positivity) ((hor i).1 _) ((hor i).radial _) weighs
  exact (near _ two l l1 x δ nat k g₁ g₂ mem unit (.inr even) _ _ (by positivity) ((hor i).1 _) ((hor i).radial _) weighs).of_le
    (by grw [← Real.one_le_rpow (z := (1 + ε) * d) l1 (by positivity), one_mul])

noncomputable def remainder (b h : ℂ) (U : Forms n) : Forms n :=
  extend (b * h.exp) U - extend b U - (∑ e, tw e h • extend b (vary e U) + ∑ e, ∑ f, (2⁻¹ * (tw e h * tw f h)) • extend b (vary f (vary e U)))

theorem damped_remainder {ht : SL(n, ℂ) → ℝ} {O : ℕ → FormOperator n} {U} {K L : Set ℂ} (fam : ∀ j, O j ∈ fam n) (pos : ∀ g, 0 < ht g) (ne : ∀ b ∈ K, b ≠ 0)
    (mem : ∀ b ∈ K, ∀ h : ℂ, ‖h‖ ≤ 1 → b * h.exp ∈ L) (third : ∀ e f g, HasDecayingCoefs ht ρ fun i : ℕ × L => O i.1 (extend i.2 (vary g (vary f (vary e U))))) :
    HasDecayingCoefs ht ρ fun i : ℕ × K × {h : ℂ // ‖h‖ ∈ Set.Ioc 0 1} => ((‖i.2.2.1‖ ^ 3 : ℝ) : ℂ)⁻¹ • O i.1 (remainder i.2.1 i.2.2 U) := fun D H => by
  choose C le using fun e : Bool × Bool × Bool => third e.1 e.2.1 e.2.2 D H
  obtain ⟨B, big⟩ := Finite.exists_le C
  refine ⟨8 * B, fun ⟨j, ⟨b, k⟩, h, p, small⟩ γ l x one nat => ?_⟩
  have := pos γ; have := one_pos.trans_le one
  obtain ⟨Λ, eq⟩ : ∃ Λ : ExteriorFockSpace (Idx n) →L[ℂ] ℂ, ∀ V, Tail.word l x D (right γ V x) = Λ (V (rightAt γ x)) :=
    ⟨LinearMap.toContinuousLinearMap (Tail.word l x D ∘ₗ (rightF γ : _ →ₗ[ℂ] _)), fun V => by rw [right_apply]; rfl⟩
  rw [eq, Forms.smul_apply, map_smul, norm_smul, norm_inv, Complex.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine le_of_eq_of_le (congrArg _ (by simp [remainder, toward]; ring)) (norm_taylor (fam j) ((rightAt_mem γ x).2 nat.mem) Λ (ne b k) h U fun s m => ?_)
  have bound e f g := (le (e, f, g) (j, ⟨_, mem b k (s * h) (by simpa [abs_of_nonneg m.1] using (mul_le_of_le_one_left (norm_nonneg h) m.2).trans small)⟩) γ l x one nat).trans
    (mul_le_mul_of_nonneg_right (big _) (by positivity))
  simp only [eq] at bound
  have step {U : Bool → Forms n} {c} (k : ∀ e, ‖Λ (O j (extend (b * Complex.exp (s * h)) (U e)) (rightAt γ x))‖ ≤ c) :
      ‖Λ (O j (extend (b * Complex.exp (s * h)) (∑ e, tw e h • U e)) (rightAt γ x))‖ ≤ 2 * ‖h‖ * c := by
    simp only [Fintype.sum_bool, map_add, map_smul, Forms.add_apply, Forms.smul_apply]
    grw [norm_add_le, norm_smul, norm_smul, k, k, norm_tw, norm_tw]; linarith
  refine le_of_eq_of_le (congrArg _ ?_) ((step fun e => step fun f => step (bound e f)).trans_eq (by ring))
  simp [toward]; ring

theorem hasTaylor {O : ℕ → FormOperator n} {S x C U} {ω : Jet n} {Δ : ℂ → _} {a : Bool → _} {b : Bool → Bool → _} (pos : 0 < C)
    (la : ∀ e, Tendsto (fun j => O j (extend (detAt x) (vary e U)) x) atTop (𝓝 (a e)))
    (lb : ∀ e f, Tendsto (fun j => O j (extend (detAt x) (vary f (vary e U))) x) atTop (𝓝 (b e f)))
    (value : ∀ h : ℂ, Tendsto (fun j => O j (extend (detAt x * h.exp) U) x - O j (extend (detAt x) U) x) atTop (𝓝 (Δ h)))
    (eq : ω.2 = (by₁ (dyCovector true x) (a true), -by₁ (dyCovector false x) (a false), -(2⁻¹ : ℂ) • by₁ (dyCovector true x) (by₁ (dyCovector false x) (b true false + b false true))))
    (c₁ : ∀ e j, Size S (2 * (n - 1)) (O j (extend (detAt x) (vary e U)) x) C) (c₂ : ∀ e f j, Size S (2 * (n - 1)) (O j (extend (detAt x) (vary f (vary e U))) x) C)
    (c₃ : ∀ h : ℂ, ‖h‖ ∈ Set.Ioc 0 1 → ∀ j, Size S (2 * (n - 1)) (((‖h‖ ^ 3 : ℝ) : ℂ)⁻¹ • O j (remainder (detAt x) h U) x) C) : HasTaylor S x ω Δ (2 * C) := by
  refine ⟨a, b, eq, fun e => Polar.size_limit (la e) (c₁ e) (by linarith), fun e f => Polar.size_limit (lb e f) (c₂ e f) (by linarith), fun h le => ?_⟩
  obtain rfl | ne := eq_or_ne h 0
  · simpa [show Δ 0 = 0 by symm; simpa using value 0] using Size.zero
  refine Polar.size_limit (((value h).sub ((tendsto_finsetSum _ fun e _ => (la e).const_smul _).add
    (tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun f _ => (lb e f).const_smul _))).congr fun j => ?_)
      (fun j => (c₃ h ⟨norm_pos_iff.2 ne, le⟩ j).smul (‖h‖ ^ 3 : ℝ)) (by rw [Complex.norm_of_nonneg (by positivity)]; linarith [show 0 < ‖h‖ ^ 3 * C by positivity])
  rw [smul_inv_smul₀ (by simpa)]; simp [remainder]

theorem Expands.short {ω Δ b} (h : Expands A ω Δ) (ne : b ≠ 0) {ε} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ∀ {t x}, Beside A t x → t ≤ δ → ‖detAt x - b‖ ≤ δ → ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ b y).1 ε := by
  obtain ⟨C, h⟩ := h.exists
  have lim : Tendsto (fun z => ‖Complex.log (b / z)‖) (𝓝 b) (𝓝 0) := by
    simpa [ne] using (((tendsto_const_nhds (x := b)).div (tendsto_id (x := 𝓝 b)) ne).clog (by simp [ne])).norm
  obtain ⟨η, pη, small⟩ := Metric.eventually_nhds_iff.1 (lim.eventually ((eventually_le_nhds one_pos).and
    ((Continuous.tendsto' (f := fun r : ℝ => 8 * C * r ^ 3 + 2 * r * C + 2 * r ^ 2 * C) (by fun_prop) 0 0 (by simp)).eventually_le_const p)))
  filter_upwards [eventually_lt_nhds pη] with δ lt t x beside _ near
  obtain ⟨y, same, a, c, -, s₁, s₂, s₃⟩ := h beside
  replace small := small (y := detAt y) (by rw [dist_eq_norm, same.base.1]; exact near.trans_lt lt)
  have z : detAt y ≠ 0 := same.base.1 ▸ beside.inDom.2
  have eq : detAt y * (b / detAt y).log.exp = b := by rw [Complex.exp_log (div_ne_zero ne z), mul_div_cancel₀ _ z]
  generalize (b / detAt y).log = r at small eq
  refine ⟨y, same, ?_⟩
  simpa only [sub_add_cancel, eq] using! ((s₃ r small.1).plus ((Size.sum fun e => ((s₁ e).smul (tw e r)).of_le (d := ‖r‖ * C) (by rw [norm_tw])).plus
    (Size.sum fun e => Size.sum fun f => ((s₂ e f).smul (2⁻¹ * (tw e r * tw f r))).of_le (d := 2⁻¹ * (‖r‖ * ‖r‖) * C) (by simp [norm_tw])))).of_le (d := ε)
      (by simp only [Fintype.card_bool, Nat.cast_ofNat]; linarith [small.2])

end FormsAsCovers.Infinity.True.Single
