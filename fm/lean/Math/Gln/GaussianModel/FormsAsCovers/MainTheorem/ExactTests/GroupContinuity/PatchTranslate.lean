import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.SmallWallWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Defs

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex units)
open MvPolynomial (X rename)
variable {P Y : Type}

section
variable {F W : Y → ℝ} {t t' : Term Y} {n : ℕ} {x y x' y' E B η : ℝ}

variable (F W t n x y E B) in
structure Side : Prop where
  cover : ∃ a, ∀ p, 0 < F p → F p ≤ t.part W n a p
  nonneg : 0 ≤ t.e
  edge : (∀ p, 0 < F p → F p ≤ 7 * W p - 8 * t.e p) → |x| ≤ E
  core (a) : (∀ p, 0 < F p → F p ≤ t.part W n (some a) p) → |x - a.1 / (n + 1) * y| ≤ E
  le : |y| ≤ B

theorem Side.abs_le (h : Side F W t n x y E B) (on : ∀ p, 0 < F p → t.f p ≠ 0 → F p ≤ 7 * W p - 8 * t.e p) : |x| ≤ E + 2 / (n + 1) * B := by
  have := (abs_nonneg _).trans h.le
  by_cases! all : ∀ p, 0 < F p → F p ≤ 7 * W p - 8 * t.e p
  · exact le_add_of_le_of_nonneg (h.edge all) (by positivity)
  obtain ⟨⟨p, q, lt⟩, _ | a, le⟩ := And.intro all h.cover
  · have a := le p q; have b := h.nonneg p; dsimp [Term.part] at a b; linarith
  have near := (Term.of_heart (q.trans_le (le p q))).2.2.le
  rw [of_not_not (mt (on p q) lt.not_ge), zero_sub, abs_neg, ← le_div_iff₀' (by positivity)] at near
  grw [← near, ← h.le, ← h.core a le, ← abs_mul, ← abs_add_le, sub_add_cancel]

theorem Side.compare (h : Side F W t n x y E B) (k : Side F W t' n x' y' E B) (pE : 0 ≤ E) (pη : 0 ≤ η) (some : ∃ p, 0 < F p)
    (tube : ∀ p, 0 < F p → (t.f p ≠ 0 → 8 * t.e p ≤ 8 * t'.e p + W p) ∧ (t'.f p ≠ 0 → 8 * t'.e p ≤ 8 * t.e p + W p)) (weight : ∀ p, 0 < t.e p → 0 < t'.e p → |t.f p - t'.f p| ≤ η)
    (form : (∀ p, 0 < F p → F p ≤ 8 * min (t.e p) (t'.e p)) → |y - y'| ≤ E) : |x - x'| ≤ 3 * E + (η + 4 / (n + 1)) * B := by
  have pB := (abs_nonneg _).trans h.le; have := mul_nonneg pη pB
  have both (on : ∀ p, 0 < F p → F p ≤ 6 * W p - 8 * t.e p ∨ F p ≤ 6 * W p - 8 * t'.e p) : |x - x'| ≤ 3 * E + (η + 4 / (n + 1)) * B := by
    grw [abs_sub, h.abs_le fun p q ne => by have : 0 ≤ t.e p := h.nonneg p; cases on p q <;> linarith [(tube p q).1 ne],
      k.abs_le fun p q ne => by have : 0 ≤ t'.e p := k.nonneg p; cases on p q <;> linarith [(tube p q).2 ne]]
    linear_combination pE + this
  obtain ⟨_ | a, le⟩ := h.cover
  · exact both (.inl <| le · ·)
  obtain ⟨_ | b, le'⟩ := k.cover
  · exact both (.inr <| le' · ·)
  have low {t : Term Y} {a p} (q : 0 < F p) (le : F p ≤ t.part W n (.some a) p) : F p ≤ 8 * t.e p ∧ |t.f p - a.1 / (n + 1)| ≤ 2 / (n + 1) :=
    have x := Term.of_heart (q.trans_le le)
    ⟨le.trans ((min_le_left ..).trans (sub_le_self _ (mul_pos four_pos x.1).le)), (le_div_iff₀' (by positivity)).2 x.2.2.le⟩
  obtain ⟨p, q⟩ := some
  obtain ⟨⟨e, u⟩, e', v⟩ := And.intro (low q (le p q)) (low q (le' p q))
  refine le_of_eq_of_le (congrArg _ (by ring)) ((norm_add_le_of_le (E := ℝ) (norm_sub_le_of_le (E := ℝ) (h.core a le) (k.core b le'))
    (norm_add_le_of_le (norm_mul_le_of_le (α := ℝ) (Term.abs_level b) (form fun p q => (le_min (low q (le p q)).1 (low q (le' p q)).1).trans (mul_min_of_nonneg _ _ (by simp)).ge))
      (norm_mul_le_of_le (norm_add_le_of_le (E := ℝ) (weight p (by linarith) (by linarith)) (norm_sub_le_of_le (E := ℝ) v u)) h.le))).trans_eq (by ring))

end

variable [Divisors P] {κ : TheoryConstantsCost} {z V W : P → ℝ} {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' : Up P → ℝ} {θ : Tests.Poly (Up P)} {r : Up P → Up P → Prop}

theorem Frames.exists_linear (h : Frames κ F Z τ z V W Z') (mem : θ ∈ F.polys) :
    ∃ b, ∀ {r : Up P → Up P → Prop}, ∀ C > 0, (∀ u ∈ θ.vars, ∃ v ∈ units (Up P), ∀ p q, r p q → |u p - u q - v p| ≤ C * F.z p) →
      ∀ (Y : Type) [Divisors Y] {ρ σ : Y → P × ℝ} {G}, Pulls ρ → Pulls σ → G ∈ (whole Y).Div → (∀ y, 0 < G y → r (.of (ρ y)) (.of (σ y))) →
      ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ ρ) ⊓ fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ᶠ δ in 𝓝[>] 0, ∀ {c χ M}, x.T.IsTest (fun _ => True) c χ → x.T.LiesOn G M →
        |x.T.op (rename (x.push ρ).map θ - rename (x.push σ).map θ) χ M| ≤ b * C * c * Near.slope x.T δ M ((x.push ρ).map F.z) := by
  have sub := MvPolynomial.supported_mono (R := ℝ) (MvPolynomial.mem_supported.1 mem)
  have self := θ.mem_supported_vars
  generalize θ.vars = S at sub self
  clear mem
  induction self using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨a, h⟩, b, k⟩ := And.intro a b
    refine ⟨a + b, fun C pC form Y _ _ _ _ r s d on => ((h C pC form Y r s d on).and (k C pC form Y r s d on)).mono fun _ h => (h.1.and h.2).mono fun _ h _ _ _ t on => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, map_add]; exact (norm_add_le_of_le (E := ℝ) (h.1 t on) (h.2 t on)).trans_eq (by ring)
  | mul θ ξ i j a b =>
    obtain ⟨⟨⟨a, x⟩, b, y⟩, ⟨A, u⟩, B, v⟩ := And.intro (And.intro a b) (And.intro (exists_bounded (sub i)) (exists_bounded (sub j)))
    refine ⟨a * B + b * A, fun C pC form Y _ ρ σ _ r s d on => ?_⟩
    filter_upwards [x C pC form Y r s d on, y C pC form Y r s d on, (h.unit s u.norm).filter_mono inf_le_right, (h.unit r v.norm).filter_mono inf_le_left] with T x y u v
    filter_upwards [x, y] with δ x y c χ M t on
    replace u : T.T.IsTest _ _ ((T.push σ).sheaves.op θ χ) := Push.isTest.1 (u.1 thick_top (Push.isTest.2 t))
    replace v : T.T.IsTest _ _ ((T.push ρ).sheaves.op ξ χ) := Push.isTest.1 (v.1 thick_top (Push.isTest.2 t))
    rw [Push.op_eq] at u v
    rw [map_mul, map_mul, show ∀ a b c d : Tests.Poly Y, a * b - c * d = (a - c) * b + (b - d) * c by intros; ring, map_add, map_mul, map_mul]
    exact (norm_add_le_of_le (E := ℝ) (x v on) (y u on)).trans_eq (by ring)
  | mem _ i =>
    obtain ⟨u, i, rfl⟩ := i
    have du := Setup.tame_div (MvPolynomial.X_mem_supported.1 (sub (MvPolynomial.X_mem_supported.2 i)))
    refine ⟨8 * fee F * (1 + 2 ^ F.C), fun C pC form Y _ ρ σ G r s d on => ?_⟩
    obtain ⟨v, unit, le⟩ := form u i
    have a := (Pulls.of.comp r).div du; have b := (Pulls.of.comp s).div du; have dz := (Pulls.of.comp r).div F.dom.div
    have up := Pulls.of.comp r (.of_unit unit); have dv := Space.mem_div (Y := whole Y) up
    obtain ⟨w, dw, size, eq⟩ : ∃ w ∈ (whole Y).Div, (∀ y, |w y| ≤ C * F.z (.of (ρ y))) ∧ ∀ y, 0 < G y → (u ∘ Inert.of ∘ ρ - u ∘ Inert.of ∘ σ - v ∘ Inert.of ∘ ρ) y = w y := by
      refine ⟨(u ∘ Inert.of ∘ ρ - u ∘ Inert.of ∘ σ - v ∘ Inert.of ∘ ρ) ⊓ C • F.z ∘ Inert.of ∘ ρ ⊔ -(C • F.z ∘ Inert.of ∘ ρ), by divisor, fun y => ?_, fun y p => ?_⟩
      all_goals have : 0 ≤ F.z (.of (ρ y)) := F.nonneg _
      · exact abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (neg_le_self (mul_nonneg (by positivity) this))⟩
      have := abs_le.1 (le _ _ (on y p))
      exact ((congrArg (max · _) (min_eq_left this.2)).trans (max_eq_left this.1)).symm
    have null : X (u ∘ Inert.of ∘ ρ) - X (u ∘ Inert.of ∘ σ) - X w ∈ (whole Y).null G := toChow_eq.1 <| by
      rw [map_sub, mk_X, mk_X, mk_X, ← Space.cls_congr eq (by divisor) dw, cls_sub (sub_mem a b) dv, cls_sub a b,
        Space.cls_flat (u := v ∘ _) ⟨⟨_, up, fun _ _ => rfl⟩, _, Pulls.of.comp r (.of_unit (neg_mem unit)), fun _ _ => rfl⟩ dv, sub_zero]
    have vars w (i : w ∈ (X u : Tests.Poly _).vars) : w ∈ (whole _).Div := by simp_all only [MvPolynomial.vars_X, Finset.mem_singleton]
    refine Eventually.filter_mono inf_le_left ?_
    filter_upwards [eventually_fitted_fit_and_sub_mem_nef, h.unit r (price_eventually_theory_constants_eq F), eventually_fitted_of_eventually_rich ((r.op_eq (MvPolynomial.isHomogeneous_X ℝ u) vars).and ((s.op_eq (MvPolynomial.isHomogeneous_X ℝ u) vars).and
      ((eventually_null null d).and (eventually_div dw))))] with x fit ⟨price, long⟩ ⟨e₁, e₂, null, div⟩
    have pR := inv_pos.2 (one_pos.trans_le x.one)
    refine (fit.1.rules.abs_op_le (a := C) ((x.push ρ).nonneg F.nonneg) (Push.dom.1 long.fibre) (Submodule.smul_mem _ x.R⁻¹ div) (by positivity) fun y => by
      rw [← inert_div F.dom.div]; show |_ * _| ≤ _ * (x.R⁻¹ * F.z (.of (ρ y))); grw [abs_mul, size, abs_of_pos pR, mul_left_comm]).mono fun δ k c χ M t on => ?_
    refine le_of_eq_of_le (congrArg _ ?_) ((k c χ M t).trans_eq (by rw [show x.T.price 1 = _ from price.1, show x.T.cost 1 = _ from price.2]; ring))
    replace null := null (t.mono (by simp)) on
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply] at null ⊢
    rw [← Push.op_eq, ← Push.op_eq, e₁ pR t, e₂ pR t, thick_top.op_X_smul t trivial div, ← sub_eq_zero.1 null, mul_sub]; simp [Function.comp_assoc]

theorem Frames.exists_drift (h : Frames κ F Z τ z V W Z') (mem : θ ∈ F.polys) (form : ∀ u ∈ θ.vars, ∃ v ∈ units (Up P), ∃ C, ∀ p q, r p q → |u p - u q - v p| ≤ C * F.z p) :
    ∃ b, ∀ (Y : Type) [Divisors Y] {ρ σ : Y → P × ℝ} {G}, Pulls ρ → Pulls σ → G ∈ (whole Y).Div → (∀ y, 0 < G y → r (.of (ρ y)) (.of (σ y))) →
      ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ ρ) ⊓ fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), ∀ᶠ δ in 𝓝[>] 0, ∀ {c χ M}, x.T.IsTest (fun _ => True) c χ → x.T.LiesOn G M →
        |x.T.op (rename (x.push ρ).map θ - rename (x.push σ).map θ) χ M| ≤ b * c * Near.slope x.T δ M ((x.push ρ).map F.z) := by
  obtain ⟨C, pC, form⟩ := ((eventually_gt_atTop 0).and (θ.vars.eventually_all.2 fun u i => let ⟨v, unit, C, le⟩ := form u i; (eventually_ge_atTop C).mono fun C' big =>
    show ∃ v ∈ units (Up P), ∀ p q, r p q → |u p - u q - v p| ≤ C' * F.z p from ⟨v, unit, fun p q x => (le p q x).trans (mul_le_mul_of_nonneg_right big (F.nonneg p))⟩)).exists
  exact ⟨_, (h.exists_linear mem).choose_spec C pC form⟩

end FormsAsCovers.Summit.Exact
