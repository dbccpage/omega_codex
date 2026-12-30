import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ExactRelations

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open scoped Pointwise

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {D D₁ D₂ W : P → ℝ} {u v w : ℝ} {n : ℕ} {t : ℚ}

local notation "𝔽" => X.self.Fn

structure Seeds.IsDegreeDilation (φ : 𝔽 →ₒ 𝔽) (t : ℚ) : Prop where
  onto : Function.Surjective φ
  secs {D s} : φ s ∈ secs X ((t : ℝ) • D) ↔ s ∈ secs X D
  monomial (n ψ) : φ (monomial X n ψ) = monomial X n (t • ψ)

theorem Seeds.Spans.dilate {φ : 𝔽 →ₒ 𝔽} {g Z} (h : Spans (secs X) g Z D W) (k : IsDegreeDilation φ t) (p : 0 < t) : Spans (secs X) (φ g) (φ '' Z) ((t : ℝ) • D) ((t : ℝ) • W) :=
  fun R c => k.onto.forall.2 fun s m => by
    rw [← smul_inv_smul₀ (by positivity : (t : ℝ) ≠ 0) R, ← smul_add] at m ⊢
    rw [← map_mul]
    exact AddSubmonoid.closure_induction (forall_mem_image2.2 fun z i a j => AddSubmonoid.subset_closure ⟨_, ⟨z, i, rfl⟩, _, k.secs.2 j, (map_mul ..).symm⟩) (by simp)
      (fun x y _ _ a b => map_add φ x y ▸ add_mem a b) (h (Divisors.smul_mem (by positivity) c) s (k.secs.1 m))

namespace Fibration

open Square.Slight

variable {B : Fibration X}

theorem Seed.transfersDegree_of_moves (Z : B.Seed) {S : B.Square} {C : S.Slight} (T : (Z.pairing S).Contacts) (same : T.Slight = C.Exact) {Φ : Set (X.E n)} {g : 𝔽} (f : Φ.Finite) (p : 0 < u)
    (z : 0 ≤ v * t) (small : Φ.ncard * (v * t) ≤ u) (le : (3 * u) • X.first ≤ W) (c : IsConvex D) (c₁ : IsConvex D₁) (c₂ : IsConvex D₂) (mg : g ∈ secs X W) (cW : IsConvex W) (ug : IsUnit g)
    (spans : Spans (secs X) g ((monomial X n <| t • ·) '' Φ) D W) (left : X.self.Lowers D₁ 0 (u • X.first)) (right : X.self.Lowers D₂ D (u • X.first))
    (below : ∀ φ ∈ Φ, ∀ s : ℝ, 0 ≤ s → s ≤ v * t → ∀ p, s * X.val n p φ ≤ D₁ p ∧ (t - s) * X.val n p φ ≤ D₂ p) (moves : ∀ φ ∈ Φ, C.Moves φ v t) : T.TransfersDegree D W := fun ε ε0 => by
  have cu := convex_first X p.le
  obtain ⟨⟨a, ma, ua, left⟩, ⟨b, mb, ub, right⟩, g, rfl⟩ := And.intro (left.widen c₁ convex_zero cu) (And.intro (right.widen c₂ c cu) ug)
  set A := ((X.chart n).x <| t • ·) '' Φ
  obtain ⟨γ, γ0, tiny⟩ := exists_pos_mul_lt ε0 (A.ncard * 2)
  let U (D : P → ℝ) := (X.chart n).x '' {φ | ∀ p, X.val n p φ ≤ D p}
  have fix (D) : U D ⊆ MulAction.fixedPoints 𝔖 X.F := image_subset_iff.2 fun φ _ g => (X.chart n).smul_x g φ
  have lower {a D W} (c : IsConvex D) (h : Spans (secs X) a 1 D W) : ∀ z ∈ U D, a * X.self.embed z ∈ secs X W := forall_mem_image.2 fun φ l =>
    add_zero W ▸ Spans.one_iff.1 h convex_zero _ ((add_zero D).symm ▸ mem_secs_of_mem_self_secs c (monomial_mem l))
  obtain ⟨k, h⟩ := (Narrows.image (z := ((X.chart n).x <| t • ·)) f (fix D₁) (fix D₂) fun φ m => (moves φ m).narrows γ0 fun s l =>
    have := below φ m s (mod_cast l.1) l.2
    ⟨⟨_, fun p => by simpa [map_rat_smul, Rat.smul_def] using (this p).1, rfl⟩, _, fun p => by simpa [map_rat_smul, Rat.smul_def] using (this p).2, rfl⟩).exists_shifts
    cu (Divisors.add_mem c cu) cu ma mb ua ub (zero_add (u • X.first) ▸ lower c₁ left) (lower c₂ right) ⟨fix _, fix _⟩
  refine ⟨k * k + 1, fun η η0 => ?_⟩
  have less {c} (k : ℝ) (z : 0 < c) : ∀ᶠ θ : ℝ in 𝓝 0, k * θ < c := ((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually_lt_const z
  obtain ⟨θ, θ0, s₁, s₂, s₃⟩ := ((less 2 p).and ((less 5 η0).and (less ((k * k + 1) * 10) γ0))).exists_gt
  obtain ⟨M, N, σ, τ, x, y, shifts⟩ := h θ θ0
  rw [add_assoc D] at y
  have cw := Divisors.add_mem cu (convex_first X (mul_nonneg Φ.ncard.cast_nonneg z))
  obtain ⟨q, r, b, m, terms, trades, slight, poly⟩ := shifts.exists_rule Z (spans.mono (image_image X.self.embed ..).ge) mg cW
    (by simp only [← add_smul]; exact (first_mono X (by linarith)).trans le) c cw cw θ0
    (by simp only [← add_smul]; exact (first_mono X (by linarith)).trans le) s₂.le ((X.isBig_first.smul (by positivity)).2.trans le) x y (f.image _)
    (forall_mem_image.2 fun φ _ => mem_all (mem_secs_of_mem_self_secs (X.isConvex (isPolytope_unit (t • φ))) (monomial_mem fun _ => le_rfl)))
  exact ⟨q, r, b, m, terms, trades, same ▸ slight.mono (by grw [← tiny, ← mul_assoc _ 10, s₃]; linarith), poly⟩

variable (B) in
theorem exists_eventuallyExchanges (flow : ∀ t > 0, ∃ φ : 𝔽 →ₒ 𝔽, IsDegreeDilation φ t) (c : IsConvex D) (p : 0 < w) : ∃ (n : ℕ) (Φ : Set (X.E n)), Φ.Finite ∧ ∃ v > 0,
    ∀ (Z : B.Seed) {S : B.Square} {C : S.Slight} (T : (Z.pairing S).Contacts), T.Slight = C.Exact → (∀ φ ∈ Φ, ∀ᶠ t in atTop, C.Moves φ v t) → T.EventuallyExchanges D w := by
  obtain ⟨ε, rfl⟩ : ∃ ε, w = 3 * ε := ⟨w / 3, by ring⟩
  replace p : 0 < ε := by linarith
  have big := X.isBig_first.smul p
  obtain ⟨⟨δ, δ0, lower⟩, η, η0, narrow⟩ := And.intro (X.self.eventually_lowers c big) (X.self.eventually_lowers convex_zero big)
  obtain ⟨n, Φ, Q, f, cv, near, below, g, mg, ug, spans⟩ := exists_monomials (X := X) c p (half_pos δ0)
  obtain ⟨⟨M, M0, bound⟩, N, N0, size⟩ := And.intro (X.exists_le_weak cv) (X.exists_le_weak c)
  have less {c} (k : ℝ) (z : 0 < c) : ∀ᶠ θ : ℝ in 𝓝 0, θ * k < c := ((continuous_mul_const k).tendsto' 0 0 (zero_mul k)).eventually_lt_const z
  obtain ⟨v, v0, s₁, s₂, s₃, s₄⟩ := ((less M η0).and ((less M (half_pos δ0)).and ((less Φ.ncard p).and (less 1 one_pos)))).exists_gt
  have tiny (p) : |v * Q p| ≤ v * M * X.weak p := by grw [abs_mul, bound, abs_of_pos v0, mul_assoc]
  have c₁ : IsConvex (v • Q ⊔ 0) := Divisors.sup_mem (Divisors.smul_mem v0.le cv) convex_zero
  have c₂ : IsConvex (Q ⊔ (1 - v) • Q) := Divisors.sup_mem cv (Divisors.smul_mem (by linarith) cv)
  refine ⟨n, Φ, f, v, v0, fun Z S C T same moves => ?_⟩
  have top := tendsto_nat_floor_atTop (α := ℝ)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp top).eventually (f.eventually_all.2 moves), top.eventually_gt_atTop 0, eventually_ge_atTop 0,
    (((tendsto_nat_floor_div_atTop.inv₀ one_ne_zero).sub_const 1).abs.mul_const N).eventually_le_const (u := δ) (by simpa)] with t moves k0 t0 close
  have le := Nat.floor_le t0
  rw [inv_div] at close
  simp only [Function.comp] at moves
  generalize ⌊t⌋₊ = k at *
  have pos : (0 : ℝ) < k := mod_cast k0
  have c' : IsConvex ((t / k) • D) := Divisors.smul_mem (by positivity) c
  have eq : (k : ℝ) • (t / k) • D = t • D := by rw [smul_smul, mul_div_cancel₀ _ pos.ne']
  have next (p) : |((t / k) • D) p - D p| ≤ δ * X.weak p := by
    have := X.weak_pos p
    grw [Pi.smul_apply, smul_eq_mul, ← sub_one_mul, abs_mul, size, ← close, mul_assoc]
  obtain ⟨φ, dilates⟩ := flow k (mod_cast k0)
  obtain ⟨h, mh, uh, first⟩ := (lower c' c next (fun p => by simpa using (mul_pos δ0 (X.weak_pos p)).le) k pos).widen (Divisors.smul_mem pos.le c')
    (Divisors.smul_mem pos.le c) (Divisors.smul_mem pos.le big.1)
  replace spans := (spans.widen (f.image _) c big.1).dilate dilates (mod_cast k0)
  simp only [Rat.cast_natCast, image_image, dilates.monomial] at spans
  replace spans := first.trans (spans.add (Divisors.smul_mem pos.le big.1)) (by simp)
  have left := narrow c₁ convex_zero (fun p => by
    have := tiny p; have := mul_lt_mul_of_pos_right s₁ (X.weak_pos p); dsimp; grind) (fun p => by simpa using (mul_pos η0 (X.weak_pos p)).le) k pos
  have right := lower c₂ c' (fun p => by have := tiny p; have := near p; have := mul_lt_mul_of_pos_right s₂ (X.weak_pos p); dsimp; grind) next k pos
  rw [eq, smul_smul _ ε] at spans right
  rw [one_mul, ← add_smul] at spans
  rw [smul_zero, smul_smul] at left
  refine Z.transfersDegree_of_moves T same f (mul_pos pos p) (by positivity) (by push_cast; nlinarith) (first_mono X (by nlinarith)) (Divisors.smul_mem t0 c) (Divisors.smul_mem pos.le c₁)
    (Divisors.smul_mem pos.le c₂) (sections_mono₂ (by simp only [smul_smul, ← add_smul]; exact first_mono X (by push_cast; nlinarith))
      (mul_mem_sections₂ (dilates.secs.2 (mem_secs_of_mem_self_secs big.1 mg)) mh)) (convex_first X (by positivity)) ((ug.map φ).mul uh)
    (spans.weaken (first_mono X (by nlinarith))) left right (fun φ m s a b p => ?_) moves
  push_cast at b ⊢
  have := mul_le_mul_of_nonneg_left (below φ m p) a
  have := mul_le_mul_of_nonneg_left (below φ m p) (show 0 ≤ k - s by nlinarith)
  simp only [Pi.smul_apply, Pi.sup_apply, smul_eq_mul, mul_max_of_nonneg _ _ pos.le, le_max_iff, Pi.zero_apply]
  obtain l | l := le_total 0 (Q p)
  exacts [⟨.inl (by nlinarith), .inl (by nlinarith)⟩, ⟨.inr (by nlinarith), .inr (by nlinarith)⟩]

end Fibration

end FormsAsCovers.Summit.Diagonal
