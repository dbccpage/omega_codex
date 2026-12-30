import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.TorsionReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.UnionOfSupports

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {F : Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {G M : P → ℝ} {a c : ℝ}

theorem on_of_finite (s : F.Small D) (a0 : 0 ≤ a) (c0 : 0 ≤ c) (mG : G ∈ F.base) (mM : M ∈ F.base) (M0 : 0 ≤ M)
    (crude : ∀ᶠ i in F.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (F.H i)⦄, IsThick E → |value (t i) E| ≤ c * size (F.h i) E)
    (cover : ∀ ε > (0 : ℝ), ∃ (k : ℕ) (S : Set (P → ℝ)), S.Finite ∧ (∀ U ∈ S, U ∈ F.base ∧ F.HasDeepNormOnLayer t D U a) ∧ ∀ p, 0 < G p → ∃ U ∈ S, G p ≤ k * max (U p) 0 + ε * M p) :
    F.HasDeepNormOnLayer t D G (290 * price d ^ 5 * a) := on_of_cover s a0 c0 mG mM M0 crude fun ε ε0 => by
  obtain ⟨k, S, fin, each, le⟩ := cover ε ε0
  obtain ⟨m, U, rfl⟩ := fin.fin_embedding
  refine ⟨m, k, fun j => if l : j < m then U ⟨j, l⟩ else 0, fun j => ?_, fun p => ?_⟩
  · dsimp only; split_ifs; exacts [each _ (mem_range_self _), ⟨zero_mem _, (on_empty s le_rfl).mono a0⟩]
  simp only [Finset.sum_range, Fin.is_lt, dite_true, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [nsmul_eq_mul]
  have pos (j) (_ : j ∈ Finset.univ) : 0 ≤ (U j)⁺ p := le_max_right ..
  obtain l | l := le_or_gt (G p) 0
  · exact l.trans (add_nonneg (mul_nonneg k.cast_nonneg (Finset.sum_nonneg pos)) (mul_nonneg ε0.le (M0 p)))
  obtain ⟨_, ⟨j, rfl⟩, le⟩ := le p l
  exact le.trans (by gcongr; exact Finset.single_le_sum pos (Finset.mem_univ j))

def Approach (T : Set (P → ℝ)) (V W M : P → ℝ) : Prop := ∀ ε > (0 : ℝ), ∃ k : ℕ, ∃ S ⊆ T, S.Finite ∧
  ∀ p, 0 < V p → (∀ y ∈ S, y p ≤ V p + k * W p) ∧ ∃ y ∈ S, V p ≤ y p + k * W p + ε * M p

def Scale.IsSlow.Serves {S : Scale X} {A f} (s : S.IsSlow A f) (t : S.I → Test S.H) (D : S.I → Set (P → ℝ)) (U E V W : P → ℝ) : Prop :=
  ∃ c ≥ 0, ∀ ε > 0, ∀ ⦃κ⦄ (m : κ ∈ Ioc 0 (1 / 2)), letI F := (s.fits m).family; ∃ R ∈ S.base, R ≤ V ∧ (∃ l : ℕ, V - E ≤ R + l • W) ∧
    F.HasDeepNormOnLayer (F.times U t) D (R - U) c ∧ ∃ x > 0, F.Dom x (U ⊓ R⁺) ∧ F.HasDeepNormOnLayer t D (R ⊓ W) (ε / x)

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_whole : ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → ∀ ⦃S : Scale X⦄ ⦃t⦄ ⦃D : S.I → Set (P → ℝ)⦄ ⦃f U E V W M G a b⦄,
    (∀ i, AreSmall X.self (D i) (δ • ⟨S.U, S.deg⟩ : Deg S.H)) → 0 ≤ a → 0 ≤ b → {U, E, V, W, M, G} ⊆ (S.base : Set (P → ℝ)) → 0 ≤ U → 0 ≤ E → 0 ≤ M → f ∈ Icc 0 W →
    (∀ p, 0 < G p → G p ≤ V p - (E p + U p)) → Approach {y ∈ S.base | ∃ A, ∃ s : S.IsSlow A f,
      s.Serves t D U E V W ∧ ∃ x > (0 : ℝ), (convex P).Dominates (x • A) (y - (E + U))⁺} V W M →
    (∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsThick E → |value (S.fits.family.times U t i) E| ≤ b * size (S.fits.family.h i) E) →
    S.fits.family.HasDeepNormOnLayer (S.fits.family.times U t) D (G ⊓ W) a → S.fits.family.HasDeepNormOnLayer (S.fits.family.times U t) D G (C * a) := by
  obtain ⟨C, C0, δ, δ0, main⟩ := exists_spare d
  have := price_one_le_frameConstant d; have s0 := slight_pos d
  refine ⟨290 * price d ^ 5 * (C + 1), by positivity, min δ (slight d), by positivity,
    fun P _ X spare S t D f U E V W M G a b small a0 b0 mem U0 E0 M0 fW inside near crude torsion => ?_⟩
  obtain ⟨mU, mE, mV, mW, mM, mG⟩ : U ∈ S.base ∧ E ∈ S.base ∧ V ∈ S.base ∧ W ∈ S.base ∧ M ∈ S.base ∧ G ∈ S.base := by simpa [insert_subset_iff] using mem
  have inf {u v} := inf_mem (F := S.fits.family) (u := u) (v := v)
  have sm : S.fits.family.Small D := fun i => (small i).more S.U.2
    (show S.U.1 + _ - S.U.1 ∈ (convex P).Convex by rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem (S.pos i).le S.B.2) s0.le (min_le_right ..)
  have pos (p) : 0 ≤ U p ∧ 0 ≤ E p ∧ 0 ≤ W p := ⟨U0 p, E0 p, fW.1.trans fW.2 p⟩
  have band {p} (l : 0 < G p) : 0 < V p := by linarith only [inside p l, l, pos p]
  rw [mul_assoc]
  refine on_of_finite sm (by positivity) b0 mG mM M0 crude fun ε ε0 => ?_
  obtain ⟨k, T, sub, fin, near⟩ := near ε ε0
  have k0 := k.cast_nonneg (α := ℝ)
  refine ⟨k + 1, insert (G ⊓ W) ((fun y => (y - (E + U)) ⊓ G) '' T), (fin.image _).insert _,
    forall_mem_insert.2 ⟨⟨inf mG mW, torsion.mono (by nlinarith only [a0, C0])⟩, forall_mem_image.2 fun y m => ?_⟩, fun p l => ?_⟩
  · obtain ⟨my, A, s, ⟨c, c0, each⟩, slow⟩ := sub m
    have mL := sub_mem my (add_mem mE mU); have mW' := add_mem mW (S.posPart (sub_mem my mV))
    have same {R : P → ℝ} (h : ∀ {p}, 0 < R p → 0 < V p) : (R ⊓ (W + (y - V)⁺))⁺ ≤ (k + 1 : ℝ) • (R ⊓ W)⁺ := fun p => by
      change max (min (R p) (W p + max (y p - V p) 0)) 0 ≤ (k + 1) * max (min (R p) (W p)) 0
      refine max_le ?_ (by positivity)
      obtain l | l := le_or_gt (R p) 0; · exact (min_le_of_left_le l).trans (by positivity)
      grw [← le_max_left (min ..), mul_min_of_nonneg _ _ (by positivity), max_le (sub_le_iff_le_add'.2 ((near p (h l)).1 y m)) (mul_nonneg k0 (pos p).2.2)]
      exact min_le_min (by nlinarith only [k0, l]) (by linarith only)
    refine ⟨inf mL mG, (main spare s (t := t) (W := W + (y - V)⁺) (fun i => (small i).more S.U.2 (by simp) δ0.le (min_le_left ..)) a0 c0
      (by simpa [insert_subset_iff] using ⟨mU, mW', mL, mG⟩) U0 (le_add_of_le_of_nonneg fW.2 (posPart_nonneg _)) slow (sm.on torsion (inf mG mW') _ (same band))
      fun ε ε0 κ m => ?_).mono (by linarith only [a0])⟩
    obtain ⟨R, mR, le, ⟨l, deep⟩, bound, x, x0, dom, tors⟩ := each ε ε0 m
    refine ⟨R, mR, ⟨l + 1, fun p => ?_⟩, bound, x, x0, dom, Small.on (fun i => (small i).more S.U.2 (show S.U.1 + _ - S.U.1 ∈ (convex P).Convex by
      rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem (S.pos i).le (s.fits m).convex) s0.le (min_le_right ..)) tors (inf mR mW') _ (same (·.trans_le (le _)))⟩
    have deep : V p - E p ≤ R p + l * W p := by simpa using deep p
    change max (y p - (E p + U p)) 0 ≤ (l + 1) * (max (R p - U p) 0 + (W p + max (y p - V p) 0))
    have w := (pos p).2.2
    exact max_le (by linarith only [deep, w, le_max_left (R p - U p) 0, le_max_left (y p - V p) 0,
      show 0 ≤ l * (max (R p - U p) 0 + max (y p - V p) 0) by positivity]) (by positivity)
  obtain ⟨y, m, le⟩ := (near p (band l)).2
  have e : 0 ≤ ε * M p := mul_nonneg ε0.le (M0 p)
  have key {u : ℝ} (h : G p ≤ (k + 1) * u + ε * M p) : G p ≤ (k + 1 : ℕ) * max (min (G p) u) 0 + ε * M p := by
    grw [← le_max_left]; push_cast
    obtain c | c := min_choice (G p) u <;> rw [c]
    exacts [by nlinarith only [k0, l, e], h]
  obtain c | c := le_total (y p - (E p + U p)) (W p)
  · exact ⟨_, .inl rfl, key (by linarith only [inside p l, le, c])⟩
  exact ⟨G ⊓ (y - (E + U)), .inr ⟨y, m, inf_comm ..⟩, key (u := y p - (E p + U p)) (by nlinarith only [inside p l, le, c, k0])⟩

end FormsAsCovers.Summit.Boundary
