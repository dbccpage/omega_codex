import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTranslates.QuotientTranslates

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large
open scoped NNReal

variable {G B S R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r b n : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
  [BigLength R] [AddCommGroup V] [Module R V] {ρ : B →+* Module.End R V} {N : G → Submodule R V} {η : ℝ≥0} {x y k : ℝ}

theorem Rounds.twist {E : 𝔸.Mod R} {f} (h : Rounds (ρ := ρ) (b + n) N η E f) : ∃ g, Rounds (ρ := ρ) b (N <| · + n • 𝔸.h) η ((Shear.tw _ _ (n • 𝔸.h)).obj E) g := by
  obtain ⟨K, u, e, s, w⟩ := h.1.exists_strict f
  have k := (shows_of s).gives h.1 e w
  let L := (twistComplex 𝒜 R (n • 𝔸.h)).obj K
  let v : L.X 0 ⟶ amb 𝒜 ρ := GrMod.homMk (fun a => (atZero u).app (a + n • 𝔸.h)) fun a c x m =>
    ((atZero u).comm _ _ x).trans (_ ≫= (GrMod.mk'_act (by simpa using m)).trans (GrMod.mk'_act m : (amb 𝒜 ρ).act a c x = _).symm)
  let i : (𝔸.Q R).obj L ≅ ((Shear.tw _ _ (n • 𝔸.h)).obj E).obj := ((𝔸.twistQ R _).app K).symm ≪≫ (𝔸.twist R _).mapIso e
  have o := (shows_of (K := L) fun a => saturated_twist.2 (s _)).gives h.1 i (i.hom_inv_id_assoc ((𝔸.Q R).map (HomologicalComplex.mkHomToSingle v fun j (e : j + 1 = 0) =>
    eq_neg_of_add_eq_zero_left e ▸ GrMod.hom_ext fun a => congr($(k.zero).app (a + n • 𝔸.h)))))
  generalize i.inv ≫ _ = g at o
  replace o : Gives L v g := by simpa [atZero, HomologicalComplex.mkHomToSingle_f] using o
  refine ⟨g, h.1, fun _ _ p => by simpa using h.high _ p, fun m l => ?_, fun m l => ?_, fun m l => ?_, fun m l => ?_, fun m l => ?_⟩ <;> replace l := Nat.add_le_add_right l n
  · simpa [add_nsmul] using h.neg l
  · simpa [add_nsmul] using h.pos l
  · have := h.inj l
    rw [add_nsmul, k.hl, k.hrank] at this; rwa [o.hl, o.hrank]
  · have := h.le l
    rw [k.le, add_nsmul] at this; rwa [o.le]
  · have := h.ge l
    rw [k.ge, add_nsmul] at this; rwa [o.ge]

namespace Test
variable [Module ℝ G] {T T₀ : Test 𝔸}

structure IsShiftedMultiple (T T₀ : Test 𝔸) (k : ℝ) (n : ℕ) : Prop where
  same : T.ξ = T₀.ξ
  eq (χ : G → ℝ) : ∑ a ∈ T.t.support, T.t a * χ a = k * ∑ a ∈ T₀.t.support, T₀.t a * χ (a + n • 𝔸.h)

variable (t : T.IsShiftedMultiple T₀ k n)
include t

theorem IsShiftedMultiple.exists_has {E : 𝔸.Mod R} {f} (h : Rounds (ρ := ρ) (b + n) N η E f) (thick : Infinity.Thickness.Thick T₀.ξ E) :
    ∃ z, T₀.Has ρ b (N <| · + n • 𝔸.h) η z ∧ value T.t E = k * z := let ⟨g, o⟩ := h.twist
  ⟨value T₀.t ((Shear.tw _ _ (n • 𝔸.h)).obj E), ⟨_, g, o, thick.twist T.rich.toAmple _, by simp⟩, by simpa [value, chi] using t.eq E.obj.chi⟩

theorem IsShiftedMultiple.forth : T.Has ρ (b + n) N η x → ∃ y z, T₀.Has ρ b N η y ∧ T₀.Has ρ b (N <| · + n • 𝔸.h) η z ∧ |k * z - x| ≤ η := fun ⟨E, f, h, thick, near⟩ =>
  let ⟨z, has, e⟩ := t.exists_has h (t.same ▸ thick)
  ⟨value T₀.t E, z, Has.mono ⟨E, f, h, t.same ▸ thick, by simp⟩ le_self_add le_rfl, has, e ▸ near⟩

theorem IsShiftedMultiple.back [NeZero r] [Algebra ℚ R] (wide : (r + 2) * width r ≤ b) (new : T₀.Has ρ b (N <| · + n • 𝔸.h) η x) :
    T₀.Has ρ (b + n) N η y → ∃ z, T.Has ρ (b + n) N η (k * z) ∧ |z - x| ≤ (sumCost r + 1) * (η + η) := fun ⟨E, f, h, thick, _⟩ =>
  let ⟨z, has, e⟩ := t.exists_has h thick
  ⟨z, ⟨E, f, h, t.same ▸ thick, by simp [e]⟩, (has.mono ((le_next (b := 0)).1.trans wide) le_rfl).unique (new.mono wide le_rfl)⟩

end Test

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

namespace FormsAsCovers.Summit.Diagonal.LatticeTranslates

open RamanujanBound PartialClassEmbedding Filter Topology GaussianFoundations.Laurent Tests.Filtration
open Grand.Limit (Divisors IsConvex)
open scoped ENNReal NNReal

variable {d : ℕ} [NeZero d]

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

attribute [local irreducible] spanned

section
variable {P I : Type} [Divisors P] {X : Model P d}

theorem add_steps {h : (convex P).Convex} (D : Deg h) (n : ℕ) (c : ℝ) : (D + n • (X.self.all.axes h).h).1 + c • h.1 = D + (c + n) • h.1 := by
  change D.1 + n • h.1 + _ = _; module

theorem IsPair.exists_isPair_shift {R V : Type} [Ring R] [Algebra ℚ R] [BigLength R] [AddCommGroup V] [Module R V] {w : X.self.flat.Fn →+* Module.End R V} {h}
    {T T₀ : PartialClassEmbedding.Test (X.self.all.axes h)} {𝒦 c δ C n m η ζ Z a k} (p : IsPair w T 𝒦 c δ (C + n) m η ζ Z a) (t : T.IsShiftedMultiple T₀ k n) (z : 0 ≤ h.1) :
    ∃ x : (Bool → ℝ) × (Bool → ℝ), IsPair w T₀ 𝒦 c δ C m η ζ Z x.1 ∧ IsPair w T₀ 𝒦 (c + n) δ C m η ζ Z x.2 ∧ ∀ j, |k * x.2 j - a j| ≤ η := by
  choose x y old new near using fun j => t.forth (p.has j)
  have e (j : ℕ) : j + (c + n) = ↑(j + n) + c := by push_cast; ring
  refine ⟨(x, y), { p.mono z le_self_add with has := old }, ⟨p.le, fun j => ⟨?_, fun l => ?_⟩, fun j => by simpa only [add_steps] using new j, fun l => ?_, fun l => ?_⟩, near⟩ <;> rw [e]
  exacts [(p.margins j).1, (p.margins j).2 (by omega), p.short (by omega), p.kills (by omega)]

variable {h q : I → (convex P).Convex} (T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (h i))) (ρ : I → P → P) (s : ℝ) (D : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (q i)))

def IsDriftOfEarlierTests : ℕ → Prop
  | 0 => ∀ i, Differs (T i) (ρ i) s (D i)
  | K + 1 => ∃ n ≤ K + 1, ∀ i, ∃ T₀ k, |k| ≤ 1 ∧ (T i).IsShiftedMultiple T₀ k n ∧ ((T i).IsPlain → T₀.IsPlain) ∧ Differs T₀ (ρ i) s (D i)

variable {T ρ s D} in
theorem IsDriftOfEarlierTests.out : ∀ {K}, IsDriftOfEarlierTests T ρ s D K → ∃ n ≤ K, ∀ i, ∃ T₀ k, |k| ≤ 1 ∧ (T i).IsShiftedMultiple T₀ k n ∧ ((T i).IsPlain → T₀.IsPlain) ∧ Differs T₀ (ρ i) s (D i)
  | 0, e => ⟨0, le_rfl, fun i => ⟨T i, 1, abs_one.le, ⟨rfl, by simp⟩, id, e i⟩⟩
  | _ + 1, e => e

end

theorem abs_shifted_diff_sub_le {a x y z : Bool → ℝ} {k η u e : ℝ} (one : |k| ≤ 1) (first : ∀ j, |k * x j - a j| ≤ η) (calm : |y true - y false - (x true - x false)| ≤ e) (last : ∀ j, |z j - y j| ≤ u) :
    |k * z true - k * z false - (a true - a false)| ≤ 1 * (u + u + e) + (η + η) :=
  le_of_eq_of_le (congrArg _ (by ring)) (norm_add_le_of_le (norm_mul_le_of_le (α := ℝ) one (norm_add_le_of_le (norm_sub_le_of_le (E := ℝ) (last true) (last false)) calm))
    (norm_sub_le_of_le (E := ℝ) (first true) (first false)))

set_option maxHeartbeats 400000 in
variable (d) in
theorem exists_calm_shifted (K M : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ {P : Type} [Divisors P] {X : Model P d} {H}, X.IsBig H → IsLarge H → ∀ c ≥ (2 * d : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∃ ε > 0,
    ∀ {I κ : Type} {l : Filter I} {E : I → P → ℝ} {h q : I → (convex P).Convex} {g : I → _} {ρ : I → P → P} {T : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (h i))}
      {D : ∀ i, PartialClassEmbedding.Test (X.self.all.axes (q i))} {z : ∀ i, κ → Deg (q i)} {R V : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] [∀ i, AddCommGroup (V i)]
      [∀ i, Module (R i) (V i)] {w : ∀ i, X.self.flat.Fn →+* Module.End (R i) (V i)} {Z : ∀ i, Bool → _} {a : I → Bool → ℝ} {η ζ : ℝ≥0} {s A : ℝ},
      IsDriftOfEarlierTests T ρ s D M → (∀ i, IsConvex (E i) ∧ 0 ≤ E i ∧ (h i).1 = H + E i) → HasDeepNorm X l D z A → A ∈ Set.Ioc 0 1 → 0 < η → 1 ≤ s →
      (∀ᶠ i in l, (T i).IsPlain ∧ Moves (X := X) (g i) (ρ i) ∧ E i ∘ ρ i = E i ∧ H ∘ ρ i ∈ ball X H ε ∧ IsPair (w i) (T i) (.range (z i ·)) c δ C m η ζ (Z i) (a i) ∧
        ∀ k, 0 ≤ (z i k).1 ∧ (convex P).Dominates ((C : ℝ)⁻¹ • E i) (z i k)) →
      ∀ᶠ i in l, ∃ b : Bool → ℝ, |b true - b false - (a i true - a i false)| ≤ s * C * (η + A * ζ) ∧ ∀ j, letI Λ := spanned X.self.wide (w i) (Z i j)
        Fits (T i) K δ m (C * η) (moved (g i) (w i)) (fun D => Λ ((D.1 + c • (h i).1) ∘ ρ i)) (fun n => (𝔤 (Λ ((n + c) • (h i).1)) ⊥).toNNReal) (b j) := by
  obtain ⟨B, range, wide⟩ := exists_ge_ge K ((d + 2) * width d)
  obtain ⟨C, pC, calm⟩ := exists_translate_test_bound d (B + M)
  obtain ⟨C', long, cost⟩ := ((eventually_ge_atTop (C + M)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (C + |4 * (sumCost d + 1) * C + 2| : ℝ))).exists
  refine ⟨C', by omega, ?_⟩
  intro P _ X H big large c far δ mδ m
  obtain ⟨ε₀, p₀, first⟩ := calm big large c far δ mδ m
  choose ε₁ p₁ second using fun n : ℕ => calm big large (c + n) (le_add_of_le_of_nonneg far n.cast_nonneg) δ mδ m
  obtain ⟨ε, pε, le₀, le₁⟩ := ((eventually_le_nhds p₀).and ((Set.finite_Iic M).eventually_all.2 fun n _ => eventually_le_nhds (p₁ n))).exists_gt
  have balls {D e} (l : ε ≤ e) (k : D ∈ ball X H ε) : D ∈ ball X H e := ⟨k.1, fun p => (k.2 p).imp_right (·.trans (mul_le_mul_of_nonneg_right l (X.weak_pos p).le))⟩
  refine ⟨ε, pε, ?_⟩
  intro I κ l E h q g ρ T D z R V _ _ _ _ _ w Z a η ζ s A differs deep norm mA pη one all
  obtain ⟨n, few, earlier⟩ := differs.out
  choose T₀ k unit shift plain differs using earlier
  have up (i) : 0 ≤ (h i).1 := (deep i).2.2 ▸ add_nonneg large.nonneg (deep i).2.1
  have less : C ≤ C' := by omega
  have dom {i u} (k : (convex P).Dominates ((C' : ℝ)⁻¹ • E i) u) : (convex P).Dominates ((C : ℝ)⁻¹ • E i) u :=
    have c := Divisors.smul_mem (c := (C : ℝ)⁻¹ - (C' : ℝ)⁻¹) (sub_nonneg.2 (by gcongr)) (deep i).1
    k.imp (fun k => (congrArg IsConvex (by module)).mp (Divisors.add_mem k c)) fun k => (congrArg IsConvex (by module)).mp (Divisors.add_mem k c)
  obtain rfl | _ := l.eq_or_neBot
  · exact eventually_bot
  obtain ⟨x, pairs⟩ := (all.mono fun i k => (k.2.2.2.2.1.mono (B := C + n) (up i) (by omega)).exists_isPair_shift (shift i) (up i)).choice
  replace first := first (g := g) (w := w) (Z := Z) (a := (x · |>.1)) (ζ := ζ) differs deep norm mA pη one <| by
    filter_upwards [all, pairs] with i ⟨p, moves, fixed, near, _, small⟩ pair using ⟨plain i p, moves, fixed, balls le₀ near, pair.1, (small · |>.imp_right dom)⟩
  replace second := second n (g := g) (w := w) (Z := Z) (a := (x · |>.2)) (ζ := ζ) differs deep norm mA pη one <| by
    filter_upwards [all, pairs] with i ⟨p, moves, fixed, near, _, small⟩ pair using ⟨plain i p, moves, fixed, balls (le₁ n few) near, pair.2.1, (small · |>.imp_right dom)⟩
  filter_upwards [first, second, pairs] with i ⟨_, _, old⟩ ⟨y, near, new⟩ ⟨_, _, start⟩
  choose v has close using fun j => (shift i).back (x := y j) wide (by simpa only [add_steps] using (new j).has.mono le_self_add le_rfl)
    ((old j).has.mono (Nat.add_le_add_left few B) le_rfl)
  have error : (C * η : ℝ≥0) ≤ C' * η := by gcongr
  refine ⟨(k i * v ·), (abs_shifted_diff_sub_le (unit i) start near close).trans ?_, fun j => ?_⟩
  · have := mA.1
    grw [← cost, mul_add s, add_mul (s * C)]
    nth_grw 3 [← one]; nth_grw 3 [← show 0 ≤ A * ζ by positivity]; grw [← le_abs_self]; exact le_of_eq (by push_cast; ring)
  have f := (old j).mono (le_add_right range); have e := ENNReal.coe_le_coe.2 error
  exact ⟨f.lattice, (has j).mono (le_add_right range) error, fun n l => (f.large n l).trans (add_le_add le_rfl e), fun n l => (f.bounded n l).trans (mul_le_mul_right e _),
    fun n l => (f.margin n l).trans e, fun n l => (f.spans n l).trans e⟩

end FormsAsCovers.Summit.Diagonal.LatticeTranslates
