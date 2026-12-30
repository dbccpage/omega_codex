import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.SaturatedQuotient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Seeds PartialClassEmbedding Pairing
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

variable {P I J ι : Type} [Divisors P] {d K o : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I} {t δ : ℝ} {𝓓 : Deep B H l}
local notation "𝔤" => ParametrisedFamilies.gauge _

def Spot.widen (x : Spot 𝓓 K o δ) (cv : IsConvex H) (H0 : 0 ≤ H) (E0 : ∀ i, 0 ≤ (𝓓.E i).1) {N : ℕ} (le : K ≤ N) : Spot 𝓓 N o δ :=
  have p : (0 : ℝ) ≤ N - K := sub_nonneg.2 (Nat.cast_le.2 le)
  { x with
    slow := ⟨x.slow.1, (x.slow.2.add (cv.const_mul p)).congr fun _ => by dsimp; ring⟩
    base i := ⟨(x.base i).1, by convert add_mem (x.base i).2.1 (B.cone.smul_mem p (𝓓.E i).2) using 1; module,
      (x.base i).2.2.trans (smul_le_smul_of_nonneg_right (Nat.cast_le.2 le) (E0 i))⟩
    le := ⟨x.le.1, x.le.2.1.trans (smul_le_smul_of_nonneg_right (by linarith) H0), x.le.2.2.trans (smul_le_smul_of_nonneg_right (Nat.cast_le.2 le) H0)⟩ }

structure ContainsRowsAtPoints (f : ScaledKernel κ t) (p : κ.S.Rule) (x : ι → Spot 𝓓 K o δ) (i : I) (Z : Bool → (P → ℝ) → (𝓓.A i).Sub)
    (S : Sheet (f.AmbientQuotient (𝓓.A i) p) X (𝓓.h i) ⟨(𝓓.A i).R⟩) (e : ℝ≥0) : Prop where
  act : S.u = f.act (𝓓.A i) p
  form : ∃ (J : Type) (L : Last _ J X (𝓓.h i) ⟨(𝓓.A i).R⟩) (O : _) (F : ι → _), letI n := o + (K + d + 2) + 1
    S = L.sheet o n ∧ ∀ j, L.T j = (𝔤).closure (f.blur (𝓓.A i) p (𝓓.h i) O Z F (L.z ·) j (n • (convex P).polar _))
  saturated : ∃ (J : Type) (L : Last _ J X (𝓓.h i) ⟨(𝓓.A i).R⟩), S = L.sheet o (o + (K + d + 2) + 1) ∧
    (∀ y, (convex P).polar _ - L.z y ∈ (X.self.all.rich (𝓓.h i)).nef) ∧ (𝔤).Closed (L.T false)
  row (j k) (c : Deg (𝓓.h i)) : c.1 = (x k).s + (x k).c i → ∀ D ∈ (x k).degrees t, letI U := f.row (𝓓.A i) p D (Z j ((o : ℝ) • (𝓓.E i).1 + (x k).c i))
    U ≤ cond j (S.row c).hi (S.row c).lo ∧ 𝔤 (cond j (S.row c).hi (S.row c).lo) U ≤ e

theorem IsNearlyRegularOnWindow.mono {h 𝒱 M z e e' L ℓ} (k : IsNearlyRegularOnWindow (X := X) (h := h) (𝒱 := 𝒱) (J := J) M z K e L ℓ) (le : e ≤ e') : IsNearlyRegularOnWindow M z K e' L ℓ :=
  { k with flaw := fun 𝔹 _ _ m => (k.flaw 𝔹 m).trans le, ray := fun n l => (k.ray n l).trans (add_le_add le_rfl le) }

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_ripe_thickening (least : ℕ) : ∃ (N o : ℕ) (c : ℝ), (0 ≤ c ∧ least ≤ o) ∧ ∀ K ≥ N, ∃ C C' : ℕ, o + K < C ∧ ∀ {P I : Type} [Divisors P] [Countable I] {X : Summit.Model P d} {B : Diagonal.Base X} {H ω}
    {m : ℝ} {δ η : ℝ≥0}, IsConvex H → IsLarge H → 0 ≤ m → Tendsto ω (𝓝 0) (𝓝 0) → 0 < δ → 6 * d * δ ≤ 1 → 0 < η →
    ∀ u, IsConvex (H - u) → ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {wide β F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > (0 : ℝ≥0), ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {l : Filter I} (𝓓 : Deep B H l) {J ι : Type} [Fintype J] [Fintype ι] (Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub) (x : ι → Spot 𝓓 K o δ)
      (z : ∀ i, J → Deg (𝓓.h i)), (∀ i, 0 ≤ (𝓓.E i).1) → Z false ≤ Z true →
    (∀ k, IsPreservedAnnihilator 𝓓 Z u fun i => (z i k).1) → (∀ k i, 0 ≤ (z i k).1 ∧ IsConvex ((𝓓.h i).1 - (z i k).1)) →
    (∀ j i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z j i D ≤ (Z j i D').comap ((𝓓.A i).y (raise s))) →
    (∀ j, ∀ F ∈ insert 0 (Set.range fun k i => (o : ℝ) • (𝓓.E i).1 + (x k).c i), 𝓓.Rows wide C m ω (family 𝓓 (Z j) F)) →
    ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧ ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) →
      κ.C.Slight ν q.B → ∀ ⦃T : PartialClassEmbedding.Test (X.self.all.axes (𝓓.h i))⦄ ⦃m'⦄ ⦃ℓ : Bool → _⦄ ⦃a : Bool → _⦄ ⦃y σ : ℝ⦄, T.IsPlain → T.Suits (stage X (𝓓.h i) ∅ (𝓓.A i).R) →
      (∀ j, (𝓓.A i).TranslatesApproximateTest T H β C δ m' η (Z j i 0) (ℓ j) (a j) ∧ ∀ n ≤ C, 𝔤 (Z j i ((n + δ : ℝ) • (𝓓.h i).1)) ⊥ ≤ ℓ j n + η ∧ δ * ℓ j n ≤ η) →
      (∀ g ∈ β, |a true g - a false g - y| ≤ σ) → ∃ μ ∈ Set.Icc μ₀ μ₀⁻¹, letI e : ℝ≥0 := C' * (Fintype.card (Option ι × Option J) * (μ * η))
        𝔤 (f.row (𝓓.A i) (q * r i) ((t * δ) • H) (Z true i 0)) ⊥ ≤ ↑(μ * ℓ true 0 + e) ∧
        ∃ S L v, ContainsRowsAtPoints f (q * r i) x i (Z · i) S e ∧ IsNearlyRegularOnWindow S.mod (z i) K e L (fun n => μ * (ℓ true (n + o) - ℓ false (n + o))) ∧ HasApproximateTest S.mod T o N c e v ∧ |v - μ * y| ≤ μ * σ := by
  obtain ⟨⟨N, scores⟩, o, blur, late⟩ := And.intro (exists_hasApproximateTest d) ((eventually_blur d).and (eventually_ge_atTop least)).exists
  obtain ⟨c, c0, scores⟩ := scores o
  refine ⟨N, o, c, ⟨c0, late⟩, fun K long => ?_⟩
  obtain ⟨C, C', far, blur⟩ := blur (K + d + 2)
  obtain ⟨A, l₁, l₂⟩ := exists_ge_ge (2 * (2 ^ (d + 1) * (d + 2) * (d + 3))) (2 * (d + 1))
  refine ⟨C, A * (C' * C), by omega, fun {P I _ _ X B H ω m δ η} cv large zm lim pδ small pos killer drop => ?_⟩
  obtain ⟨𝓣, valid, blur⟩ := blur (I := I) (B := B) cv large zm lim pδ small pos killer drop
  refine ⟨𝓣, valid, fun {wide β F₀} κ cell trades => ?_⟩
  obtain ⟨μ₀, pμ, e, e0, blur⟩ := blur κ cell trades
  refine ⟨μ₀, pμ, fun ζ pζ => (blur ζ pζ).imp fun ν => .imp_right fun blur => ?_⟩
  filter_upwards [blur, eventually_ge_atTop 0] with t blur t0 f l 𝓓 J ι _ _ Z x z E0 le sort kills keeps rows
  refine (blur f 𝓓 Z (x · |>.widen cv large.nonneg E0 (by omega)) (fun k i => z i k) E0 sort keeps rows).imp
    fun O => .imp fun r ⟨count, sub, each, blur⟩ => ⟨count, sub, each, ?_⟩
  filter_upwards [blur] with i blur q aside slight T m' ℓ a y σ plain suits calm near
  have on := (aside.mono Set.sdiff_subset).mul ((each i).1.mono sub)
  obtain ⟨n, ρ, g, least, blur⟩ := blur aside slight on T plain m'
  replace blur j := blur j (calm j).1 (calm j).2
  let M := f.blur (𝓓.A i) (q * r i) (𝓓.h i) (e • H + (t * δ) • (𝓓.h i).1) (Z · i) (fun k => (o : ℝ) • (𝓓.E i).1 + (x k).c i) (z i ·)
  have first := (Gauge.mono_left _ ((f.row_mono (D := (t * δ) • H) (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (smul_nonneg e0 large.nonneg) (smul_le_smul_of_nonneg_left
    ((le_add_of_nonneg_right (E0 i)).trans (𝓓.eq i).ge) (mul_nonneg t0 δ.coe_nonneg))) (by simp)) le_rfl).trans (f.rows_le_blur (Z := (Z · i)) true _))).trans
      ((blur true (M true) le_rfl (f.lattice_blur on _) (Gauge.le_closure ..)).1.size 0 (by simp)).1
  have size := (Gauge.closure_left ..).trans_le ((blur true (M true) le_rfl (f.lattice_blur on _) (Gauge.le_closure ..)).1.size _ le_rfl).1
  let S : Last (f.AmbientQuotient (𝓓.A i) (q * r i)) J X (𝓓.h i) ⟨(𝓓.A i).R⟩ := ⟨_, f.action on, fun j => (𝔤).closure (M j ((o + (K + d + 2) + 1) • (convex P).polar _)), z i,
    large.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (𝓓.eq i ▸ le_add_of_nonneg_right (E0 i)) k.1.le)⟩, Gauge.closure_mono _ (f.blur_le (Z := (Z · i)) (le i) _),
    ne_top_of_le_ne_top ENNReal.coe_ne_top size, (kills · i |>.1)⟩
  replace blur j := blur j (S.row (o + (K + d + 2) + 1) j) (S.le_row _ (M := M) (f.lattice_blur on) (fun _ => Gauge.le_closure ..) fun k b =>
    le_trans (b := M true b) (by cases j; exacts [f.blur_le (Z := (Z · i)) (le i) _, le_rfl]) (f.blur_kills (y := k) t0 (kills · i |>.1) (add_comm ..).le)) (S.lattice _ j) (S.row_last _ j)
  have cost {B : ℕ} (l : B ≤ A) (n μ : ℝ≥0) : B * (C' * (n * (C * μ))) ≤ (A * (C' * C) : ℕ) * (n * μ) := by grw [l]; push_cast; exact le_of_eq (by ring)
  have ripe := S.isRipe (kills · i |>.2) size (blur · |>.1)
  simp only [NNReal.coe_mul _ (ℓ _ _), ← mul_sub] at ripe
  refine ⟨_, least, first.trans (ENNReal.coe_le_coe.2 (add_le_add le_rfl (le_trans (by simp) (cost (B := 1) (by omega) ..)))),
    S.sheet o (o + (K + d + 2) + 1), _, _, ⟨rfl, ⟨J, S, _, _, rfl, fun _ => rfl⟩, ⟨J, S, rfl, (kills · i |>.2), QuaternionForms.Gauge.closed_closure ..⟩, fun j k c eq D mem => ?_⟩, ripe.mono (le_trans (le_of_eq (by push_cast; ring)) (NNReal.coe_le_coe.2 (cost l₁ ..))),
    fun E W u v thick ε l => scores S (by omega) suits (blur · |>.1) u v thick ε (le_trans (le_of_eq (by push_cast; ring)) ((NNReal.coe_le_coe.2 (cost l₂ ..)).trans l)), ?_⟩
  · have same := S.sub_row (o + (K + d + 2) + 1) (a := c + o • (convex P).polar _) j (by
      convert ((x k).dom eq).nef (x := K + 3) (y := -1) (by positivity) (by linarith) using 1; change _ = _ • (convex P).polar _ + _; module)
    rw [show cond j _ _ = (S.sub (o + (K + d + 2) + 1) j).row (c + o • (convex P).polar _) by cases j <;> rfl, same, add_comm c]
    exact ((blur j).2 k c eq D mem).imp_right (·.trans (ENNReal.coe_le_coe.2 (le_trans (by simp) (cost (B := 1) (by omega) ..))))
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  grw [← mul_sub, ← mul_sub, abs_mul, NNReal.abs_eq, near _ (g k).2]

end FormsAsCovers.Summit.Far.Subquotient₃
