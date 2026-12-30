import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.KernelEnvelope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RegularQuotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding Native Subquotient₃ LatticeTranslates
open GaussianFoundations.TestsBoundedBy (odd)
open Wide (worse)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I J ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)}
  {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : (convex P).Convex} {l : Filter I} {t θ : ℝ} {K o : ℕ} (S : Diagonal.Scales J B H.1 l)

variable (wide β) in
structure Suited (N : ℕ) (ε s a : ℝ) (lag : ℕ := 0) : Prop where
  spans : ∃ 𝔅, B.Spans 𝔅 wide
  small : S.IsSmall N
  killers (i j) : 0 ≤ (S.g i j).1 ∧ (S.g i j).1 ≤ S.E i ∧ (S.E i).1 - S.g i j ∈ B.cone
  steady : S.IsSteady β ε s a lag
  one : 1 ≤ s
  deep : a ∈ Set.Ioc 0 1

variable (H) in
def eighth : (convex P).Convex := ⟨(8⁻¹ : ℝ) • H.1, Divisors.smul_mem (by simp) H.2⟩

theorem val_eighth : (eighth H).1 = (8⁻¹ : ℝ) • H.1 := rfl

theorem dom (i) : (eighth H).1 ∈ Deg (S.h i) := Submodule.smul_mem _ _ (S.fibre H.2 i).2

structure LatticeQuotientFamily : Type 1 where
  {A : I → Native X}
  L (i) : (A i).Limit
  (Γ Z : ∀ i, Deg (S.h i) → (A i).Sub)
  y : I → ℝ

namespace LatticeQuotientFamily

variable {S} (Q : LatticeQuotientFamily S)

abbrev V (j : Bool) (i) := cond j (Q.Γ i) (Q.Z i)

abbrev W (U : P → ℝ) (j i) := (Q.L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Q.Γ i (d • 𝐩 (S.h i))) (Q.V j i (d • 𝐩 (S.h i)))

structure AreVeryRegular (k N : ℕ) (δ : ℝ) (m η size : ℝ≥0) : Prop where
  quotient (i) : (Q.A i).Quotient (S.T i) (S.g i) N δ m η size (Q.Γ i) (Q.Z i) (Q.y i)
  keeps (i D) : (Q.L i).Keeps (Q.Γ i D)
  early (j i) : ∃ T x, T.IsPlain ∧ (Q.A i).Tame T N δ m η (fun D => Q.V j i (D - k • 𝐩 (S.h i))) x

def HasRowsAtPoints [Fintype J] (f : ScaledKernel κ t) (U : P → ℝ) (x : ι → Spot (S.limit Q.L) K o θ) (N : ℕ) (c σ : ℝ) (size μ e : ℝ≥0) (i : I) (p : κ.S.Rule) : Prop :=
  ∃ M R v, ContainsRowsAtPoints f p x i (Q.W U · i) M e ∧ IsNearlyRegularOnWindow M.mod (S.g i) K e R (fun _ => μ * size) ∧ HasApproximateTest M.mod (S.T i) o N c e v ∧ |v - μ * Q.y i| ≤ μ * σ

end LatticeQuotientFamily

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_sized (least : ℕ) (lag : ℕ → ℕ := fun _ => 0) : ∃ (N o : ℕ) (c : ℝ), (0 ≤ c ∧ least ≤ o) ∧ ∀ K ≥ N, ∀ n : ℕ, ∃ (N' : ℕ) (C C' : ℝ≥0), n + 3 * d ≤ N' ∧ 0 < N' ∧
    ∀ {P : Type} (J : Type) [Divisors P] [Nonempty P] [Fintype J] {X : Summit.Model P d} {H : (convex P).Convex}, IsLarge H.1 → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0,
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} [Countable I] {B : Diagonal.Base X} {l : Filter I} {wide β s a} (S : Diagonal.Scales J B H.1 l), Suited wide β S N' ε s a (lag K) →
    ∃ U, IsConvex U ∧ (2 * d : ℝ) • H.1 ≤ U ∧ ∀ (Q : LatticeQuotientFamily S) {size}, (∀ i, (Q.A i).Quotient (S.T i) (S.g i) N' δ m η size (Q.Γ i) (Q.Z i) (Q.y i) ∧ ∀ D, (Q.L i).Keeps (Q.Γ i D)) →
    (∀ᶠ i in l, ∀ j, 𝔤 (Q.W U j i ((n + θ) • (S.h i).1)) ⊥ ≤ lengths (Q.V j i) n + ↑(C * η)) ∧ ∃ 𝓣 : Finset ((P → ℝ) × ℝ), (∀ a ∈ 𝓣, IsConvex a.1 ∧ 0 < a.2) ∧
    ∀ {F₀} (κ : Diagonal.Kernel B wide β F₀), IsCell F₀ β → (∀ a ∈ 𝓣, κ.C.EventuallyExchanges a.1 a.2) → ∃ μ₀ > (0 : ℝ≥0), ∀ ζ > 0, ∃ ν > 0, ∀ᶠ t in atTop,
    ∀ (f : ScaledKernel κ t) {ι : Type} [Fintype ι] (x : ι → Spot (S.limit Q.L) K o θ), (∀ k i, 0 ≤ (x k).c i) → HasRules κ ζ ν l fun i p => ∃ μ ∈ Set.Icc μ₀ μ₀⁻¹,
      letI e : ℝ≥0 := Fintype.card (Option ι × Option J) * (μ * (C' * η))
      𝔤 (f.row (Q.L i).host p ((t * θ) • H.1) (Q.W U true i 0)) ⊥ ≤ ↑(μ * lengths (Q.Γ i) 0 + e) ∧ Q.HasRowsAtPoints f U x N c (s * C * (η + a * size)) size μ e i p := by
  obtain ⟨N, o, c, c0, ripe⟩ := exists_ripe_thickening d least
  refine ⟨N, o, c, c0, fun K long n => ?_⟩
  obtain ⟨R, C', far, ripe⟩ := ripe K long
  obtain ⟨N', C, big, range, lattices⟩ := Diagonal.exists_lattices d (R + n) (lag K)
  refine ⟨N', C, C' * C, by omega, by omega, fun {P} J _ _ _ {X H} large δ pδ m η pη => ?_⟩
  have pos : 0 < C * η := mul_pos (four_pos.trans_le big) pη; have cv : IsConvex H.1 := H.2
  filter_upwards [lattices J (X := X) cv large δ pδ m η pη, self_mem_nhdsWithin, nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul (6 * d) one_pos),
    nhdsWithin_le_nhds (Hall.Angles.Ordinary.small_mul m (NNReal.coe_pos.2 pos))] with θ ⟨ε, pε, lattices⟩ (pθ : 0 < θ) (small : _ < _) (thin : _ < _)
  lift θ to ℝ≥0 using pθ.le
  refine ⟨ε, pε, fun {I _ B l wide β s a} S ⟨⟨_, spans⟩, tiny, killers, steady, one, deep⟩ => (lattices S spans tiny steady one deep).imp fun U => .imp_right <| .imp_right
    fun lattices Q size quotient => ?_⟩
  obtain ⟨rows, calm⟩ := lattices Q.L (.of_forall quotient)
  obtain ⟨M, each⟩ := rows R (o + K)
  obtain ⟨𝓣, valid, ripe⟩ := ripe (I := I) (B := B) (δ := θ) (ω := (2 * d * M * ·)) cv large M.2 ((continuous_const_mul _).tendsto' _ _ (mul_zero _)) pθ (mod_cast small.le) pos 0 (by rwa [sub_zero])
  refine ⟨calm.mono fun _ k j => ((k.1 n le_add_self).1 j).1, 𝓣, valid, fun κ cell trades => (ripe κ cell trades).imp fun μ₀ => .imp_right fun ripe ζ pζ =>
    (ripe ζ pζ).imp fun ν => .imp_right (·.mono fun t ripe f ι _ x up => ?_)⟩
  have sub (j i D) : Q.W U false i D ≤ Q.W U j i D := by
    cases j; exacts [le_rfl, iSup_mono fun j => iSup₂_mono fun _ _ => Submodule.map_mono (by cases j; exacts [(Q.L i).mono ((quotient i).1.le _), le_rfl])]
  refine (ripe f (S.limit Q.L) (Q.W U) x S.g S.up (sub true)
    (fun j => .inl fun i => ⟨(killers i j).2.2, (killers i j).2.1, fun b D => ((Q.L i).lattice_kills (killers i · |>.1) j).trans (sub b i D)⟩)
    (fun j i => ⟨(killers i j).1, (cv.add (B.convex (killers i j).2.2)).congr fun _ => by simp [S.eq, add_sub]⟩) (fun j i _ _ _ m => (Q.L i).lattice_raise m)
    fun j F mem => each j F (.of_forall fun i => ?_)).imp fun O => .imp fun r => .imp_right <| .imp_right <| .imp_right fun ripe => ?_
  · obtain rfl | ⟨k, rfl⟩ := mem
    · exact ⟨convex_zero, le_rfl, smul_nonneg (by positivity) (S.up i)⟩
    exact ⟨B.convex (add_mem (B.cone.smul_mem o.cast_nonneg (S.E i).2) ((x k).base i).1), add_nonneg (smul_nonneg o.cast_nonneg (S.up i)) (up k i),
      (add_le_add le_rfl ((x k).base i).2.2).trans (add_smul ..).ge⟩
  filter_upwards [ripe, calm] with i ripe ⟨sizes, b, near, calm⟩ q aside slight
  obtain ⟨μ, least, first, E, R, v, spots, ripe, rest⟩ := ripe aside slight (a := b) (ℓ := fun j => lengths (Q.V j i)) (S.plain i).1 ((S.plain i).1.suits
    (large.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (S.eq i ▸ le_add_of_nonneg_right (S.up i)) k.1.le)⟩) (S.plain i).2 ..)
    (fun j => ⟨calm_mono_constants (calm j) le_self_add, fun n l => ((sizes n (le_add_right l)).1 j).imp_right fun k => by grw [k, mul_comm]; exact_mod_cast thin.le⟩) near
  rw [show C' * (Fintype.card (Option ι × Option J) * (μ * (C * η))) = Fintype.card (Option ι × Option J) * (μ * (C' * C * η)) by ring] at first spots ripe rest
  refine ⟨μ, least, first, E, R, v, spots, { ripe with ray := fun n l => (ripe.ray n l).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ μ.2) le_rfl) }, rest⟩
  have short := (quotient i).1.size (n + o + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; omega))
  rw [Nat.cast_add (n + o), Nat.cast_mul, Nat.cast_ofNat] at short
  exact sub_le_iff_le_add.2 (ENNReal.toReal_le_add' ((Gauge.triangle _ _ _ ⊥).trans (add_le_add short le_rfl)) (by simp) fun e => top_unique (e.ge.trans (Gauge.mono_left _ ((quotient i).1.le _))))

variable {S} {h : (convex P).Convex} {A : Native X} {c : Numbers P}

theorem IsRegular.weaken {N δ m m' η η' dom Z} (k : IsRegular (H := H) (h := h) (A := A) N δ m η dom Z) (le : m ≤ m') (more : η ≤ η') : IsRegular N δ m' η' dom Z :=
  ⟨k.toLattice, k.fair.mono le_rfl more, k.later.mono le_rfl more, fun n i => worse (k.margin n i) more, worse k.bounded le⟩

set_option maxHeartbeats 800000 in
variable (d) in
theorem eventually_stands : ∀ᶠ k : ℕ in atTop, ∀ K N : ℕ, ∃ n : ℕ, ∃ (J : ℕ) (C : ℝ≥0), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X}
    {T T' δ m η Z x x'} (dom : H.1 ∈ Deg h) (L : A.Limit) {W : (P → ℝ) → L.host.Sub} {c : Numbers P} {e y : ℝ≥0}, A.Tame T J δ m η (fun D => Z (D - k • 𝐩 h)) x → T.IsPlain →
      A.Tame T' J δ m η Z x' → (∀ D, L.Keeps (Z D)) → 0 < δ → 0 < η → c.Allow X H h y → c.N = N → IsConvex (h.1 - H.1) → 2 * d * c.δ ≤ 1 → 2 * d * c.δ * m ≤ η → m ≤ c.m → C * η ≤ c.η →
      C * η + (d + 1) * e ≤ y → (∀ ⦃D E⦄, ∀ s ∈ X.self.wideSec (E - D), W D ≤ (W E).comap (L.w s)) → (∀ D, L.hull (Z (d • 𝐩 h)) (D + (2 * d : ℝ) • h.1) ≤ W D) →
      𝔤 (W (n • h.1)) ⊥ ≤ lengths Z n + e → ∀ ⦃a⦄, Ahead (X.self.all.rich h) K a → a.1 ≤ K • h.1 →
        IsRegular c.N c.δ m (C * η) dom (corner dom 0 Z a) ∧ c.Stands L dom (C * η + (d + 1) * e) (corner dom 0 Z a) (W a) := (eventually_corner d).mono fun k main K N => by
  obtain ⟨n, -, main⟩ := main K N; obtain ⟨J, ⟨C, main⟩, far⟩ := (main.and (eventually_ge_atTop (n + 3 * d))).exists
  refine ⟨n, J, C + (d + 1) * ((d + 2) ^ J + 2), fun {P _ X H h A T T' δ m η Z x x'} dom L W c e y early plain tame keeps pδ pη allow eq cv small thin bound error _ wide sub size a ahead le => ?_⟩
  subst eq; have pos : 0 < c.δ := allow.small.trans_lt' (mul_pos (by positivity) allow.pos); have up := allow.large.nonneg.trans allow.le
  have more := mul_le_mul_left (le_self_add (a := C) (b := (d + 1) * ((d + 2) ^ J + 2))) η
  have mono : Monotone W := fun _ _ l _ m => by simpa using wide 1 (X.self.wide.one (sub_nonneg.2 l)) m
  replace main := main dom L early plain (fun _ => keeps _) pδ pη allow.large cv allow.le ahead le pos small thin
  rw [show corner dom k (fun D => Z (D - k • 𝐩 h)) a = corner dom 0 Z a from funext fun _ => congrArg Z (by module), add_sub_cancel_right, add_sub_cancel_right] at main
  have top := top_le tame L (allow.large.isBig h.2 allow.le) keeps pδ far ((spanned_mono (le_of_eq (by module))).trans (sub (n • h.1))) size
  refine ⟨main.1.weaken le_rfl more, main.1.weaken bound (more.trans error), fun _ => keeps _, fun b => wide _ (Summit.Model.Over.wideSec_mono (sub_self _).ge (wild_const b)),
    (Gauge.anti_right _ (sub _)).trans (worse main.2.1 (le_add_right more)), Numbers.under_of_wide wide fun j l => ?_⟩
  have last := (main.2.2 wide j ((le_add_right l).trans allow.far)).trans (add_le_add (mul_le_mul_right top (d + 1 : ℝ≥0∞)) le_rfl)
  refine (Gauge.mono_left _ (mono (add_le_add le_rfl (add_le_add le_rfl (smul_le_smul_of_nonneg_right (div_le_self pos.le (by simp)) up))))).trans (last.trans_eq ?_)
  push_cast; ring

theorem twice_of {μ x ℓ a : ℝ≥0} (k : μ * ℓ ≤ x * ℓ + x * a + μ * a) : μ ≤ 3 * x ∨ ℓ ≤ 2 * a := or_iff_not_imp_left.2 fun n => by
  rw [not_le, ← NNReal.coe_lt_coe] at n; rw [← NNReal.coe_le_coe] at k ⊢; push_cast at *
  nlinarith [x.coe_nonneg, a.coe_nonneg]

set_option maxHeartbeats 600000 in
theorem Numbers.Gauges.compare {f : ScaledKernel κ t} {L : A.Limit} {dom : H.1 ∈ Deg h} {p y Δ Z U} {x e : ℝ≥0} (g : c.Gauges f L dom p y Δ) (s : c.Stands L dom y (corner dom 0 Z 0) U) (t0 : 0 ≤ t)
    (le : 2 * c.θ ≤ θ) (size : 𝔤 (f.row L.host p ((t * θ) • H.1) U) ⊥ ≤ ↑(x * lengths Z 0 + x * e)) : c.μ ≤ 3 * x ∨ lengths Z 0 ≤ 2 * (e + c.C * ((4 * c.C + 2) * y + y)) := by
  have low := (s.lower g c.b.zero_le (D := (t * ((0 : ℕ) + 2 * c.θ)) • H.1) ⟨le_rfl, smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [g.small, mul_nonneg c.N.cast_nonneg g.pos.le]) t0) g.large.nonneg⟩).le s.full s.large
  have eq : corner dom 0 Z 0 (lift dom (((0 : ℕ) + 3 * d : ℝ) • 𝐩 H)) = Z (((0 : ℕ) + 3 * d : ℝ) • 𝐩 h) := congrArg Z (by simp)
  replace low := (mul_le_mul_right (show (lengths Z 0 : ℝ≥0∞) ≤ _ from ENNReal.coe_toNNReal_le_self.trans ((Gauge.mono_left _ eq.ge).trans (s.keeps _ _ le_rfl))) (c.μ : ℝ≥0∞)).trans
    (low.trans (add_le_add (len_blur.trans_le ((row_le f (A := L.host) le_rfl (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (by simpa using le) t0) g.large.nonneg) le_rfl).trans size)) le_rfl))
  rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe] at low
  exact twice_of (low.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right le_self_add _)) (mul_le_mul_right le_add_self _)))

end FormsAsCovers.Summit.Far.Slow
