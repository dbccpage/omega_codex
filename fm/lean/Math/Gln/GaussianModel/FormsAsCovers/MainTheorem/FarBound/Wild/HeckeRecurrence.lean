import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.CuspFormRecurrence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.NearNullDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.RoundLatticeTruncation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.HeckeFiniteness

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Cusp Fibres Filter Topology NumberField Finset
open FormsAsCovers.Tests.Hecke (Good)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open Far.Prime (HasNorm IsNullUpToNormCost)
open FormsAsCovers.Infinity.Polar (large)
open Summit.Hecke (after guideOn combination isTest_congr)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {Z U u : P → ℝ} {Φ Ψ Θ : Operator P} {𝓣 : Filter (Sheaves P)} {𝒩 : Submodule ℝ (Operator P)} {a b : ℝ}

section
omit [Divisors P]

theorem hasNorm_zero : HasNorm Z 𝓣 0 0 := Eventually.of_forall fun _ _ _ t => by simpa using t.smul 0

theorem hasNorm_add (h : HasNorm Z 𝓣 Φ a) (k : HasNorm Z 𝓣 Ψ b) : HasNorm Z 𝓣 (Φ + Ψ) (a + b) :=
  (Eventually.and h k).mono fun _ h _ _ t => add_mul a b _ ▸ (h.1 t).add (h.2 t)

theorem hasNorm_smul (h : HasNorm Z 𝓣 Φ a) (r : ℝ) : HasNorm Z 𝓣 (r • Φ) (|r| * a) := Eventually.mono h fun _ h _ _ t => mul_assoc |r| a _ ▸ (h t).smul r

theorem hasNorm_after (h : HasNorm Z 𝓣 Φ a) (k : HasNorm Z 𝓣 Θ b) : HasNorm Z 𝓣 (after Θ Φ) (a * b) :=
  (Eventually.and h k).mono fun _ h _ _ t => mul_assoc a b _ ▸ h.1 (h.2 t)

theorem cost_test_bound_add : IsNullUpToNormCost Z 𝓣 𝒩 Φ a → IsNullUpToNormCost Z 𝓣 𝒩 Ψ b → IsNullUpToNormCost Z 𝓣 𝒩 (Φ + Ψ) (a + b) := fun ⟨x, p, h⟩ ⟨y, q, k⟩ =>
  ⟨x + y, add_sub_add_comm Φ Ψ x y ▸ add_mem p q, hasNorm_add h k⟩

end

theorem eventually_sub (m : u ∈ (convex P).Div) : ∀ᶠ H in large P, IsConvex (H - u) := let ⟨_, p, q⟩ := mem_span_cone.1 m
  (Infinity.Polar.eventually_above q).mono fun _ h => (h.add p).congr fun _ => by dsimp; ring

variable (d) in
def above (H : P → ℝ) (R : ℝ) : Filter (Sheaves P) := theories P d ⊓ 𝓟 {T | T.Div ≤ (convex P).Div ∧ R • T.H - H ∈ T.Nef}

theorem eventually_above (m : u ∈ (convex P).Div) : ∀ᶠ H in large P, ∀ R, ∀ᶠ T in above d H R, T.Dom R u :=
  ((eventually_sub (neg_mem m)).and (eventually_sub m)).mono fun H h R => eventually_inf_principal.2 <| eventually_theories_of_rich <|
    ((Space.eventually_nef (Y := whole P) h.1).and (Space.eventually_nef h.2)).mono fun T n k => ⟨by simpa [← add_assoc] using add_mem k.2 n.1, by simpa using add_mem k.2 n.2⟩

variable (d Z) in
def bounded : Submodule ℝ (Operator P) where
  carrier := {Φ | ∀ᶠ H in large P, ∀ R ≥ 1, ∃ a, HasNorm Z (above d H R) Φ a}
  zero_mem' := Eventually.of_forall (f := large P) fun _ _ _ => ⟨_, hasNorm_zero⟩
  add_mem' h k := (Eventually.and (f := large P) h k).mono fun _ h R l => ⟨_, hasNorm_add (h.1 R l).choose_spec (h.2 R l).choose_spec⟩
  smul_mem' r _ h := Eventually.mono (f := large P) h fun _ h R l => ⟨_, hasNorm_smul (h R l).choose_spec r⟩

theorem bounded_after (h : Φ ∈ bounded d Z) (k : Θ ∈ bounded d Z) : after Θ Φ ∈ bounded d Z :=
  (Eventually.and (f := large P) h k).mono fun _ h R l => ⟨_, hasNorm_after (h.1 R l).choose_spec (h.2 R l).choose_spec⟩

variable (d) in
theorem bounded_poly (ζ : Tests.Poly P) : ∀ᶠ H in large P, ∀ R ≥ 1, ∃ E, ∀ᶠ T in above d H R, T.NormLE (MvPolynomial.aeval T.log ζ) E := by
  induction ζ using MvPolynomial.induction_on with
  | C c => exact .of_forall fun _ _ _ => ⟨_, .of_forall fun _ => by rw [MvPolynomial.aeval_C]; exact normLE_const c⟩
  | add _ _ a b => exact (a.and b).mono fun _ h R l => ⟨_, ((h.1 R l).choose_spec.and (h.2 R l).choose_spec).mono fun _ h => by rw [map_add]; exact h.1.add h.2⟩
  | mul_X _ u a =>
    obtain ⟨n, p⟩ := price_exists_degreeNormBound_eq_pow (Cox.const d 0)
    filter_upwards [a, eventually_imp_distrib_left.2 (eventually_above (d := d) (u := u))] with H a dom R l
    refine ⟨(a R l).choose * (2 * R) ^ n, ?_⟩
    filter_upwards [(a R l).choose_spec, eventually_imp_distrib_left.2 (dom · R), mem_inf_of_left eventually_true, mem_inf_of_right (mem_principal_self _)] with T a dom t k
    rw [map_mul, MvPolynomial.aeval_X]
    refine a.mul ?_
    by_cases m : u ∈ T.Div
    · exact p T (by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := t; rfl) _ ▸ (normLE_todd_log l (dom (k.1 m))).2
    · simpa [log, shift, m] using (normLE_const (T := T) 0).mono (b := (2 * R) ^ n) (by rw [abs_zero]; positivity)

theorem bounded_class {Ω} (node : IsNode Ω Z) : Summit.Hecke.IsClass d Z Φ → Φ ∈ bounded d Z := fun ⟨c, gives⟩ =>
  Eventually.mono (f := large P) (eventually_all.2 fun x => bounded_poly d (c.ζ x)) fun H h R l => by
    choose E h using (h · R l)
    obtain ⟨B, p, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 (eventually_ge_atTop <| E ·))).exists
    refine ⟨B * (2 ^ Cox.const d 0) ^ 2, ?_⟩
    filter_upwards [eventually_all.2 h, mem_inf_of_left (eventually_true.and (gives.and (eventually_theories_of_rich (c.isTest node))))] with T h ⟨t, g, k⟩ a χ test
    have e : T.C = Cox.const d 0 := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := t; rfl
    exact (k p (fun x => (h x).mono (le x)) test (g test)).of_le (by simp [show T.cost 1 = (2 * 1) ^ T.C from rfl, e, mul_right_comm])

variable (d Z 𝒩) in
def closure : Submodule ℝ (Operator P) where
  carrier := {Φ | ∀ᶠ H in large P, ∀ R ≥ 1, ∀ ε > 0, IsNullUpToNormCost Z (above d H R) 𝒩 Φ ε}
  zero_mem' := Eventually.of_forall (f := large P) fun _ _ _ _ p => .mono ⟨0, by simp, hasNorm_zero⟩ p.le
  add_mem' h k := (Eventually.and (f := large P) h k).mono fun _ h R l ε p => add_halves ε ▸ cost_test_bound_add (h.1 R l _ (half_pos p)) (h.2 R l _ (half_pos p))
  smul_mem' r Φ h := Eventually.mono (f := large P) h fun _ h R l _ p => let ⟨η, p, lt⟩ := exists_pos_mul_lt p |r|; let ⟨Ψ, m, k⟩ := h R l η p
    .mono ⟨_, smul_sub r Φ Ψ ▸ 𝒩.smul_mem r m, hasNorm_smul k r⟩ lt.le

theorem areNull : Prime.AreNull Z (closure d Z 𝒩) d := fun Φ Ψ h => Eventually.of_forall (f := large P) fun _ _ _ _ p => ⟨Φ - Ψ, by simp,
  (h.filter_mono inf_le_left).mono fun _ h _ _ t => isTest_congr (Summit.Hecke.isTest_zero (mul_nonneg p.le t.2)) fun M m => sub_eq_zero.2 (h t M m)⟩

theorem closure_after (h : Φ ∈ closure d Z 𝒩) (k : Θ ∈ bounded d Z) (maps : 𝒩 ≤ 𝒩.comap (after Θ)) : after Θ Φ ∈ closure d Z 𝒩 :=
  (Eventually.and (f := large P) h k).mono fun _ h R l _ p => let ⟨a, k⟩ := h.2 R l; let ⟨η, p, lt⟩ := exists_pos_mul_lt p a; let ⟨_, m, n⟩ := h.1 R l η p
    .mono ⟨_, maps m, hasNorm_after n k⟩ (mul_comm a η ▸ lt.le)

theorem cost_test_bound_of_closure : IsNullUpToNormCost Z 𝓣 (closure d Z 𝒩) Φ a → ∀ᶠ H in large P, ∀ R ≥ 1, ∀ ε > 0, IsNullUpToNormCost Z (𝓣 ⊓ above d H R) 𝒩 Φ (ε + a) := fun ⟨Ψ, m, k⟩ =>
  Eventually.mono (f := large P) m fun _ h R l ε p => let ⟨Θ, m, h⟩ := h R l ε p
    ⟨Θ + Ψ, by rwa [sub_add_eq_sub_sub_swap], hasNorm_add (mem_inf_of_right h) (mem_inf_of_left k)⟩

variable (d Z U Φ) in
structure VanishesForLargeExcess : Prop where
  bounded : Φ ∈ bounded d Z
  zero : ∀ᶠ r : ℝ in atTop, ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → T.LiesOn (U - r • Z) M → Φ T χ M = 0

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {G : Good n N} {f : Lattices n N → ℝ} {σ : ℝ}

theorem bounded_word {w : List ((P → Pair n) × (Lattices n N → ℝ))} (h : Prime.IsWord Z w) : Prime.word Z w ∈ bounded d Z := by
  induction w with
  | nil => exact Eventually.of_forall (f := large P) fun _ _ _ => ⟨1, Eventually.of_forall fun _ _ _ t => by rwa [one_mul]⟩
  | cons x w i =>
    obtain ⟨⟨s, _, short⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨H, c, e, a, k⟩ := Boundary.exists_bounded d s short
    refine bounded_after (Φ := fun T => test x.1 T x.2 Z) ((eventually_above (d := d) (Space.mem_div c)).mono fun _ dom R l => ⟨a * R ^ e, ?_⟩) (i h)
    filter_upwards [dom R, Eventually.filter_mono inf_le_left k] with T dom k b χ t
    exact let ⟨_, t, e⟩ := k R l dom.2 t; isTest_congr (by rwa [mul_assoc]) fun M m => e M m m

set_option quotPrecheck false
local notation "𝐒" => special pr G.v

variable (d pr G) in
def vanishingSubmodule (F : Finset (Option ℝ)) : Submodule ℝ (Operator P) := .span ℝ {Φ | ∃ x ∈ F, VanishesForLargeExcess d 𝐒 (up (guideOn pr G x)) Φ}

variable (d pr G) in
def fading : Submodule ℝ (Operator P) := ⨆ F, closure d 𝐒 (vanishingSubmodule d pr G F)

omit [NeZero N] in
theorem mem_fading : Φ ∈ fading d pr G ↔ ∃ F, Φ ∈ closure d 𝐒 (vanishingSubmodule d pr G F) := Submodule.mem_iSup_of_directed _ <| Monotone.directed_le fun _ _ l _ h =>
  Eventually.mono (f := large P) h fun _ h R o ε p => (h R o ε p).imp fun _ => .imp_left (Submodule.span_mono (fun _ => .imp fun _ => .imp_left (l ·)) ·)

omit [NeZero N] in
theorem areNull_fading : Prime.AreNull 𝐒 (fading d pr G) d := fun _ _ z => mem_fading.2 ⟨∅, areNull z⟩

omit [NeZero N] in
theorem vanishingSubmodule_congr {pr' : P → Pair n} (e : ∀ p, (pr p).det = (pr' p).det) : 𝐒 = special pr' G.v ∧ fading d pr G = fading d pr' G := by
  have s : sharp pr = sharp pr' := Set.ext fun p => by
    simp only [Set.mem_ofPred, ← Graph.z_eq_of_fieldAnomaly (pr p).first, ← Graph.z_eq_of_fieldAnomaly (pr' p).first, e]
  have a : 𝐒 = special pr' G.v := by unfold special leg leg'; simp only [e]
  have b x : up (guideOn pr G x) = up (guideOn pr' G x) := by unfold guideOn; rw [s]; simp only [e]
  simp only [fading, vanishingSubmodule, a, b, and_self]

variable [IsGauss (Fld n)] (h : IsFamily pr) (rank : 2 ≤ frank n)
include h rank

omit h rank [IsGauss (Fld n)] [NeZero N] in
theorem vanishingSubmodule_after (m : Φ ∈ fading d pr G) (k : Θ ∈ bounded d 𝐒) (l : IsLocal 𝐒 d Θ) : after Θ Φ ∈ fading d pr G :=
  mem_fading.2 <| (mem_fading.1 m).imp fun _ m => closure_after m k <| Submodule.span_le.2 fun _ ⟨x, i, h⟩ => Submodule.subset_span
    ⟨x, i, bounded_after h.1 k, h.2.mono fun _ h => (h.and l.bound).mono fun _ h _ _ t => h.1 (h.2.choose_spec t)⟩

open scoped Matrix.Norms.Operator in
theorem combination_mem (w : IsShort f σ) : combination pr G f ∈ fading d pr G := by
  classical
  have s := isSpecial h rank G.not_mem
  obtain ⟨H₀, cv, norm⟩ := Fibres.exists_norm N h rank
  obtain ⟨e, q, E, norm⟩ := norm d
  obtain ⟨C, b⟩ := w.1.bound (e * 2)
  choose D le using fun j => exists_bound_hecke (n := n) j e G.not_mem
  refine mem_fading.2 ⟨univ.image (Option.map fun j : Fin (frank n + 1) => σ + j.1 * Real.log G.v.asIdeal.absNorm),
    Eventually.mono (f := large P) (eventually_above (d := d) (Space.mem_div cv)) fun H dom R l ε p => ?_⟩
  have lim : Continuous fun x : ℝ => ∑ j ∈ range (frank n + 1), |G.coeff j| * (E * R ^ q * (D j * √(C * x))) := by fun_prop
  obtain ⟨η, pos, small⟩ := ((lim.tendsto' 0 0 (by simp)).eventually_le_const p).exists_gt
  refine .mono ⟨combination pr G f - combination pr G (trim f η), ?_, ?_⟩ small
  · rw [sub_sub_cancel]
    exact Submodule.span_mono (by rintro _ ⟨x, k⟩; exact ⟨_, mem_image_of_mem _ (mem_univ x), bounded_class s.1 k.1, k.2⟩)
      (Summit.Hecke.combination_mem_fin (d := d) G h rank w pos)
  simp only [combination, ← sum_sub_distrib, ← smul_sub, sum_range]
  refine sum_hom_rel (r := HasNorm 𝐒 (above d H R)) hasNorm_zero fun j _ _ => hasNorm_add (hasNorm_smul ?_ _)
  have v := Summit.Hecke.isSmall_trim G w pos j
  have rest : IsShort (hecke G.v j (f - trim f η)) _ := ⟨IsWeight.hecke j G.not_mem ⟨fun g => (w.1.lipschitz g).comp
    (LocallyLipschitz.id.sub (LocallyLipschitz.id.sub ((LocallyLipschitz.id.const_min _).const_max _))), fun d => ⟨_, (w.1.bound (d * 2)).choose_spec.sub_trim pos⟩⟩,
      Good.spot_hecke G.not_mem fun o => w.2 fun z => o (by simp [trim, z, pos.le])⟩
  filter_upwards [dom R, mem_inf_of_left ((s.linear (d := d) ⟨w.1.hecke j G.not_mem, Good.spot_hecke G.not_mem w.2⟩ ⟨v.1, v.2⟩ 1 (-1)).and
    (norm (ρ := id) (fun _ => id) s rest (le j _ _ (b.sub_trim pos))))] with T dom k a χ t
  exact isTest_congr (k.2 R l dom.2 t) fun M m => by simpa [← sub_eq_add_neg, ← hecke_sub G.not_mem] using (k.1 t M m).symm

theorem ladder_mem {φ f g} (tame : IsTame N φ) (l : Summit.Hecke.IsLadder G φ σ f g) (j : ℤ) :
    (∑ e ∈ g.support, g.coeff e • fun T => test pr T (f (j + e)) 𝐒) ∈ fading d pr G :=
  l.mem (d := d) h rank tame (fun _ _ => combination_mem h rank) (fun Φ z => sub_zero Φ ▸ areNull_fading (Ψ := 0) z) j

theorem recurs {φ α ρ} {g : Polynomial ℝ} (tame : IsTame N φ) (satake : RamanujanBound.Statement.HasSatake G.v φ α) (cut : IsCutoff 0 ρ)
    (dvd : ∏ i, (.X - .C (α i)) ∣ g.map Complex.ofRealHom) (s) : Prime.SatisfiesHeckeRecurrence₂ 𝐒 (fading d pr G) N φ ρ pr g (Real.log G.v.asIdeal.absNorm) s := fun j w k => by
  have c := cut.cutoffAt (n := n) s
  have := vanishingSubmodule_after (ladder_mem (d := d) (σ := -s) (g := g) (f := fun j => weightOf N φ (cutoffAt n ρ (s + j * Real.log G.v.asIdeal.absNorm))) h rank tame
    ⟨(frank n - 1) / 2, fun u => cutoffAt n ρ s (-u), α, satake, Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp (c.1.comp LocallyLipschitz.id.neg),
      fun u o => by simpa [Real.dist_eq, ← neg_add', -neg_add_rev] using c.2 (Complex.ofReal_ne_zero.1 o),
      fun j => congrArg (weight N φ) (funext fun u => by simp only [cutoffAt]; push_cast; ring_nf), by simpa⟩ j) (bounded_word k) k.isLocal
  simpa only [map_sum, map_smul, Int.cast_add, Int.cast_natCast] using! this

end FormsAsCovers.Summit.Far.Wild
