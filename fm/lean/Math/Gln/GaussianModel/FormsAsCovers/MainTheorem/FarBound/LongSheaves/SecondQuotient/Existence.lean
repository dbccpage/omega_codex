import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.FactorExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Subquotient₃ (ScaledKernel Spot ContainsRowsAtPoints IsNearlyRegularOnWindow HasApproximateTest)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr Faithful)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I J : Type} [Divisors P] {d K o n : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {a D H : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t δ ρ : ℝ} {h : (convex P).Convex}

theorem sum_shift {G : Type} [AddCommGroup G] (t : G →₀ ℝ) (c : ℝ) (g : G) (χ : G → ℝ) :
    letI u := (c • t).mapDomain (· + g); ∑ a ∈ u.support, u a * χ a = c * ∑ a ∈ t.support, t a * χ (a + g) :=
  (Finsupp.linearCombination_mapDomain ℝ (v' := χ) ..).trans (map_smul ..)

section
open RamanujanBound Transport Robustness.Ranks

variable (T : PartialClassEmbedding.Test (X.self.all.axes h)) {g : Deg h} (s : ℕ)

def shifted (dom : Dom (X.self.all.rich h) ((s : ℝ) • (convex P).polar h) g) : PartialClassEmbedding.Test (X.self.all.axes h) := { T with
  t := ((cost d s)⁻¹ • T.t).mapDomain (· + g)
  bound {R _ _ _} E thick := by
    have le := (T.bound _ (thick.twist (X.self.all.rich h).toAmple g)).trans ((size_polar ..).ge.trans (size_tw (X.self.all.rich h).mem dom E))
    have pos : 0 < cost d s := cost_twist_constant_pos ..
    rw [show PartialClassEmbedding.value _ E = (cost d s)⁻¹ * PartialClassEmbedding.value T.t ((Shear.tw _ _ g).obj E) from (sum_shift ..).trans (by simp [PartialClassEmbedding.value, Axes.Large.chi]),
      abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos]
    exact le.trans_eq (congrArg _ (size_polar ..)) }

theorem dom_ray : Dom (X.self.all.rich h) ((s : ℝ) • (convex P).polar h) (s • (convex P).polar h) := by
  rw [Nat.cast_smul_eq_nsmul]; exact .refl (nsmul_mem (X.self.all.rich h).mem s)

theorem isShift (plain : T.IsPlain ∧ T.γ = (convex P).polar h) : IsShift T (shifted T s (dom_ray s).neg) (cost d s)⁻¹ s ∧ IsShift (shifted T s (dom_ray s)) T (cost d s) s :=
  ⟨⟨plain, plain, rfl, fun χ => (sum_shift ..).trans (by simp)⟩, plain, plain, rfl, fun χ => (eq_inv_mul_iff_mul_eq₀ (cost_twist_constant_pos ..).ne').1 (sum_shift T.t (cost d s)⁻¹ _ χ) |>.symm⟩

end

omit [NeZero d] in
theorem IsKoszul.along [Fintype J] [DecidableEq J] {A : Native X} {Γ} (k : IsKoszul A Γ) (s : Finset J) : IsKoszul (Double.power J A) (Double.along s <| Γ ·) := fun h up =>
  (k h up).imp fun x => .imp_right <| .imp_right fun zero a cv => nonpos_iff_eq_zero.1 <| (gap_pi (ρ := A.y) ..).trans <| Finset.sum_nonpos fun j _ => by
    split; exacts [(zero cv).le, by simp [gap, chains]]

theorem closure_hull {A : Native X} {Γ} (free : Boxes.IsFree A Γ ρ) (L : A.Limit) [Faithful L] (cv : IsConvex a) (large : IsLarge a) (c : IsConvex D) :
    (𝔤).closure (L.hull (Γ a) D) = (𝔤).closure (L.lim (Γ (a + D))) := by
  have e := Gauge.swap 𝔤 (X := L.lim (Γ (a + D))) (Y := L.hull (Γ a) D) bot_le bot_le
  rw [free.size_hull L cv large c, free.size_lim L (isConvex_add₂ cv c), ENNReal.add_left_inj ENNReal.ofReal_ne_top] at e
  apply le_antisymm <;> rw [Gauge.le_closure_iff, Gauge.closure_left]
  exacts [free.hull_le L cv c, e.trans (free.hull_le L cv c)]

theorem lattice_self {A : Native X} (L : A.Limit) {g : J → P → ℝ} (up : 0 ≤ g) (V) : L.lattice g a V V D = L.hull V (D + a) :=
  le_antisymm (iSup_le fun j => by cases j <;> exact LatticeTranslates.spanned_mono (by simpa using (by first | exact up _ | trivial))) (le_iSup_of_le none (LatticeTranslates.spanned_mono (by simp)))

theorem isDeepInProduct_hull {𝔅} (spans : B.Spans 𝔅 wide) (f : ScaledKernel κ t) {A : I → Native X} (L : ∀ i, (A i).Limit) (V : ∀ i, (A i).Sub) {b : I → P → ℝ} {E : I → B.cone}
    (deep : Tendsto E l B.deep) (up : ∀ i, 0 ≤ (E i).1) (room : ∀ i, IsConvex (b i - (E i).1)) {m : ℝ≥0} (bound : ∀ᶠ i in l, 𝔤 ((L i).hull (V i) (b i)) ⊥ ≤ m) :
    IsDeepInProduct (A := (L · |>.host)) l f fun i => (L i).hull (V i) (b i) := by
  have k i : IsHull (L i).host ((L i).hull (V i)) := by simpa only [zero_add] using isHull (L i) (V i) 0 Wild.Base.convex_zero
  refine ⟨fun i => f.full ((k i).full _), ⟨m, bound⟩, fun G => ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_⟩
  obtain ⟨⟨n, maps⟩, q, q0, many⟩ := And.intro (f.flows.wide G) (ENNReal.exists_nat_pos_mul_gt pos.ne' (show (d + 1) * (m : ℝ≥0∞) ≠ ∞ by finiteness))
  obtain ⟨θ, θ0, eq⟩ : ∃ θ > (0 : ℝ), ((2 * d + 1) * q : ℕ) * θ = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  filter_upwards [bound, deep.eventually (spans.wide n θ θ0)] with i bound each
  have gap := (k i).gap_le 𝔤 (D := b i) (n := q) (isConvex_smul (B.convex (E i).2) θ) (smul_nonneg θ0.le (up i)) (by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, eq, one_smul]; exact room i)
  exact le_trans (Gauge.mono_left _ (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (LatticeTranslates.spanned_keeps (wide_congr (D' := b i + θ • (E i).1 - b i)
    ((each _ (maps m)).mem (fun _ => spans.exact) (B.convex (E i).2) θ0.le))))) ((ENNReal.mul_le_mul_iff_right (mod_cast q0.ne') (by simp)).1 (gap.trans ((mul_le_mul_right bound _).trans many.le)))

variable (o) in
def raySpot (𝓓 : Diagonal.Deep B H l) (cv : IsConvex H) (pos : 0 ≤ H) (up : ∀ i, 0 ≤ (𝓓.E i).1) (small : δ ∈ Set.Icc 0 (o : ℝ)) (le : n ≤ K) : Spot 𝓓 K o δ where
  s := n • H
  S := (o - δ) • H + n • H
  c i := (n • 𝓓.E i).1
  slow := ⟨isConvex_nsmul cv n, isConvex_congr (isConvex_smul cv (K - n) (sub_nonneg.2 (mod_cast le)))⟩
  base i := ⟨Subtype.prop _, Set.mem_of_eq_of_mem (s := B.cone) (show _ - n • (𝓓.E i).1 = (K - n : ℝ) • (𝓓.E i).1 by module) (B.cone.smul_mem (sub_nonneg.2 (Nat.cast_le.2 le)) (𝓓.E i).2),
    (nsmul_le_nsmul_left (up i) le).trans (Nat.cast_smul_eq_nsmul ..).ge⟩
  convex := isConvex_add₂ (isConvex_smul cv _ (sub_nonneg.2 small.2)) (isConvex_nsmul cv n)
  slack := 0
  le := ⟨(add_zero _).ge, by rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]; exact smul_le_smul_of_nonneg_right (by rify at le; linarith [small.1]) pos,
    (nsmul_le_nsmul_left pos le).trans (Nat.cast_smul_eq_nsmul ..).ge⟩

variable (t n) in
def IsOnRay {𝓓 : Diagonal.Deep B H l} (x : Spot 𝓓 K o δ) : Prop := x.s = n • H ∧ x.c = (n • 𝓓.E · |>.1) ∧ t • (o + δ + n) • H ∈ x.degrees t

theorem isOnRay {𝓓 : Diagonal.Deep B H l} (cv pos up small) (le : n ≤ K) (late : X.first ≤ t • (2 * δ) • H) : IsOnRay n t (raySpot (δ := δ) o 𝓓 cv pos up small le) :=
  ⟨rfl, rfl, (add_le_add_right late _).trans_eq (by simp only [raySpot]; module), le_of_eq (by simp only [raySpot, ZeroMemClass.coe_zero]; module)⟩

def second (f : ScaledKernel κ t) {A : MatrixSequenceModule X} {p} (M : Subquotient₃.Sheet (f.AmbientQuotient A p) X h ⟨A.R⟩) (H : (convex P).Convex) (α : ℝ) (s : ℕ) (Z : A.Sub) (j : Bool) (c : Deg h) : (native f A).Sub :=
  letI R := M.row (c + s • (convex P).polar h); lattice s α f H Z h c ⊓ (cond j R.hi R.lo).comap (Submodule.mkQ _)

section
variable {H : (convex P).Convex} (S : Diagonal.Scales (I := I) J B (Subtype.val H) l) {A : I → Native X} (L : ∀ i, (A i).Limit) (Γ : ∀ i, (P → ℝ) → (A i).Sub) (ρ : I → ℝ) (a U : I → P → ℝ)

structure AreFree : Prop where
  faithful (i : I) : Faithful (L i)
  free (i : I) : Boxes.IsFree (A i) (Γ i) (ρ i)
  koszul (i : I) : IsKoszul (A i) (Γ i)
  room (i : I) : IsConvex (a i - (2 * d + 3) • (S.h i).1)
  large (i : I) : IsLarge (a i)
  origin (i : I) : IsConvex (U i)
  bound (n : ℕ) : ∃ m, ∀ᶠ i in l, ρ i * X.vol (a i + U i + n • (S.h i).1) ≤ m

variable (o) in
def lower (i : I) (D : P → ℝ) : (L i).host.Sub := (L i).hull (Γ i (S.h i)) (a i - S.h i + U i + o • (S.E i).1 - H.1 + D)

namespace AreFree
variable {S L Γ ρ a U} (k : AreFree S L Γ ρ a U) (big : IsLarge (Subtype.val H))

omit [NeZero d] in
include big in
theorem polar (i) : IsLarge (S.h i).1 := S.eq i ▸ big.imp fun _ k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (S.up i)) k.1.le)⟩

include k

theorem less (i) (n : ℕ) {s : ℝ} (p : 0 ≤ s) (r : ℕ) : IsConvex (a i - (2 * d + 3) • (S.h i).1 + U i + n • (S.h i).1 + (s • H.1 + r • (S.E i).1)) :=
  isConvex_add₂ (isConvex_add₂ (isConvex_add₂ (k.room i) (k.origin i)) (isConvex_nsmul (S.h i).2 n)) (isConvex_add₂ (isConvex_smul H.2 s p) (isConvex_nsmul (B.convex (S.E i).2) r))

include big

theorem areDeep {𝔅} (spans : B.Spans 𝔅 wide) (f : ScaledKernel κ t) : AreDeep (A := (L · |>.host)) l 1 f H (lower o S L Γ a U) (S.E · |>.1) := by
  refine ⟨fun i => isHull (L i) _ _ (isConvex_congr (k.less i (2 * d + 1) le_rfl (o + 1)) (by rw [S.eq]; module)), one_pos, fun i => ⟨(S.E i).2, S.up i⟩, fun {s} r one => ?_⟩
  obtain ⟨m, le⟩ := k.bound (⌈s⌉₊ + (o + r)); have := k.faithful
  refine isDeepInProduct_hull spans f L _ S.deep S.up (m := m.toNNReal) (fun i => isConvex_congr (k.less i (2 * d + 1) (zero_le_one.trans one) (o + r)) (by rw [S.eq]; module)) (le.mono fun i le => ?_)
  have size := (k.free i).size_hull (L i) (S.h i).2 (polar big i) (k.less i (2 * d + 2 + (⌈s⌉₊ + (o + r))) le_rfl 0)
  refine le_trans (Gauge.mono_left _ (LatticeTranslates.spanned_mono ?_)) (size.trans_le (ENNReal.ofReal_le_ofReal (le_of_eq_of_le (congrArg (ρ i * X.vol ·) (by module)) le)))
  exact (le_add_of_nonneg_right (add_nonneg (smul_nonneg (sub_nonneg.2 (Nat.le_ceil s)) big.nonneg)
    (add_nonneg (nsmul_nonneg big.nonneg (o + r + 1)) (nsmul_nonneg (S.up i) ⌈s⌉₊)))).trans_eq (by rw [S.eq]; module)

theorem closure_eq (i) (cv : IsConvex D) : (𝔤).closure ((L i).hull (Γ i (a i)) ((o : ℝ) • (S.E i).1 + D + U i)) = (𝔤).closure (lower o S L Γ a U i ((1 : ℝ) • H.1 + D)) := by
  have := k.faithful
  rw [lower, closure_hull (k.free i) (L i) (isConvex_congr (isConvex_add₂ (k.room i) (isConvex_nsmul (S.h i).2 (2 * d + 3)))) (k.large i) (isConvex_add₂ (isConvex_add₂ (isConvex_smul (B.convex (S.E i).2) o) cv) (k.origin i)),
    closure_hull (k.free i) (L i) (S.h i).2 (polar big i) (isConvex_congr (isConvex_add₂ (k.less i (2 * d + 2) le_rfl o) cv))]
  congr 3; module

theorem gap_eq (s r : ℕ) (i) : letI b := (1 + s : ℝ) • H.1 + r • (S.E i).1
    gap 𝔤 (L i).host.y (along Seeds.raise (axis X (S.h i))) (lower o S L Γ a U i b) (lower o S L Γ a U i (b + S.h i)) = 0 := by
  have := k.faithful
  rw [lower, lower, ← add_assoc _ _ (S.h i).1]
  exact (k.koszul i).gap_hull (k.free i) (L i) (S.h i).2 (polar big i) (polar big i).nonneg (isConvex_congr (k.less i (d + 1) s.cast_nonneg (o + r))) (isConvex_congr (k.less i 1 s.cast_nonneg (o + r)))

end AreFree
end

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_second (N N₀ : ℕ) {s : ℕ} (late : d + 2 ≤ s) : ∃ (N' : ℕ) (C : ℝ≥0), ∀ {P I J J' ι : Type} [Divisors P] [Nonempty P] {X : Summit.Model P d} {B : Diagonal.Base X} {𝔅 wide β F₀ t a₀}
    {κ : Diagonal.Kernel B wide β F₀} {f : ScaledKernel κ t} {H l} {S : Diagonal.Scales (I := I) J B (Subtype.val H) l} {A : I → Native X} {L : ∀ i, (A i).Limit} {Γ ρ a U}
    {W : Bool → ∀ i, (P → ℝ) → (L i).host.Sub} {K o θ} (x : ι → Spot (S.limit L) K o θ) {η : ℝ≥0}, IsSound a₀ f H → B.Spans 𝔅 wide → (∀ E ∈ B.cone, 0 ≤ E) → AreFree S L Γ ρ a U →
    (∀ i D, W true i D = (L i).hull (Γ i (a i)) (D + U i)) → a₀ ≤ o + θ → N' ≤ K → (∀ n ≤ N', ∃ j, IsOnRay n t (x j)) → 0 < η →
    ∃ m : ℝ≥0, ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ i in l, ∀ ⦃p M e R v c T T' k⦄ ⦃ζ : ℝ≥0⦄ ⦃z : J' → _⦄,
      p.RuleLiesOnSites (.range TestsBoundedBy.odd) → ContainsRowsAtPoints f p x i (W · i) M e → IsNearlyRegularOnWindow M.mod z K e R (fun _ => ζ) → HasApproximateTest M.mod T o N₀ c e v → 0 ≤ c → (∀ y, 0 ≤ (z y).1) →
      IsShift T T' k (3 * d + s + o) → letI Y := second f M H (o + θ) s (lower o S L Γ a U i ((1 : ℝ) • H.1))
        ∃ y, (native f (L i).host).Quotient T' z N δ m (C * (e + η)) (ζ + 2 * (e + η)) (Y true) (Y false) y ∧ |y - k * v| ≤ C * (1 + |k| * c) * (e + η : ℝ≥0) := by
  obtain ⟨N', C, main⟩ := exists_quotient d N N₀ s
  refine ⟨N' + s, C, fun {P I J J' ι _ _ X B 𝔅 wide β F₀ t a₀ κ f H l S A L Γ ρ a U W K o θ} x η sound spans nonneg k top high far ray pos => ?_⟩
  have deep := k.areDeep (o := o) sound.large spans f
  obtain ⟨m, size⟩ := deep.bounded sound high (s + (N + 1))
  obtain ⟨q, q0, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop m)).exists
  refine ⟨m, ((2 * d + 1) * q)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (mod_cast Nat.mul_pos (Nat.succ_pos _) q0)⟩, ?_⟩
  have covers := AreDeep.eventually_covers (𝓓 := S.limit L) (Z := W) deep sound nonneg (k.gap_eq sound.large) high late pos N' x
    (fun n i => (congrArg _ (top ..)).trans (k.closure_eq sound.large i (isConvex_nsmul (B.convex (S.E i).2) n))) ray
  filter_upwards [size, covers] with i size covers p M e R v c T T' k' ζ z on spots ripe scores c0 up shift
  obtain ⟨_, Q, rfl, small, closed⟩ := spots.saturated
  refine main (A := native f (L i).host) (covers on spots) (ripe.mono (le_add_of_nonneg_right η.2)) (fun _ _ u w thick ε le => scores u w thick ε (le_of_add_le_of_nonneg_left le η.2))
    far c0 shift small closed up (le_trans (Gauge.mono_left _ (cover_mono f (le_of_eq ?_) le_rfl)) size) q0 (many.trans (mul_le_mul_right le_add_self _))
  change t • (_ + s • (S.h i).1) + t • (N + 1) • (S.h i).1 = _; rw [S.eq]; module

end FormsAsCovers.Summit.Far.Second
