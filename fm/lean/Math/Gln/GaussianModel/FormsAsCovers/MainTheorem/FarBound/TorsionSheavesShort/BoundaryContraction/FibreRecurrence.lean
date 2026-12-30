import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundaryContraction.LargePolarisationBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.BoundaryDecomposition

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Summit.Fibres Filter NumberField
open FormsAsCovers.Boundary.Good (IsRapid InTube Norms)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant majorant_pos units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Tube (view)

variable {P : Type} [Divisors P] {π : P → P} {Z H C u : P → ℝ} {d : ℕ} [NeZero d] {R a a' δ : ℝ} {Θ Ψ : Operator P}

variable (π u) in
def contracting : PointedCone ℝ (P → ℝ) where
  carrier := {Φ | Contracts π Φ u}
  zero_mem' := ⟨Divisors.unit_mem (zero_mem _), le_rfl, rfl, fun _ _ => rfl⟩
  add_mem' a b := ⟨Divisors.add_mem a.convex b.convex, add_nonneg a.nonneg b.nonneg, congrArg₂ (· + ·) a.flat b.flat, fun p q => by simp [a.apart p q, b.apart p q]⟩
  smul_mem' c _ a := ⟨Divisors.smul_mem c.2 a.convex, smul_nonneg c.2 a.nonneg, congrArg (c.1 • ·) a.flat, fun p q => mul_eq_zero_of_right c.1 (a.apart p q)⟩

theorem exists_contracting (pulls : Exact.Pulls π) (idem : ∀ p, π (π p) = π p) {S : Set P} {W : Set S} {x : S → ℝ} (div : x ∈ (space S).Div) (concavity : IsConvex (-C)) (pos : 0 < δ)
    (h : ∀ p ∈ W, (∃ m, x ⟨π p, m⟩ = x p) ∧ (0 < C (π p) → x p = 0)) :
    ∃ Φ ∈ contracting π ((C - δ • majorant) ∘ π), ∃ y, (space S).Dominates (on S Φ) y ∧ W.EqOn x y := by
  obtain ⟨_, ⟨A, cA, rfl⟩, B, cB, e⟩ := mem_span_cone.1 div
  obtain ⟨M, M0, a, b⟩ : ∃ M ≥ 0, (∀ p, |A p| ≤ M * majorant p) ∧ ∀ p, |B p| ≤ M * majorant p := by
    have late {A : P → ℝ} (c : IsConvex A) : ∀ᶠ M in atTop, ∀ p, |A p| ≤ M * majorant p :=
      let ⟨M, l⟩ := Divisors.exists_le c; (eventually_ge_atTop M).mono fun _ k p => (l p).trans (mul_le_mul_of_nonneg_right k (majorant_pos p).le)
    exact ((eventually_ge_atTop 0).and ((late cA).and (late cB))).exists
  obtain ⟨t, t0, eq⟩ : ∃ t ≥ 0, t * δ = 2 * M := ⟨2 * M / δ, by positivity, div_mul_cancel₀ _ pos.ne'⟩
  let F (A : P → ℝ) := ((A + M • majorant + t • -C) ⊔ 0 : P → ℝ) ∘ π
  have value (A p) : F A p = max (A (π p) + M * majorant (π p) + t * -C (π p)) 0 := rfl
  have mem {A} (c : IsConvex A) (l : ∀ p, |A p| ≤ M * majorant p) : F A ∈ contracting π ((C - δ • majorant) ∘ π) :=
    ⟨pulls (Divisors.sup_mem (Divisors.add_mem (Divisors.add_mem c (Divisors.smul_mem M0 Divisors.majorant_mem)) (Divisors.smul_mem t0 concavity)) (Divisors.unit_mem (zero_mem _))),
      fun _ => le_max_right .., funext fun p => by simp only [Function.comp_apply, value, idem], fun p (q : 0 < C (π p) - δ * majorant (π p)) => (value A p).trans <| max_eq_right <| by
        linarith [le_of_abs_le (l (π p)), mul_nonneg t0 q.le, congrArg (· * majorant (π p)) eq]⟩
  refine ⟨_, add_mem (mem cB b) (mem cA a), on S (F B - F A), ⟨⟨_, (add_mem (mem cB b) (mem cB b)).convex, funext fun p => add_add_sub_cancel (F B p) ..⟩,
    _, (add_mem (mem cA a) (mem cA a)).convex, funext fun p => add_sub_sub_cancel (F B p) ..⟩, fun p m => ?_⟩
  obtain ⟨⟨i, same⟩, zero⟩ := h p m
  replace e : A (π p) + x p = B (π p) := same ▸ congrFun e ⟨_, i⟩
  change _ = F B p - F A p
  rw [value, value]
  obtain l | l := le_or_gt (C (π p)) 0
  · have := mul_nonneg t0 (neg_nonneg.2 l)
    rw [max_eq_left (by linarith [neg_le_of_abs_le (b (π p))]), max_eq_left (by linarith [neg_le_of_abs_le (a (π p))])]; linarith
  · rw [← e, zero l, add_zero, sub_self]

variable (π Z H d R) in
def Shrunk (D : {p // 0 < Z p} → ℝ) (Θ : Operator P) (a : ℝ) : Prop := ∀ ⦃C : P → ℝ⦄, IsConvex (-C) → (∀ p : {p // 0 < Z p}, 0 < C (π p) → 0 < D p) → ∀ δ > (0 : ℝ),
  ∃ Φ ∈ contracting π ((C - δ • majorant) ∘ π), ∀ᶠ T in theories P d, R • T.H - (H + Φ) ∈ T.Nef → ∀ ⦃c χ⦄, T.IsTest (T.LiesOn Z) c χ → T.IsTest (T.LiesOn Z) (a * c) (Θ T χ)

namespace Shrunk

variable {D D' : {p // 0 < Z p} → ℝ}

theorem zero : Shrunk π Z H d R D 0 0 := fun _ _ _ _ _ => ⟨0, zero_mem _, .of_forall fun _ _ _ _ _ => ⟨fun _ => by simp, by simp, by simp⟩⟩

theorem mono (h : Shrunk π Z H d R D Θ a) (l : ∀ p, 0 < D' p → 0 < D p) (le : a ≤ a') : Shrunk π Z H d R D' Θ a' := fun _ concavity inside δ pos =>
  (h concavity (fun p q => l p (inside p q)) δ pos).imp fun _ k => ⟨k.1, k.2.mono fun _ h nef _ _ t => (h nef t).of_le (mul_le_mul_of_nonneg_right le t.2)⟩

theorem smul (h : Shrunk π Z H d R D Θ a) (r : ℝ) : Shrunk π Z H d R D (r • Θ) (|r| * a) := fun _ concavity inside δ pos =>
  (h concavity inside δ pos).imp fun _ k => ⟨k.1, k.2.mono fun _ h nef _ _ t => mul_assoc |r| .. ▸ (h nef t).smul r⟩

theorem add (h : Shrunk π Z H d R D Θ a) (k : Shrunk π Z H d R D Ψ a') : Shrunk π Z H d R D (Θ + Ψ) (a + a') := fun _ concavity inside δ pos => by
  obtain ⟨⟨Φ, m, h⟩, Φ', m', k⟩ := And.intro (h concavity inside δ pos) (k concavity inside δ pos)
  refine ⟨_, add_mem m m', ?_⟩
  filter_upwards [h, k, eventually_theories_of_rich (eventually_nef (Y := whole P) m.convex), eventually_theories_of_rich (eventually_nef (Y := whole P) m'.convex)] with T h k x y nef c χ t
  rw [add_mul]
  exact (h (by convert add_mem nef y using 1; abel) t).add (k (by convert add_mem nef x using 1; abel) t)

end Shrunk

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]

theorem sides_congr {S : Set P} {c τ} (K : Charts (n := n) S c τ N) {h} {p q : S} (same : c q = c p) (pos : 0 < (K.patch h).e p) (m : K.point h p ∈ K.core h) :
    K.point h q = K.point h p ∧ ∀ i, (K.patch h).sides i q = (K.patch h).sides i p := by
  obtain ⟨g, e, l⟩ := m
  have is := K.isChart h
  obtain ⟨s, a, d⟩ := same_tube (x := Global.move h.1 ((K.patch h).label p)) e.symm (is.stays pos) (is.accurate pos)
  have long := (sub_pos.1 (pos.trans_le (is.le pos))).trans_eq d.symm
  obtain ⟨x, y⟩ := is.core l s a long
  obtain ⟨x', y'⟩ := is.core (p := q) l (by rwa [same]) (by rwa [same]) (by rwa [same])
  replace y : (K.patch h).e q = (K.patch h).e p := by rw [y, y', same]
  replace x : Global.move h.1 ((K.patch h).label q) = Global.move h.1 ((K.patch h).label p) := by rw [Global.move, Global.move, x, x']
  refine ⟨congrArg (Global.span N) x, ?_⟩
  rintro (i | i)
  exacts [(is.a (pos.trans_eq y.symm) i).trans (by rw [x, y, same]; exact (is.a pos i).symm), (is.b (pos.trans_eq y.symm) i).trans (by rw [x, y, same]; exact (is.b pos i).symm)]

variable [NeZero n] {pr : P → Graph.Pair n} {b : ℝ} {f : ℤ → Lattices n N → ℝ}

theorem reweighted_congr {S : Set P} {c τ} (K : Charts (n := n) S c τ N) {g} (s : g ∈ K.atlas.smooth) (l i) {p q : S} (same : c q = c p) : K.net.reweighted g l i q = K.net.reweighted g l i p := by
  have key {p q : S} (same : c q = c p) (ne : K.net.reweighted g l i p ≠ 0) : K.net.reweighted g l i q = K.net.reweighted g l i p := by
    simp only [K.net.reweighted_eq s] at ne ⊢
    obtain ⟨x, y⟩ := sides_congr K same (Patch.pos_of_sides _ (right_ne_zero_of_mul ne)) (K.net.part_core l g (left_ne_zero_of_mul ne))
    exact congrArg₂ (fun z t => (K.net.part l * g) z * t) x (y i)
  by_contra no
  exact no ((not_not.1 fun ne => no (key same.symm ne).symm).trans (not_not.1 fun ne => no (key same ne)).symm)

variable (h : IsSpecial Z N pr) (pulls : Exact.Pulls π) (idem : ∀ p, π (π p) = π p) (keeps : ∀ p, pr (π p) = pr p ∧ Z (π p) = Z p) (hb : 1 < b) (rapid : IsRapid b f)
  (short : ∀ j, ∃ σ, IsShort (f j) σ)
include h pulls idem keeps hb rapid short

variable (d) in
set_option maxHeartbeats 400000 in
theorem exists_shrunk : ∃ H, IsConvex H ∧ ∃ a ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), ∀ k : ℕ, ∃ C ≥ 0, ∀ j (J : ℕ) D,
    (∀ p : {p // 0 < Z p}, InTube (view (pr p).chain 1) (b ^ j / b ^ J) (b ^ (-j) / b ^ J) → D p ≤ 0) →
      Shrunk π Z H d R D (fun T => Fibres.test pr T (f j) Z) (C * a ^ j.natAbs / (b ^ J) ^ k) := by
  set K := h.charts
  obtain ⟨H', m, bounded⟩ := K.net_bounded
  obtain ⟨H, cH, eH⟩ := bounded.convex
  obtain ⟨e, E, hE, bound⟩ := K.net.exists_shrink bounded (Infinity.True.Finite.const d 0)
  obtain ⟨a', ha', C', hC', decays⟩ := rapid.decays K hb e
  obtain ⟨a, ha, rapid⟩ := rapid
  refine ⟨H, cH, a * a', one_le_mul_of_one_le_of_one_le ha ha', fun R one k => ?_⟩
  obtain ⟨M, hM, rapid⟩ := rapid (2 * k)
  have := NeZero.pos n
  refine ⟨E * (2 * R) ^ e * M * n ^ k * C', by positivity, fun j J D misses C concavity inside δ δ0 => ?_⟩
  obtain ⟨σ, w⟩ := short j
  have x := w.rapid K
  obtain ⟨g, smooth, l, zero, main⟩ := bound (ε := M * a ^ j.natAbs * (n / b ^ J) ^ k) (h.fibre.admits K σ).choose_spec h.fibre.convexOn x (by positivity) (decays j) (by positivity)
  have far (i) (p : sharp pr) (pos : 0 < Z p) (part : 0 < C (π p)) (q : 0 < (K.patch i).e p) : g (K.atlas.point i p) = 0 := zero _ <| by
    by_cases ne : f j (K.atlas.point i p) = 0
    · rw [ne, abs_zero]; positivity
    obtain ⟨x, -, e, r, hr, round, le⟩ := rapid j _ ne
    have high : b ^ J ≤ n * r := le_of_not_gt fun l => (inside ⟨p, pos⟩ part).not_ge (misses ⟨p, pos⟩ (zpow_neg b j ▸
      round.inTube (same_tube e.symm ((K.isChart i).stays q) ((K.isChart i).accurate q)).1 (zpow_pos (by positivity) j) (pow_pos (by positivity) J) l))
    grw [mul_pow, ← le, high]
    exact le_of_eq (by rw [div_mul_cancel_left₀ (by positivity), inv_pow]; field_simp; ring)
  choose Φ mem y dom eq using fun z : Fin l × _ => exists_contracting pulls idem (W := {p : sharp pr | 0 < Z p}) (x := K.net.reweighted g z.1 z.2) (Patch.weigh_sides _ _ _) concavity δ0 fun p pos =>
    ⟨⟨h.1.mem _ (pos.out.trans_eq (keeps p).2.symm), reweighted_congr K smooth _ _ (congrArg (·.chain) (keeps p).1)⟩, fun part => (K.net.reweighted_eq smooth ..).trans <|
      mul_eq_zero.2 <| or_iff_not_imp_right.2 fun ne => mul_eq_zero_of_right _ (far _ p pos part (Patch.pos_of_sides _ ne))⟩
  have sum (s : Finset _) : ∑ z ∈ s, Φ z ∈ contracting π ((C - δ • majorant) ∘ π) := sum_mem fun z _ => mem z
  obtain ⟨t, t0, main⟩ := main (2 * R) (by linarith) (on _ (∑ z, Φ z)) ⟨_, (sum _).convex, rfl⟩ fun c lt i =>
    ⟨_, (dom (⟨c, lt⟩, i)).mono (by rw [← map_sub, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]; exact ⟨_, (sum _).convex, rfl⟩), fun p q => eq (⟨c, lt⟩, i) q⟩
  have all := PointedCone.smul_mem _ t0 (sum .univ)
  refine ⟨_, all, (h.1.exists_inner ((eventually_inner_of_rich main).and (h.inner_test x.1 x.2)) (Divisors.add_mem cH all.convex)).mono fun T inner nef c χ test => ?_⟩
  obtain ⟨I, rfl, nef, main, eq⟩ := inner R (by positivity) nef
  refine I.isTest_iff.1 ?_
  rw [show Fibres.test pr I.S (f j) Z χ ∘ I.ι = _ from funext (eq test)]
  exact (main I.const (eH ▸ nef) (I.isTest_iff.2 test)).of_le (le_of_eq (by simp only [div_pow]; ring))

open Summit.Boundary (base base_convex base_congr recurrence)

variable [Graph.IsGauss (Fld n)] (fam : IsFamily pr) {g : Polynomial ℝ}

variable (π Z H d R f g) in
def shrunkNorms : Norms {p // 0 < Z p} (Operator P) where
  le D Θ a := ∃ V ∈ base pr, ∃ Ψ ∈ Submodule.span ℝ (.range (recurrence Z pr f g)), Shrunk π Z H d R (fun p => D p - V p) (Θ - Ψ) a
  mono := fun ⟨V, m, Ψ, s, c⟩ l le => ⟨V, m, Ψ, s, c.mono (fun p q => q.trans_le (sub_le_sub_right (l p) _)) le⟩
  pos := fun ⟨V, m, Ψ, s, c⟩ => ⟨V, m, Ψ, s, c.mono (fun p q => sub_pos.2 ((lt_max_iff.1 (sub_pos.1 q)).resolve_right ((base_convex fam m).2 p).not_gt)) le_rfl⟩
  add {_ Θ Θ' _ _} := fun ⟨V, m, Ψ, s, c⟩ ⟨V', m', Ψ', s', c'⟩ => ⟨_, add_mem m m', _, add_mem s s', add_sub_add_comm Θ Θ' Ψ Ψ' ▸
    (c.mono (fun p q => q.trans_le (sub_le_sub_left (le_add_of_nonneg_right ((base_convex fam m').2 p)) _)) le_rfl).add
      (c'.mono (fun p q => q.trans_le (sub_le_sub_left (le_add_of_nonneg_left ((base_convex fam m).2 p)) _)) le_rfl)⟩
  smul {_ Θ _} r := fun ⟨V, m, Ψ, s, c⟩ => ⟨V, m, _, Submodule.smul_mem _ r s, smul_sub r Θ Ψ ▸ c.smul r⟩

include fam in
variable (d) in
set_option maxHeartbeats 400000 in
theorem exists_shrunk_parts (fin : ∀ p, 0 < Z p → (pr p).chain.mirror.z = 0) (ne : g ≠ 0) : ∃ H : P → ℝ, IsConvex H ∧ ∀ R ≥ (1 : ℝ), ∀ φ j, ∀ ε > (0 : ℝ), ∃ E : Fin 3 → P → ℝ,
    (∀ p, |(view (pr p).chain 1).val φ| ≤ ∑ i, E i p + ε * majorant p) ∧ ∀ i, E i ∈ (whole P).Div ∧ ∃ V ∈ base pr, ∃ Ψ ∈ Submodule.span ℝ (.range (recurrence Z pr f g)),
      Shrunk π Z H d R (fun p => E i (π p) - V p) ((fun T => Fibres.test pr T (f j) Z) - Ψ) ε := by
  obtain ⟨H, cH, a, ha, decays⟩ := exists_shrunk d h pulls idem keeps hb rapid short
  refine ⟨H, cH, fun R one φ j ε pε => ?_⟩
  have U : FormsAsCovers.Boundary.HasUnits fun p => view (pr p).chain 1 := ⟨(h.charts.units.smul _).unit, (h.charts.units.smul _).bound⟩
  have v := Summit.Boundary.isBase fam fun p q => ⟨h.1.mem p q, fin p q⟩
  have pos : 0 < b := by positivity
  have grows := tendsto_pow_atTop_atTop_of_one_lt hb
  have unit : (fun p => (view (pr p).chain 1).val φ) ∈ units P := U.1 _
  obtain ⟨K, split⟩ := FormsAsCovers.Boundary.Good.exists_split (f := Subtype.val) (h := fun p => |(view (pr p).chain 1).val φ|) U v
    ⟨_, (IsConvex.max (Divisors.unit_mem unit) (Divisors.unit_mem (neg_mem unit))).dominates⟩ (FormsAsCovers.Boundary.Good.onBoundary_units {φ} (zero_mem _) (by simp)) 5
  let ν := shrunkNorms π Z H d R f fam g
  obtain ⟨A, hA, spreads⟩ := ν.exists_growth ne
  obtain ⟨l, small⟩ := FormsAsCovers.Boundary.Good.exists_absorb hb (A := A ^ 4 * a ^ 4) (by positivity) 1
  obtain ⟨C, hC, sees⟩ := decays R one (l + 1)
  obtain ⟨J, ⟨E, split, dom⟩, far, small, lε⟩ := ((grows.eventually (split 1)).and <| (eventually_ge_atTop (g.natDegree + j.natAbs)).and <| (small C).and <|
    grows.inv_tendsto_atTop.eventually_le_const pε).exists
  rw [pow_one] at small split
  refine ⟨E, fun p => (sub_le_iff_le_add.1 (split.le p)).trans (add_le_add_right (mul_le_mul_of_nonneg_right lε (majorant_pos p).le) _), fun i =>
    ⟨(FormsAsCovers.Boundary.Good.dominates (f := id) (fun _ => id) (dom i).2.choose_spec.2).div, ?_⟩⟩
  have quot (i : ℤ) : b ^ i / b ^ J = b ^ (i - J) := by rw [zpow_sub₀ pos.ne', zpow_natCast]
  have long {i : ℤ} (l : 2 * J ≤ i) : b ^ J ≤ b ^ i / b ^ J := by rw [quot, ← zpow_natCast]; exact zpow_le_zpow_right₀ hb.le (by omega)
  have range {i : ℤ} (l : i.natAbs ≤ 4 * J) : b ^ i / b ^ J ∈ Set.Icc ((b ^ J) ^ 5)⁻¹ ((b ^ J) ^ 5) := by
    rw [quot, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    constructor <;> exact zpow_le_zpow_right₀ hb.le (by omega)
  obtain ⟨s, abs, misses⟩ : ∃ s : ℤ, s.natAbs = 3 * J ∧ ∀ t ∈ Set.Icc s (s + g.natDegree), ∃ V ∈ Summit.Boundary.under Z pr,
      ∀ p : {p // 0 < Z p}, InTube (view (pr p).chain 1) (b ^ t / b ^ J) (b ^ (-t) / b ^ J) → E i p ≤ V p := by
    fin_cases i
    · exact ⟨3 * J, by omega, fun t m => split.first.misses v.first (long (by have := m.1; omega)) (by positivity)⟩
    · refine ⟨-(3 * J), by omega, fun t m => ?_⟩
      exact (split.second.misses v.second (long (i := -t) (by have := m.2; omega)) (by positivity)).imp fun V h => ⟨h.1, fun p k => h.2 p k.mirror⟩
    · exact ⟨3 * J, by omega, fun t ⟨_, _⟩ => split.rest _ (range (by omega)) _ (range (by omega))⟩
  refine ν.mono (spreads (E i <| π ·) (fun j T => Fibres.test pr T (f j) Z) (fun j => ⟨0, zero_mem _, _, Submodule.subset_span ⟨j, rfl⟩, by rw [recurrence, sub_self]; exact .zero⟩) s
    (C * a ^ (4 * J) / (b ^ J) ^ (l + 1)) (by positivity) (fun t m => ?_) (4 * J) j ⟨by omega, by omega⟩) le_rfl (le_trans (le_of_eq (by ring)) (small.trans lε))
  obtain ⟨_, ⟨-, V, mem, above⟩, miss⟩ := misses t m
  refine ⟨V, mem, 0, zero_mem _, (sub_zero (G := Operator P) _).symm ▸ (sees t J _ fun p tube => ?_).mono (fun _ => id) (by have := m.1; have := m.2; gcongr; omega)⟩
  exact sub_nonpos.2 (((miss ⟨π p, p.2.trans_eq (keeps p).2.symm⟩ (by rwa [(keeps p).1])).trans (above _)).trans_eq (base_congr mem (keeps p).1))

end FormsAsCovers.Summit.Far.Short
