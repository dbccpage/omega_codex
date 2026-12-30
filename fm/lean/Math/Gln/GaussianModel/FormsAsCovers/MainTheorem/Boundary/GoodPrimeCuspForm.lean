import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.FactorDecay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.NearNullDecomposition
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.CuspFormWeights

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves NumberField Far.Prime
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Tests.Space (mem_div)

variable {P Q : Type} [Divisors P] [Divisors Q] {d e n N : ℕ} {X : Summit.Model P d} {B : (convex P).Convex} {Z u v : P → ℝ} {L : List (P → ℝ)} [HasField n]
  [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n}

variable (X B u pr) in
structure IsSolid : Prop where
  toric : IsToric X B u pr
  base : ∀ V ∈ base pr, X.Negligible B V

theorem IsSolid.mono (h : IsSolid X B u pr) (m : v ∈ (convex P).Div) (p : 0 ≤ v) (k : X.Negligible B v) {w} (l : w ≤ u + v) : IsSolid X B w pr :=
  ⟨fun δ q => let ⟨j, φ, v', a, b, c, le⟩ := h.1 δ q
    ⟨j, φ, v' + v, add_mem a m, add_nonneg b p, c.add k, fun x => by rw [Pi.add_apply]; linarith only [le x, show w x ≤ u x + v x from l x]⟩, h.2⟩

theorem IsSolid.pull (h : IsSolid X B u pr) {Y : Summit.Model Q e} {π : Q → P} {C : (convex Q).Convex} (f : X.Hom Y (· ∘ π)) (B0 : 0 ≤ B.1) (C0 : 0 ≤ C.1)
    (k : Y.Negligible C (B.1 ∘ π)) : IsSolid Y C (u ∘ π) (pr ∘ π) := by
  have neg {v} (h : X.Negligible B v) : Y.Negligible C (v ∘ π) := (h.pull f).trans k (B0 <| π ·) C0
  refine ⟨fun δ p => ?_, fun V m => ?_⟩
  · obtain ⟨c, c0, weak⟩ := f.weak
    obtain ⟨j, φ, v, a, b, k, le⟩ := h.1 _ (div_pos p c0)
    obtain ⟨H, dom⟩ := Space.exists_dominates a
    refine ⟨j, φ, v ∘ π, Space.Dominates.div (H := H ∘ π) ⟨f.isPull.convex dom.1, f.isPull.convex dom.2⟩, (b <| π ·), neg k, fun q => (le (π q)).trans (add_le_add le_rfl ?_)⟩
    grw [show X.weak (π q) ≤ c * Y.weak q from weak q, ← mul_assoc, div_mul_cancel₀ _ c0.ne']
  obtain ⟨V, old, rfl⟩ : V ∈ (Boundary.base pr).map (.funLeft ℝ ℝ π) := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨N, rfl⟩ | ⟨N, rfl⟩)
    exacts [⟨_, Submodule.subset_span (.inl rfl), rfl⟩, ⟨_, Submodule.subset_span (.inr (.inl ⟨N, rfl⟩)), rfl⟩, ⟨_, Submodule.subset_span (.inr (.inr ⟨N, rfl⟩)), rfl⟩]) m
  exact neg (h.2 V old)

theorem convex_moduli {S : Set (P → ℝ)} (h : S ⊆ Grand.Limit.units P) : moduli S ≤ (convex P).Convex :=
  Submodule.span_le.2 (Set.image_subset_iff.2 fun _ m => (convex P).sup_mem (Divisors.unit_mem (h m)) (Divisors.unit_mem (neg_mem (h m))))

set_option backward.isDefEq.respectTransparency true in
open GaussianFoundations in
theorem _root_.FormsAsCovers.Summit.Total.isSolid {L : Lin} [World L] [Grand.Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S} {T : Total 𝓖 𝓗 S}
    (A : T.counted.Atlas) {u : T.P → ℝ} {B : (convex T.P).Convex} (c : IsConvex u) (B0 : 0 ≤ B.1) (k : A.model.Negligible B.1 T.poles) :
    IsSolid A.model B u (T.place · |>.1) := by
  refine ⟨fun δ p => ?_, fun V m => (Total.negligible_bands A m).2.trans k T.poles_nonneg B0⟩
  have real := T.places.toRealises
  obtain ⟨j, φ, b, m, le⟩ := exists_le_units real c p
  have sub : baseUnits T.place ⊆ Grand.Limit.units T.P := fun _ ⟨φ, e⟩ => (real.mem_units _).2 ⟨((0, φ.1), φ.2), e⟩
  have cb := convex_moduli sub m
  obtain ⟨pos, neg⟩ := Total.negligible_moduli A m
  refine ⟨j, φ, b, mem_div (Y := convex T.P) cb, pos, neg.trans k T.poles_nonneg B0, fun q => ?_⟩
  rw [show A.model.weak q = Graph.weak q from rfl]; exact le q

variable [NeZero d] [NeZero N] {w : List ((P → Pair n) × (Lattices n N → ℝ))}

omit [IsGauss (Fld n)] in
theorem isBounded_word (h : IsWord Z w) : IsBounded X Z (word Z w) := by
  induction w with
  | nil => exact isBounded_id
  | cons x w i => obtain ⟨⟨z, _, s⟩, k⟩ := List.forall_mem_cons.1 h; exact (i k).test z s

omit [IsGauss (Fld n)] in
theorem isRapid_exp {b} {f : ℤ → Lattices n N → ℝ} (h : FormsAsCovers.Boundary.Good.IsRapid b f) (x y : ℝ) :
    FormsAsCovers.Boundary.Good.IsRapid b fun j z => Real.exp (x + j * y) • f j z := by
  obtain ⟨a, one, h⟩ := h
  refine ⟨Real.exp (|y| / 2) * a, one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) one, fun k => ?_⟩
  obtain ⟨C, C0, h⟩ := h k
  refine ⟨Real.exp (x / 2) * C, by positivity, fun j z ne => ?_⟩
  obtain ⟨γ, m, e, r, r0, round, le⟩ := h j z (right_ne_zero_of_smul ne)
  refine ⟨γ, m, e, r, r0, round, ?_⟩
  dsimp only
  grw [smul_eq_mul, abs_mul, Real.abs_exp, mul_left_comm, le, mul_pow _ a, mul_mul_mul_comm, mul_pow (Real.exp _ * _), ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_nat_mul, le_abs_self (j * y), abs_mul, Nat.cast_natAbs]
  push_cast; ring_nf; rfl

omit [IsGauss (Fld n)] in
theorem weight_smul (φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ) (ψ : ℝ → ℂ) (c : ℝ) :
    Cusp.weight (n := n) N φ (fun σ => c * ψ σ) = c • Cusp.weight N φ ψ := by ext; simp [Cusp.weight]; ring

theorem vanishesOn_weightTestProduct {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ : ℝ → ℝ} {τ s R : ℝ} {g : Polynomial ℝ} {l : List ((P → Pair n) × ℂ)} {v : _ → P → ℝ}
    (tame : Cusp.IsTame N φ) (cut : IsCutoff 0 ρ) (τ0 : 0 < τ) (g0 : g ≠ 0) (ne : l ≠ [])
    (h : ∀ x ∈ l, Infinity.True.IsFamily x.1 ∧ IsSpecial Z N x.1 ∧ (∀ p, 0 < Z p → (x.1 p).chain.mirror.z = 0) ∧ IsSolid X B (v x) x.1 ∧
      SatisfiesHeckeRecurrence₂ Z (Hecke.dead X B Z L) N (x.2 • φ) ρ x.1 g τ s)
    (theta : X.HasTheta B) (B0 : 0 ≤ B.1) (du : u ∈ (convex P).Div) (le : u ∈ Set.Icc 0 (l.map v).sum) (Z0 : 0 ≤ Z) (R0 : 0 < R)
    (small : (convex P).Dominates ((R / (20 * Hecke.supportFrameCostConst d)) • B.1) Z) (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B) :
    VanishesOn X B Z L R u (weightTestProduct N φ l Z (cutoffAt n ρ s)) := by
  have short (a : ℂ) (s) : ∃ σ, IsShort (weightOf N (a • φ) (cutoffAt n ρ s)) σ := ⟨_, (cut.cutoffAt s).isShort (tame_smul tame a)⟩
  have words {k} (sub : k ⊆ l) : ∃ w : List (_ × (Lattices n N → ℝ)), IsWord Z w ∧ word Z w = weightTestProduct N φ k Z (cutoffAt n ρ s) :=
    ⟨k.map fun x => (x.1, weightOf N (x.2 • φ) (cutoffAt n ρ s)), List.forall_mem_map.2 fun x m => ⟨(h x (sub m)).2.1, short ..⟩,
      by funext T χ; simp [word, weightTestProduct, List.foldr_map]⟩
  have each (x) (m : x ∈ l) : NearlyNullOnCover X B Z L (v x) (weightTestProduct N φ l Z (cutoffAt n ρ s)) := by
    obtain ⟨fam, z, fin, solid, recurs⟩ := h x m
    obtain ⟨a, b, rfl⟩ := List.append_of_mem m
    obtain ⟨w, is, eq⟩ := words (k := a ++ b) (by simp)
    obtain ⟨⟨a', ia, ea⟩, b', ib, eb⟩ := And.intro (words (k := a) (by simp)) (words (k := b) (by simp))
    obtain ⟨q, one, rapid⟩ := Box.isRapid (tame_smul tame x.2) (ψ := fun y => ρ (s + y)) (by have := cut.1.continuous; fun_prop)
      (.intro (isCompact_closedBall (-s) (1 / 4)) fun y o => by_contra fun k => o (by simpa [Real.dist_eq, add_comm] using cut.2 (Complex.ofReal_ne_zero.1 k))) τ0
    replace rapid : FormsAsCovers.Boundary.Good.IsRapid q fun j => weightOf N (x.2 • φ) (cutoffAt n ρ (s + j * τ)) := by
      convert isRapid_exp rapid (-((frank n - 1) / 2 * s)) (-((frank n - 1) / 2 * τ)) using 3 with j y
      refine .trans ?_ (congrFun (weight_smul _ _ _) y)
      unfold weightOf
      congr 1; funext σ
      simp only [cutoffAt, ← Complex.ofReal_mul, mul_assoc (ρ _), ← Real.exp_add]; ring_nf
    refine (fades z fam fin one rapid (fun _ => short ..) g0 (isBounded_word is) (fun j => Set.mem_of_eq_of_mem ?_ (recurs j w is)) solid.2 solid.1 0).congr ?_
    · funext T χ; simp [recurrence, word]
    filter_upwards [Hecke.polars_true X (z.comm (short x.2 s).choose_spec (ia.isLocal (d := d))), isBounded_word (X := X) ib] with H comm ⟨_, t⟩ Y M on
    simpa [eq, ea, eb, weightTestProduct] using (comm Y (t Y) M on).symm
  obtain ⟨w, is, eq⟩ := words (.refl l)
  exact (NearlyNullOnCover.mono (List.sum_induction_nonempty (NearlyNullOnCover X B Z L · _) (fun _ _ => .add) (by simpa) (List.forall_mem_map.2 each)) le.2).vanishes theta B0 du le.1 Z0 R0 small lines
    (eq ▸ (isBounded_word is).mimics)

end FormsAsCovers.Summit.Boundary
