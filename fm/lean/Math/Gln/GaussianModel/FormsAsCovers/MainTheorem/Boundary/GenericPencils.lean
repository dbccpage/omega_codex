import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.TorsionToBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FarDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.DominatingDivisor

namespace FormsAsCovers.Summit
open Filter Topology Set Layers
open Grand.Limit (Divisors IsConvex SizeLE)

variable {P Q : Type} [Divisors P] {d : ℕ} {X : Model P d} {f a u v y T Z V W W' M G : P → ℝ} {c : ℝ}

variable (X f Z T y) in
def Model.IsAxis : Prop := y ∈ X.charted ∧ ∃ (r : ℕ) (s : Fin r → P → ℝ), X.IsGrid f s ∧ ∑ j, s j = |y| + T ∧ X.Covers (f + |y|) Z

theorem Model.IsGrid.eventually_isAxis (G : X.IsGrid f ![a]) (mu : u ∈ X.charted) (mv : v ∈ X.charted) (bu : X.Negligible (f + a) |u|) (bv : X.Negligible (f + a) |v|)
    (le : a ≤ c • |v|) : ∀ᶠ j : ℕ in atTop, X.IsAxis f (u - (j : ℝ)⁻¹ • v) 0 (f + a) :=
  ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually (G.eventually mu mv bu bv le)).mono fun j k =>
    have m := sub_mem mu (X.charted.smul_mem (j : ℝ)⁻¹ mv)
    ⟨m, _, _, k, by simp, .add (.of_le (c := 1) (add_nonneg G.first.1 (abs_nonneg _)) (zero_mem _) (by simp)) (G.exchange (isSegment_abs m)
      ((bu.add (bv.smul (by simpa using G.nonneg) (abs_nonneg v) (j : ℝ)⁻¹)).mono fun p => by simpa using abs_sub (u p) ((j : ℝ)⁻¹ * v p)) k.not_negligible).2⟩

theorem Model.IsAxis.line : X.IsAxis f y T Z → X.line.IsAxis (f ∘ Prod.fst) (y ∘ Prod.fst) (T ∘ Prod.fst + |Prod.snd|) (Z ∘ Prod.fst)
  | ⟨m, _, _, G, e, k⟩ => ⟨X.toLine.mem_charted m, _, _, G.line_abs, funext fun p => by
    have := congrFun e p.1; simp [Fin.sum_univ_succ] at this ⊢; linarith, k.pull X.toLine⟩

namespace Boundary

theorem convex_ends {l : List (P → ℝ)} (h : ∀ υ ∈ l, υ ∈ Grand.Limit.units P) : ends l ∈ (convex P).Convex :=
  list_sum_mem (List.forall_mem_map.2 fun υ m => (convex P).sup_mem (Divisors.unit_mem (h υ m)) (zero_mem _))

theorem Scale.exists_slow (S : Scale X) {l : List (P → ℝ)} (axis : X.IsAxis f y T Z) (cover : X.Covers (Z + T) S.B) (mf : f ∈ S.base) (my : y ∈ S.base)
    (lines : ∀ υ ∈ l, υ ∈ X.charted ∧ υ ∈ S.base) (T0 : 0 ≤ T) {k : ℕ} (one : 1 ≤ k) (lo : T ≤ k • (l.map abs).sum) (hi : (l.map abs).sum ≤ k • T) :
    ∃ A, S.IsSlow A f ∧ ∃ x > (0 : ℝ), (convex P).Dominates (x • A) (y - ends l)⁺ ∧ ∀ υ ∈ l, (convex P).Dominates (x • A) υ⁺ := by
  obtain ⟨chart, r, s, G, e, base⟩ := axis
  let Good (A : P → ℝ) := (X.AreShapes fun _ : Unit => A) ∧ A ∈ S.base
  have add {A B} (p : Good A) (q : Good B) : Good (A + B) := ⟨p.1.add q.1, add_mem p.2 q.2⟩
  have sup {A B} (p : Good A) (q : Good B) : Good (A ⊔ B) := ⟨p.1.sup q.1, sup_eq_add_posPart_sub A B ▸ add_mem q.2 (S.posPart (sub_mem p.2 q.2))⟩
  have zero : Good 0 := ⟨.unit (zero_mem _), zero_mem _⟩
  have both {u} (h : u ∈ X.charted ∧ u ∈ S.base) : Good |u| := sup ⟨.unit h.1, h.2⟩ ⟨.unit (neg_mem h.1), neg_mem h.2⟩
  have cv {A} (h : Good A) : A ∈ (convex P).Convex := (h.1.choose_spec ()).convex
  have gE : Good (ends l) := List.sum_induction Good (fun _ _ => add) zero (List.forall_mem_map.2 fun υ m => sup ((lines υ m).imp_left .unit) zero)
  have gT := add (both ⟨chart, my⟩) (List.sum_induction Good (fun _ _ => add) zero (List.forall_mem_map.2 fun υ m => both (lines υ m)))
  have gW := sup ⟨.unit chart, my⟩ gE
  have gA := add (add gT gW) gE
  obtain ⟨x, x0, dom⟩ := S.sub gA.2
  have E0 := ends_nonneg l
  have less : ends l ≤ (l.map abs).sum := List.sum_le_sum fun υ _ => sup_le (le_abs_self υ) (abs_nonneg υ)
  generalize (l.map abs).sum = L at *
  have k1 : (1 : ℝ) ≤ k := mod_cast one
  have f0 := add_nonneg G.first.1 (abs_nonneg y)
  refine ⟨(2 * x)⁻¹ • (|y| + L + y ⊔ ends l + ends l), ⟨gA.1.smul (c := fun _ => (2 * x)⁻¹) fun _ => by positivity,
    ⟨r, s, G, cover.trans ?_, (2 * x)⁻¹ * (k : ℝ)⁻¹, by positivity, 3 * k * k, ?_, ?_⟩, ?_, mf⟩, 2 * x, by positivity, ?_⟩
  · rw [e, ← add_assoc]
    exact (base.trans (.of_le (c := 1) (add_nonneg f0 T0) (zero_mem _) (by simpa))).add (.of_le (c := 1) (add_nonneg f0 T0) (zero_mem _) (by simpa))
  · rw [e, mul_smul]; gcongr; rw [inv_smul_le_iff_of_pos (by positivity)]
    grw [lo, ← le_sup_right, ← E0, add_zero, add_zero, smul_add, Nat.cast_smul_eq_nsmul ℝ k L, ← le_smul_of_one_le_left (abs_nonneg y) k1]
  · rw [e, show (3 * k * k : ℕ) * ((2 * x)⁻¹ * (k : ℝ)⁻¹) = (2 * x)⁻¹ * (3 * k) by push_cast; field_simp, mul_smul]
    refine smul_le_smul_of_nonneg_left (fun p => ?_) (by positivity)
    have a : L p ≤ k * T p := by simpa using hi p
    have b : max (y p) (ends l p) ≤ |y p| + ends l p := max_le (le_add_of_le_of_nonneg (le_abs_self _) (E0 p)) (le_add_of_nonneg_left (abs_nonneg _))
    dsimp; nlinarith only [a, b, less p, k1, abs_nonneg (y p)]
  · convert (convex P).Convex.smul_mem (inv_pos.2 x0).le dom.2 using 1; match_scalars <;> field_simp
  rw [smul_inv_smul₀ (by positivity)]
  refine ⟨?_, fun υ m => ?_⟩
  · rw [eq_sub_of_add_eq' (sup_eq_add_posPart_sub y (ends l)).symm]
    exact ⟨by convert cv (add (add gT gW) gW) using 1; abel, by convert cv (add (add gT gE) gE) using 1; abel⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  refine ⟨cv (add gA (sup ((lines υ m).imp_left .unit) zero)), add_sub_assoc _ (ends _) υ⁺ ▸ add_mem (cv (add gT gW)) ?_⟩
  convert convex_ends (l := a ++ b) fun u m => Model.charted_le (lines u (List.mem_append.2 ((List.mem_append.1 m).imp_right (.tail _)))).1 using 1
  simp only [ends, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; abel

namespace Approach
omit [Divisors P]
variable {A B : Set (P → ℝ)} (h : Approach A V W M)
include h

theorem pull (π : Q → P) : Approach ((· ∘ π) '' A) (V ∘ π) (W ∘ π) (M ∘ π) := fun ε p => let ⟨k, _, sub, fin, h⟩ := h ε p
  ⟨k, _, image_mono sub, fin.image (· ∘ π), fun q l => ⟨forall_mem_image.2 (h (π q) l).1, exists_mem_image.2 (h (π q) l).2⟩⟩

theorem near (c0 : 0 < c) (W0 : 0 ≤ W') {j : ℕ} (le : c • W ≤ (j : ℝ) • W') (k : ∀ y ∈ A, ∃ y' ∈ B, ∀ p, |y' p - c * y p| ≤ j * W' p) : Approach B (c • V) W' M :=
    fun ε p => by
  obtain ⟨i, S, sub, fin, h⟩ := h (ε / c) (by positivity)
  choose! g mem close using k
  refine ⟨i * j + j, g '' S, image_subset_iff.2 fun y m => mem y (sub m), fin.image _, fun q l => ?_⟩
  obtain ⟨all, y, m, one⟩ := h q (pos_of_mul_pos_right l c0.le)
  have := mul_le_mul_of_nonneg_left (le q) i.cast_nonneg
  dsimp at this ⊢; push_cast
  exact ⟨forall_mem_image.2 fun y m => by linarith only [this, (abs_le.1 (close y (sub m) q)).2, mul_le_mul_of_nonneg_left (all y m) c0.le], _, ⟨y, m, rfl⟩,
    by linarith only [this, (abs_le.1 (close y (sub m) q)).1, mul_le_mul_of_nonneg_left one c0.le, show c * (ε / c * M q) = ε * M q by field_simp]⟩

end Approach

open Fibres (Fits)
variable (cG : IsConvex G) (G0 : 0 ≤ G)
include cG G0

theorem exists_dominatingPolytopeData {u : ℕ → P → ℝ} {c : ℕ → ℝ} (pos : ∀ j, 0 < c j) (each : ∀ j, Fits (c j • G) (u j)) :
    ∃ B ∈ (convex P).Convex, (∃ c : ℝ, B ∈ Icc 0 (c • G)) ∧ ∀ j : ℕ, (convex P).Dominates (((j + 1) ^ 2 * c j) • B) (u j) := by
  choose H dom le using each
  let T (j : ℕ) := (1 / ((j + 1) ^ 2 * c j)) • (H j + c j • G)
  have cT (j) : IsConvex (T j) := Divisors.smul_mem (by have := pos j; positivity) (Divisors.add_mem (dom j).convex (Divisors.smul_mem (pos j).le cG))
  have bound (j : ℕ) (p) : T j p ∈ Icc 0 (1 / (j + 1) ^ 2 * 2 * G p) := by
    have := pos j
    have := abs_le.1 (le j p).1
    dsimp [T] at this ⊢
    exact ⟨mul_nonneg (by positivity) (by linarith), by grw [this.2]; field_simp; linarith⟩
  have sum : Summable fun j : ℕ => (1 / (j + 1) ^ 2 * 2 : ℝ) := .mul_right _ (mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
  have conv (p) : Summable (T · p) := (sum.mul_right _).of_nonneg_of_le (bound · p |>.1) (bound · p |>.2)
  obtain ⟨C, size⟩ := Divisors.exists_le cG
  have part (s : Set ℕ) : IsConvex fun p => ∑' j : s, T j p := .tsum (cT ·.1) (M := fun j => 1 / (j.1 + 1) ^ 2 * 2 * C)
    (fun j p => by grw [Real.norm_of_nonneg (bound j p).1, (bound j p).2, le_of_abs_le (size p), ← mul_assoc]) ((sum.mul_right C).subtype s)
  refine ⟨_, part univ, ⟨_, fun p => tsum_nonneg (bound ·.1 p |>.1), fun p =>
    (tsum_univ (T · p)).trans_le (hasSum_le (bound · p |>.2) (conv p).hasSum (sum.hasSum.mul_right _))⟩, fun j => (dom j).mono ?_⟩
  have := pos j
  refine Eq.subst (motive := IsConvex) (funext fun p => ?_) (Divisors.add_mem (Divisors.smul_mem this.le cG)
    (Divisors.smul_mem (by positivity : (0 : ℝ) ≤ (j + 1) ^ 2 * c j) (part {j}ᶜ)))
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [tsum_univ (T · p), ← (conv p).tsum_subtype_add_tsum_subtype_compl {j}, tsum_singleton j (T · p)]
  generalize ∑' i : ↥({j}ᶜ : Set ℕ), T i p = x
  dsimp [T]; field_simp; ring

theorem exists_walls {U R z} (a : Fits G U) (b : Fits G R) (e : Fits G z) :
    ∃ B ∈ (convex P).Convex, (∃ c : ℝ, B ∈ Icc 0 (c • G)) ∧ ∀ j : ℕ, (convex P).Dominates (((j + 1) ^ 2 * (13 * (j + 1)) : ℝ) • B) (U ⊓ (R - j • z)⁺) :=
  exists_dominatingPolytopeData cG G0 (c := fun j => 13 * (j + 1)) (fun _ => by positivity) fun j => by
    convert (a.add ((a.add ((b.add (e.smul (-j))).posPart.smul (-1))).posPart.smul (-1))).mono (G' := (13 * (j + 1) : ℝ) • G) fun p => by
      have := mul_nonneg j.cast_nonneg (G0 p); simp; linarith using 1
    ext p; simp [PosPart.posPart]; grind

theorem exists_hull {s : Set (P → ℝ)} (count : s.Countable) (sub : ∀ u ∈ s, ∃ c : ℝ, Fits (c • G) u) : ∃ base : AddSubgroup (P → ℝ), s ⊆ base ∧
    (∀ u ∈ base, u⁺ ∈ base) ∧ ∃ B ∈ (convex P).Convex, (∃ c : ℝ, B ∈ Icc 0 (c • G)) ∧ ∀ u ∈ base, ∃ x > (0 : ℝ), (convex P).Dominates (x • B) u := by
  have := count.to_subtype
  have each (t : Hecke.Term s) : ∃ c : ℝ, Fits (c • G) fun p => t.eval (·.1 p) := by
    have minus {u v} : (∃ c : ℝ, Fits (c • G) u) → (∃ c : ℝ, Fits (c • G) v) → ∃ c : ℝ, Fits (c • G) (u - v) := fun ⟨a, h⟩ ⟨b, k⟩ =>
      ⟨a + b, by simpa [add_smul, sub_eq_add_neg] using h.add (k.smul (-1))⟩
    have zero : ∃ c : ℝ, Fits (c • G) 0 := ⟨0, 0, ⟨by simp, by simp⟩, by simp⟩
    induction t with
    | zero => exact zero
    | of u => exact sub _ u.2
    | sub _ _ a b => exact minus a b
    | sup _ _ a b =>
      obtain ⟨c, h⟩ := minus a b
      convert minus b (minus zero ⟨_, smul_smul 3 c G ▸ h.posPart⟩) using 3
      ext p; dsimp [Hecke.Term.eval]; clear * -; grind
  have : Nonempty (Hecke.Term s) := ⟨.zero⟩
  obtain ⟨t, onto⟩ := exists_surjective_nat (Hecke.Term s)
  choose c fits using each
  obtain ⟨B, cB, le, dom⟩ := exists_dominatingPolytopeData cG G0 (c := fun j => max (c (t j)) 1) (by simp) fun j => (fits (t j)).mono (smul_le_smul_of_nonneg_right le_sup_left G0)
  refine ⟨Hecke.lattice fun p (u : s) => u.1 p, fun u m => ⟨.of ⟨u, m⟩, rfl⟩, by rintro _ ⟨t, rfl⟩; exact ⟨t.sup .zero, rfl⟩, B, cB, le, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨j, rfl⟩ := onto u
  exact ⟨_, by positivity, dom j⟩

end Boundary
end FormsAsCovers.Summit
