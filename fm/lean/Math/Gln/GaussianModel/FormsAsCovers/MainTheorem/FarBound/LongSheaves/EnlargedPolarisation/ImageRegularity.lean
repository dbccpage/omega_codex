import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.FreeSheafCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.RoundingSpan

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Wider
open CategoryTheory Limits RamanujanBound Transport Tests.Filtration GenericFibreTheory.Rational Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open Robustness.Covers (Cvx In)
open Robustness.Ranks (koszulHomologyLength₃ defect_le_add_of_isoError_le len_image_obj weight weight_pos)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a a' b b' c e h v w : Deg H} {J K n ε : ℝ} {s t : Y.Ring}
  {Γ M N : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}

structure Low (h e : Deg H) (n : ℝ) (a b : Deg H) : Prop where
  cvx : Cvx a
  win : InConvexWindow n h b
  le : a.1 ≤ b
  ge : b.1 ≤ ↑(a + n • e)

namespace Low

theorem add (x : Low h e J a b) (y : Low h e K a' b') : Low h e (J + K) (a + a') (b + b') :=
  ⟨x.1.add y.1, x.2.add y.2, add_le_add x.3 y.3, (add_le_add x.4 y.4).trans_eq (by push_cast; module)⟩

theorem nsmul (x : Low h e J a b) (k : ℕ) : Low h e (k * J) (k • a) (k • b) := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  exact ⟨x.1.smul k.cast_nonneg, x.2.smul k.cast_nonneg, smul_le_smul_of_nonneg_left x.3 (k.cast_nonneg (α := ℝ)),
    (smul_le_smul_of_nonneg_left x.4 (k.cast_nonneg (α := ℝ))).trans_eq (by push_cast; module)⟩

theorem mono (x : Low h e J a b) (ch : Cvx h) (e0 : 0 ≤ e.1) (l : J ≤ K) : Low h e K a b :=
  ⟨x.1, x.2.mono ch l, x.3, x.4.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right l e0))⟩

theorem refl (x : InConvexWindow J h a) (e0 : 0 ≤ e.1) (p : 0 ≤ J) : Low h e J a a := ⟨x.1, x, le_rfl, le_add_of_nonneg_right (smul_nonneg p e0)⟩

end Low

abbrev by' (M : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) (a b : Deg H) (s : Y.Ring) := M.act a b (Y.all.of (b - a) s)

theorem one_mem (l : a.1 ≤ b) : 1 ∈ Y.all.sec ↑(b - a) := Y.all.one (sub_nonneg.2 l)

theorem by_by (M) (x : s ∈ Y.all.sec ↑(b - a)) (y : t ∈ Y.all.sec ↑(c - b)) : by' M a b s ≫ by' M b c t = by' M a c (t * s) := act_of _ x y

structure Shadows (h e : Deg H) (J ε : ℝ) (M N : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) : Prop where
  len_le {a b : Deg H} : Low h e J a b → len (M.obj a) ≤ len (N.obj b)
  le_rank {a b a' b' : Deg H} {s : Y.Ring} : Low h e J a b → Low h e J a' b' → s ∈ Y.all.sec ↑(a' - a) → s ∈ Y.all.sec ↑(b' - b) → rank (by' N b b' s) ≤ rank (by' M a a' s) + ε
  kill {a b z : Deg H} : Low h e J a b → 0 ≤ z.1 → rank (by' M a (a + z) 1) ≤ rank (by' N b (b + z) 1)
  span : ∃ (Z : _) (u : Z ⟶ N) (q : Z ⟶ M), ∀ ⦃b⦄, InConvexWindow J h b → isoError (u.app b) ≤ ε ∧ isoError (q.app b) ≤ ε

set_option maxHeartbeats 600000 in
theorem exists_shadows (φ : Γ ⟶ N) (e0 : 0 ≤ (J • e).1) (onto : ∀ ⦃b⦄, InConvexWindow J h b → len (N.obj b) ≤ rank (φ.app b) + ε)
    (free : ∀ ⦃a b⦄, Low h e J a b → len (Γ.obj b) ≤ rank (by' Γ a b 1) + ε) (slight : ∀ ⦃b⦄, InConvexWindow J h b → len (N.obj b) ≤ rank (by' N b (b + J • e) 1) + ε) :
    ∃ (M : _) (p : Γ ⟶ M), Epi p ∧ Shadows h e J (3 * ε) M N := by
  obtain ⟨τ, eq⟩ : ∃ τ : N ⟶ N.twist (J • e), ∀ a, τ.app a = by' N a (a + J • e) 1 :=
    ⟨(Axes.toTwistF _ _ (Y.all.cen (J • e) 1) (J • e)).app N, fun a => by rw [by', add_sub_cancel_left]; rfl⟩
  have up (a : Deg H) : 1 ∈ Y.all.sec ↑(a + J • e - a) := one_mem (le_add_of_nonneg_right e0)
  let p := factorThruImage φ ≫ factorThruImage (image.ι φ ≫ τ)
  have fac a : p.app a ≫ (image.ι (image.ι φ ≫ τ)).app a = φ.app a ≫ by' N a (a + J • e) 1 := eq a ▸ congr($(show p ≫ image.ι (image.ι φ ≫ τ) = φ ≫ τ by simp [p]).app a)
  have size a : len ((image (image.ι φ ≫ τ)).obj a) = rank (φ.app a ≫ by' N a (a + J • e) 1) := by rw [← fac, rank_comp_mono, rank_of_epi]
  have act {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : rank (by' (image (image.ι φ ≫ τ)) a b s) = rank (φ.app a ≫ by' N a (b + J • e) s) := by
    rw [← rank_epi_comp (p.app a), ← p.comm, ← rank_comp_mono _ ((image.ι (image.ι φ ≫ τ)).app b), Category.assoc, fac, φ.comm_assoc, by_by N m (up b), one_mul]
  refine ⟨_, p, inferInstance, fun {a b} x => ?_, fun {a b a' b' s} x y m k => ?_, fun {a b z} x z0 => ?_, _, image.ι φ, factorThruImage _, fun b x => ?_⟩
  · grw [size, ← mul_one 1, ← by_by N (one_mem x.le) (one_mem x.ge), rank_comp_le_right, rank_comp_le_right, ← Category.id_comp (by' ..), rank_comp_le_left, rank_id]
  · have le : 1 ∈ Y.all.sec ↑(b' + J • e - (a' + J • e)) := one_mem (add_le_add y.le le_rfl)
    have most := rank_comp_le_left (φ.app a ≫ by' N a (a' + J • e) s) (by' N _ (b' + J • e) 1)
    rw [Category.assoc, by_by N (by simpa using Y.all.mul_mem_sub m (up a')) le, ← mul_one (1 * s), ← by_by N (one_mem x.le) (Y.all.mul_mem_sub k (up b')), ← by_by N k (up b'),
      ← φ.comm_assoc, ← act m] at most
    linarith only [most, onto x.win, free x, slight y.win, rank_sylvester (by' Γ a b 1) (φ.app b ≫ by' N b b' s ≫ by' N b' (b' + J • e) 1),
      rank_sylvester (φ.app b) (by' N b b' s ≫ by' N b' (b' + J • e) 1), rank_sylvester (by' N b b' s) (by' N b' (b' + J • e) 1)]
  · have next (a : Deg H) : 1 ∈ Y.all.sec ↑(a + z - a) := one_mem (le_add_of_nonneg_right z0)
    have last : 1 ∈ Y.all.sec ↑(a + z + J • e - (b + z)) := one_mem (add_right_comm a (J • e) z ▸ add_le_add x.ge le_rfl)
    rw [act (next a)]; nth_rw 1 [show (1 : Y.Ring) = 1 * 1 * 1 by simp]
    grw [← by_by N (one_mem x.le) (Y.all.mul_mem_sub (next b) last), ← by_by N (next b) last, rank_comp_le_right, rank_comp_le_right, rank_comp_le_left]
  rw [isoError_eq, isoError_eq, rank_of_mono ((image.ι φ).app b), rank_of_epi ((factorThruImage (image.ι φ ≫ τ)).app b), size, len_image_obj]
  constructor <;> linarith [onto x, slight x, rank_sylvester (φ.app b) (by' N b (b + J • e) 1), show rank (φ.app b) ≤ len (N.obj b) by simpa using rank_comp_le_right (φ.app b) (𝟙 _)]

theorem mem_left {x D R : P → ℝ} (k : Y.IsBroad x t) (c : IsConvex D) (le : R + x ≤ D) (m : s ∈ Y.all.sec R) : t * s ∈ Y.all.sec D := by
  obtain ⟨A, B, a, -, l, k⟩ := k
  obtain ⟨_, chart, mem, _⟩ := Y.all.params a
  exact Summit.Model.Over.cancel chart a c fun i => mul_assoc _ t s ▸ Y.sec_le (by grw [l, ← le]; apply le_of_eq; abel) (Y.all.mul (k _ (mem i)) m)

irreducible_def flawWeightedBound (d : ℕ) : ℝ := flawCostConstant d (d + 1) * ((1 + weight d) * (5 + 7 * weight d))

theorem flawWeightedBound_nonneg (d) : 0 ≤ flawWeightedBound d := by have := weight_pos d; rw [flawWeightedBound_def]; positivity

set_option maxHeartbeats 800000 in
theorem Shadows.image_koszulDefect_le {𝔸₁ 𝔸₂ : Axes (Y.all.deg H) d} [Same (Y.all.axes H) 𝔸₁] (k : Shadows h e J ε M N) (ch : Cvx h) (K0 : 0 ≤ K) (step : Low h e K 𝔸₁.h 𝔸₂.h)
    (deg : 𝔸₁.h + e = 𝔸₂.h) (win : InConvexWindow 1 h w) (unit : IsUnit t) (broad : Y.IsBroad (w - (d + 1) • e).1 t) (regular : ∀ ⦃b⦄, InConvexWindow J h b → koszulHomologyLength₃ 𝔸₂ N b ≤ 0)
    (thick : ∀ ⦃b⦄, InConvexWindow J h b → len (N.obj (b + w)) ≤ len (N.obj b) + ε ∧ len (N.obj b) ≤ rank (by' N b (b + w) t) + ε)
    (x : Low h e n a b) (far : n + (4 * steps d + (d + 1) : ℕ) * K + 1 ≤ J) : koszulHomologyLength₃ 𝔸₁ M a ≤ flawWeightedBound d * ε := by
  have e0 : 0 ≤ e.1 := nonneg_of_le_add_right (step.le.trans_eq congr($deg.1).symm)
  have same := Low.refl step.win e0 K0; have W := weight_pos d
  have fit {j : ℕ} {r a b} (y : Low h e r a b) (l : j ≤ 4 * steps d + (d + 1) := by omega) (le : r ≤ n + j * K + 1 := by push_cast; linarith) : Low h e J a b :=
    y.mono ch e0 (by grw [le, l, far])
  obtain ⟨Z, u, q, near⟩ := k.span
  have ε0 := (isoError_nonneg _).trans (near (fit (j := 0) x).win).1
  have one : Y.all.of (0 : Deg H) 1 = 1 := map_one Y.all.value ▸ of_value (SetLike.one_mem_graded (Y.all.deg H))
  have join {a a' b} (x : Low h e J a b) (y : Low h e J a' b) (l : a.1 ≤ a') : isoError (by' M a a' 1) ≤ 5 * ε := by
    have := k.le_rank x y (one_mem l) (one_mem le_rfl)
    rw [show by' N b b 1 = 𝟙 _ by simp [by', one, GrMod.act_one], rank_id] at this
    linarith [isoError_eq (by' M a a' 1), k.len_le x, k.len_le y]
  have pow (j : ℕ) : Y.all.of e 1 ^ j = Y.all.of (j • e) 1 := by
    induction j with
    | zero => simp [one]
    | succ j ih => rw [pow_succ, ih, ← of_mul (Y.all.one (nsmul_nonneg e0 j)) (Y.all.one e0) (succ_nsmul e j).symm, mul_one]
  have mt : t ∈ Y.all.sec w := one_mul t ▸ broad.mem win.1 (R := 0) ((zero_add _).trans_le (sub_le_self _ (nsmul_nonneg e0 _))) (Y.all.one le_rfl)
  have more : 5 * ε ≤ (5 + 7 * weight d) * ε := by nlinarith
  refine (koszulDefect_smaller_polarisation_le (𝔸₂ := 𝔸₂) (s := Y.all.of w t) (e := Tame.equation Y e) (g := w) (η := (5 + 7 * weight d) * ε) (fun y m => ?_) (fun i _ l _ j _ => le_trans ?_ more)
    (fun i _ l _ => le_trans ?_ more) fun i _ => ?_).trans_eq (by rw [flawWeightedBound_def, weight]; ring)
  · obtain ⟨y, my, rfl⟩ := exists_of m
    rw [← of_mul mt my rfl, ← one_mul (t * y), of_mul (g := (d + 1) • e) (Y.all.one (nsmul_nonneg e0 _))
      (mem_left (D := (w + (d + 1) • 𝔸₁.h).1) broad (win.1.add (step.nsmul _).1) (le_of_eq (by rw [← deg]; push_cast; module)) my) (by rw [← deg]; module)]
    exact Ideal.mul_mem_left _ _ (mem_span (A := Y.all.rich H) step.1 (win.1.nef (add_sub_cancel_right ..).symm) (of_mem ..))
  · have y := (x.add (step.nsmul i)).add (same.nsmul l)
    convert join (fit (j := i + l + j) (y.add (step.nsmul j))) (fit (j := i + l + j) (y.add (same.nsmul j))) (add_le_add le_rfl (step.nsmul j).le) using 3
    rw [pow, ← deg]; congr 1; module
  · have y := (x.add (step.nsmul i)).add (same.nsmul l)
    have z := fit (j := i + l) (y.add (.refl win e0 zero_le_one))
    replace y := fit (j := i + l) y
    have := k.le_rank y z (Summit.Model.Over.mem_step mt _) (Summit.Model.Over.mem_step mt _)
    nth_rw 2 [by'] at this; rw [add_sub_cancel_left] at this
    rw [isoError_eq]; linarith [k.len_le y, k.len_le z, thick y.win]
  have y (j) (l : j < d + 2) := fit (j := i + j) ((x.add (same.nsmul i)).add (same.nsmul j))
  have move := abs_koszulHomologyLength_sub_le_of_scalar (𝔸 := 𝔸₂) (M := M) (a := a + i • 𝔸₂.h) (b := b + i • 𝔸₂.h) (η := 5 * ε) (Y.all.cen (b - a) 1) fun j l => by
    have y := y j (by omega)
    simpa only [by', add_sub_add_right_eq_sub] using! join y ⟨y.win.1, y.win, le_rfl, y.ge.trans (add_le_add y.le le_rfl)⟩ y.le
  rw [← mul_assoc, ← weight] at move
  linarith [le_of_abs_le move, (defect_le_add_of_isoError_le u fun j l => (near (y j l).win).1).1, (defect_le_add_of_isoError_le q fun j l => (near (y j l).win).2).2, regular (fit (j := i) (x.add (same.nsmul i))).win]

end FormsAsCovers.Summit.Far.Long.Wider
