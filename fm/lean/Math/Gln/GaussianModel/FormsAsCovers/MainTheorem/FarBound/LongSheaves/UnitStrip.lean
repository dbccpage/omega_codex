import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LayerScale

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Main Joint Transport Layers Layers.Family
open Fibres (FactorWithLines polars polars_mem)
open _root_.FormsAsCovers.Summit.Boundary (Scale scales scales_base scales_deg scales_polars)
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Tests.Space (mem_div)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (s : ℝ)

abbrev strip (y : P → ℝ) (j : ℝ) : P → ℝ := placeClassProfile w s ⊓ y - j • (C.fast ∘ w.σ + tips w s)

def OnStrip (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) (U y b : P → ℝ) (j e a : ℝ) : Prop := ∃ᶠ H in polars P, X.IsBig H.1 ∧ ∀ S : Scale X,
  S.H = H → IsConvex (S.U.1 - U) → IsSaturatedBaseScale w s S → IsConvex (S.B.1 - b) → (strip w s y j)⁺ ∈ Deg S.B → (placeClassProfile w s ⊓ y - j • C.fast ∘ w.σ)⁺ ∈ Deg S.B →
    (j • tips w s - y)⁺ ∈ Deg S.B → OnLong S.fits.family (test w s (raw s k) (spare w s) S) (strip w s y j) (C.fast ∘ w.σ) b (tips w s) e a

structure AreUnnormalisedClasses {B} (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) (f : List (Factor d (frank G.n - 1) (C.fast ∘ w.σ) (placeClassProfile w s) B)) : Prop where
  length : f.length = w.l.length
  lines : lines f (spare w s) = units w s (spare w s)
  test (S : Scale X) : S.fits.family.exact f (spare w s) 1 = test w s (raw s k) (spare w s) S
  classes : ∀ y ∈ f, ∃ x ∈ w.l, ∃ a, y.ζ = (C.classes.far.ζ a).pull fun q => (place s x.1 q).1
  walls : ∀ y ∈ f, ∃ x ∈ w.l, ∀ δ, y.H ∘ y.map δ = C.classes.far.H ∘ Exact.thin δ ∘ place s x.1 ∧ y.Z ∘ y.map δ = C.classes.far.Z ∘ Exact.thin δ ∘ place s x.1
  exact : ∀ δ ∈ Ioc 0 1, ∀ᶠ H in polars P, ∀ ⦃F : Family X⦄, F.Has H → F.IsExact f (spare w s) (exp (s ^ 2)) δ

variable {w s}

theorem exists_areUnreducedClasses (sound : IsSound w) : ∃ B ≥ (0 : ℝ), ∀ s k, k.map Prod.fst = w.l → ∃ f, AreUnnormalisedClasses w s (B := B) k f := by
  obtain ⟨B, B0, tests, factors⟩ := ((eventually_ge_atTop 0).and ((eventually_exact d).and sound.eventually_factor)).exists
  refine ⟨B, B0, fun s k e => (factors s k e).imp fun f ⟨same, each⟩ => ⟨by simpa [raw, ← e] using congrArg List.length same,
    by simpa [units, raw, ← e, Function.comp_def] using congrArg (List.map Prod.snd) same, fun S => same ▸ Five.exact_eq_test S.fits f _, fun y m => ?_, (each · · |>.2),
    fun δ i => (tests f (l := spare w s) (fun _ m => unit_of_mem (List.mem_append_right _ m)) _ (Real.one_le_exp (sq_nonneg s)) δ i).mono fun _ h _ => @h _ _⟩⟩
  obtain ⟨x, m, eq⟩ := List.mem_map.1 (show (y.ζ, y.υ) ∈ raw s k from same ▸ List.mem_map_of_mem m)
  exact ⟨x.1, e ▸ List.mem_map_of_mem m, x.2, congrArg Prod.fst eq.symm⟩

namespace AreUnnormalisedClasses
variable {B : ℝ} {k : List (((P → C.T.P × ℝ) × ℂ) × Bool)} {f : List (Factor d (frank G.n - 1) (C.fast ∘ w.σ) (placeClassProfile w s) B)} (h : AreUnnormalisedClasses w s k f) {S : Scale X} (big : IsSaturatedBaseScale w s S)
include h big

theorem heavy : (∀ x ∈ f, IsConvex (exp (s ^ 2) • S.U.1 - x.H ∘ x.map 1) ∧ IsConvex (S.B.1 - x.Z ∘ x.map 1)) ∧ ∀ υ ∈ Layers.lines f (spare w s), IsConvex (S.B.1 - υ⁺) := by
  refine ⟨fun y m => ?_, h.lines ▸ big.line⟩
  obtain ⟨x, m, eq⟩ := h.walls y m
  rw [(eq 1).1, (eq 1).2, show Exact.thin (P := Exact.Positions C.T.P C.k) 1 = id from funext fun _ => by simp [Exact.thin]]; exact big.factor x m

theorem fits : S.fits.family.Fits f (spare w s) (exp (s ^ 2)) 1 1 := by
  have more {u} (c : IsConvex (S.B.1 - u)) (i) : IsConvex ((S.fits.family.h i).1 - S.N i • u) :=
    (IsConvex.add S.U.2 (c.const_mul (S.pos i).le)).congr fun p => by change _ = S.U.1 p + S.N i * S.B.1 p - _; at_place; ring
  refine ⟨⟨one_pos, le_rfl⟩, fun y m i => ⟨?_, by simpa only [one_mul] using more ((h.heavy big).1 y m).2 i⟩, fun υ m i => ?_⟩
  · exact (((h.heavy big).1 y m).1.add ((IsConvex.const_mul S.B.2 (S.pos i).le).const_mul (exp_pos (s ^ 2)).le)).congr fun p => by
      change _ = _ * (S.U.1 p + S.N i * S.B.1 p) - _; at_place; ring
  rw [inv_one, one_smul]
  exact ⟨IsConvex.add (S.fits.family.ample i).nef (((IsConvex.of_unit (unit_of_mem (h.lines ▸ m))).max .zero).const_mul (S.pos i).le), more ((h.heavy big).2 υ m) i⟩

theorem abs_value_le_mul_size_of_isThick (exact : S.fits.family.IsExact f (spare w s) (exp (s ^ 2)) 1) : ∃ B > (0 : ℝ), ∀ᶠ i in S.l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx S.H⦄, IsThick E →
    |value (S.fits.family.exact f (spare w s) 1 i) E| ≤ B * size (S.fits.family.h i) E := by
  obtain ⟨Λ, norm⟩ := exact.norm (h.fits big) 1 one_pos
  generalize (_ / 1 : ℝ) ^ _ + 1 = M at norm
  have := cost_twist_constant_pos d 1
  refine ⟨|M| + (|Λ| + 1) * (2 + cost d 1), by positivity, (norm 1 ⟨one_pos, le_rfl⟩).mono fun i l Y F thick => (l thick nofun).trans ?_⟩
  have := size_nonneg (S.fits.family.h i) F; have : 0 ≤ thinAt (S.fits.family.h i) 1 F := thin_nonneg ..
  grw [Transport.gauge, add_mul |M|, ← le_abs_self M, mul_assoc]
  gcongr _ + ?_ * ?_
  exacts [by linarith [le_abs_self Λ], by linarith [thinAt_le_size (S.fits.family.ample i) (E := F) ⟨zero_le_one, le_rfl⟩]]

end AreUnnormalisedClasses

variable (w s) in
theorem isConvex_neg_band : IsConvex (-placeClassProfile w s) := w.factors.pulls (Exact.pulls_place _ C.classes.outer.concave)

theorem isLow_band (sound : IsSound w) (s) : X.IsLow (pencils w) (placeClassProfile w s) := neg_neg (placeClassProfile w s) ▸ (sound.base s C.classes.outer.base C.classes.outer.concave).neg

theorem low_ends {Z} {l : List (P → ℝ)} (h : ∀ υ ∈ l, X.IsLow Z υ) : X.IsLow Z (ends l) :=
  List.sum_induction _ (fun _ _ => .add) (.of_mem (zero_mem _)) (List.forall_mem_map.2 fun υ m => (h υ m).posPart)

theorem low_core (sound : IsSound w) (s j) : X.IsLow (pencils w) (core w s (spare w s) j) :=
  ((isLow_band sound s).sub (low_ends (sound.line s))).sub (Nat.cast_smul_eq_nsmul ℝ j (C.fast ∘ w.σ) ▸ (Five.isLow_leg sound.unit).1.smul _)

theorem Plain.low {u} (h : Plain w s u) (sound : IsSound w) : IsConvex u ∧ X.IsLow (pencils w) u := by
  induction h with
  | unit φ => exact ⟨.of_unit (w.factors.family.dets.unit φ), sound.unit φ⟩
  | band => exact ⟨isConvex_neg_band w s, (isLow_band sound s).neg⟩
  | line c m => exact ⟨.of_unit (Submodule.smul_mem _ c (unit_of_mem m)), (sound.line s _ m).smul c⟩
  | wall δ m => exact ⟨((sound.wall s _ m).2 δ).1, .of_mem ((sound.wall s _ m).2 δ)⟩
  | base m => exact ⟨m.1, .of_mem m⟩
  | add _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | sup _ _ a b => exact ⟨a.1.max b.1, a.2.sup b.2⟩
  | smul _ p a => exact ⟨a.1.const_mul p, a.2.smul _⟩

theorem Plain.mem {u} (h : Plain w s u) (sound : IsSound w) : 0 ≤ u → u ∈ X.lows (pencils w) := mem_lows_of_isLow (h.low sound).2 (h.low sound).1

theorem FrobeniusLineData.low_tips (ρ : FrobeniusLineData w n) (sound : IsSound w) (s) : tips w s ∈ X.lows (pencils w) :=
  mem_lows_of_isLow ((low_ends (sound.line s)).add (low_ends (List.forall_mem_map.2 fun υ m => (sound.line s υ m).neg))) (ρ.lined s).isConvex (ρ.lined s).nonneg

set_option maxHeartbeats 800000 in
theorem FrobeniusLineData.exists_scale (ρ : FrobeniusLineData w n) (sound : IsSound w) {K₀ K B y b j} (v : (ρ.lined s).Walls (pencils w) K₀ B) (large : K₀ + 2 ≤ K) (unit : y ∈ Grand.Limit.units P)
    (plain : Plain w s y ∧ Plain w s (-y) ∧ Plain w s b ∧ Plain w s B) (fy : y.FactorsThrough w.σ) (j1 : 1 ≤ j) (b0 : 0 ≤ b) (fb : b.FactorsThrough w.σ) :
    ∃ (B' : _) (u : (ρ.lined s).Walls (pencils w) K B'), Plain w s B' ∧ u.b = v.b + 2 • (j⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ + (2 * j⁻¹) • y⁺ + b) ∧ IsConvex (B' - B) ∧
      IsConvex (B' - tips w s) ∧ IsConvex (B' - b) ∧ Plain w s (j • B' - (strip w s y j)⁺) ∧ (strip w s y j)⁺ ∈ Deg ⟨B', u.low.2.1⟩ := by
  have ly := (plain.1.low sound).2; have lb := plain.2.2.1.mem sound b0
  have j0 := one_pos.trans_le j1; have lL := ρ.low_tips sound s
  obtain ⟨A, eA⟩ : ∃ A, j⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ = A := ⟨_, rfl⟩
  have cA : IsConvex A := eA ▸ (((isConvex_neg_band w s).max (.of_unit (neg_mem unit))).const_mul (inv_pos.2 j0).le).add w.grid.first.convex
  have lA : X.IsLow (pencils w) A := eA ▸ (((isLow_band sound s).neg.sup ly.neg).smul _).add (Five.isLow_leg sound.unit).1
  have pA : Plain w s A := eA ▸ ((Plain.band.sup plain.2.1).smul (inv_pos.2 j0).le).add Plain.legs.1
  have oA : (ρ.lined s).IsLineInvariant A := ρ.old fun p q e => by simp [← eA, placeClassProfile, e, fy e]
  have eq p : (strip w s y j)⁺ p = j * (max (A p + tips w s p) 0 - (A p + tips w s p)) := by
    rw [← max_sub_sub_right, sub_self, mul_max_of_nonneg _ _ j0.le, mul_zero, max_comm, ← eA]
    exact congrArg (max · 0) (by simp only [strip, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, max_neg_neg, smul_eq_mul]; field_simp; ring)
  have l₁ := mem_lows_of_isLow (lA.add (.of_mem lL)).posPart ((cA.add lL.1).max .zero) (posPart_nonneg _)
  have top : |A| ≤ A + (2 * j⁻¹) • y⁺ := abs_le'.2 ⟨le_add_of_nonneg_right (smul_nonneg (by positivity) (posPart_nonneg y)), by
    have : j⁻¹ • -y⁺ ≤ A := by grw [← eA, ← le_sup_right, ← le_posPart]; exact le_add_of_nonneg_right w.grid.first.1
    grw [← this]; exact le_of_eq (by module)⟩
  have cy := ((IsConvex.of_unit unit).max .zero).const_mul (by positivity : 0 ≤ 2 * j⁻¹)
  have l₂ := add_mem (mem_lows_of_isLow (lA.add (ly.posPart.smul _)) (cA.add cy) ((abs_nonneg _).trans top)) lb
  have near p : |max (A p + tips w s p) 0 - tips w s p| ≤ A p + 2 * j⁻¹ * y⁺ p + b p := by
    have : 0 ≤ tips w s p := lL.2.1 p; have : 0 ≤ b p := lb.2.1 p; have : |A p| ≤ A p + 2 * j⁻¹ * y⁺ p := top p
    exact abs_le.2 ⟨by linarith [le_max_left (A p + tips w s p) 0, neg_abs_le (A p)], sub_le_iff_le_add.2 (max_le (by linarith [le_abs_self (A p)]) (by linarith [abs_nonneg (A p)]))⟩
  let u := v.add (B' := (A + tips w s)⁺ + tips w s + (A + (2 * j⁻¹) • y⁺ + b)) (K' := 2) ⟨_, tips w s + tips w s,
    fun r p => by simp [posPart_def, oA r p, ρ.old (s := s) fy r p, ρ.old (s := s) fb r p], fun r p => (congrArg₂ _ ((ρ.lined s).new r p) ((ρ.lined s).new r p)).trans (mul_add ..).symm,
    ⟨add_mem l₂ l₂, add_mem (add_mem l₁ lL) l₂⟩, ⟨lL.1.add lL.1, by rw [two_smul, sub_self]; exact .zero⟩,
    fun p => by have := le_of_abs_le (near p); revert this; at_place; intro l; linarith only [l], .of_nonneg fun p => by have := abs_le.1 (near p); revert this; at_place; intro l; linarith only [l.1, l.2]⟩
  refine ⟨_, { u with convex := ⟨u.convex.1, (u.convex.2.add (lL.1.const_mul (sub_nonneg.2 large))).congr fun _ => by at_place; ring⟩ },
    plain.2.2.2.add (((pA.add .tips).posPart.add .tips).add ((pA.add (plain.1.posPart.smul (by positivity))).add plain.2.2.1)), by rw [eA, two_nsmul]; rfl,
    ((l₁.1.add lL.1).add l₂.1).congr fun _ => (add_sub_cancel_left ..).symm, ((v.low.2.1.add l₁.1).add l₂.1).congr fun _ => by at_place; ring,
    ((((v.low.2.1.add l₁.1).add lL.1).add cA).add cy).congr fun _ => by at_place; ring,
    ((((plain.2.2.2.add ((pA.add .tips).add (pA.add .tips))).add (plain.1.posPart.smul (c := 2 * j⁻¹) (by positivity))).add plain.2.2.1).smul j0.le).congr fun _ => ?_, j,
    ((((v.low.2.1.add (l₁.1.add l₁.1)).add cy).add lb.1).const_mul j0.le).congr fun _ => ?_, ((((v.low.2.1.add ((cA.add lL.1).add (cA.add lL.1))).add cy).add lb.1).const_mul j0.le).congr fun _ => ?_⟩
  all_goals simp only [Pi.add_apply, Pi.sub_apply, eq]; at_place; ring

theorem FrobeniusLineData.exists_wall (ρ : FrobeniusLineData w n) (sound : IsSound w) {K B y j} (v : (ρ.lined s).Walls (pencils w) K B) (plain : Plain w s y ∧ Plain w s (-y) ∧ Plain w s B)
    (fy : y.FactorsThrough w.σ) (j0 : (0 : ℝ) < j) : ∃ (B' : _) (u : (ρ.lined s).Walls (pencils w) (K + 1) B'), Plain w s B' ∧ u.b = v.b + j⁻¹ • (y⁺ + (-y)⁺) ∧ IsConvex (B' - B) ∧
      (j • tips w s - y)⁺ ∈ Deg ⟨B', u.low.2.1⟩ := by
  have inv := (inv_pos.2 j0).le; have lL := ρ.low_tips sound s
  have wall : Plain w s (j • tips w s - y)⁺ := (sub_eq_add_neg _ y ▸ (Plain.tips.smul j0.le).add plain.2.1).posPart; have cv := (wall.low sound).1
  have near p : |j⁻¹ * max (j * tips w s p - y p) 0 - tips w s p| ≤ j⁻¹ * (max (y p) 0 + max (-y p) 0) := by
    rw [max_zero_add_max_neg_zero_eq_abs_self, show _ - tips w s p = j⁻¹ * (max (j * tips w s p - y p) 0 - max (j * tips w s p) 0) by
      rw [max_eq_left (mul_nonneg j0.le (lL.2.1 p))]; field_simp, abs_mul, abs_of_nonneg inv]
    exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs ..).trans (by simp)) inv
  refine ⟨_, v.add ⟨_, tips w s, ρ.old fun p q e => by simp [posPart_def, negPart_def, fy e], (ρ.lined s).new,
    ⟨((plain.1.posPart.add plain.2.1.posPart).smul inv).mem sound fun p => (abs_nonneg _).trans (near p), (wall.smul inv).mem sound (smul_nonneg inv (posPart_nonneg _))⟩,
    ⟨lL.1, by rw [one_smul, sub_self]; exact .zero⟩, fun p => sub_le_iff_le_add.1 (le_of_abs_le (near p)), .of_nonneg fun p => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (near p))⟩,
    plain.2.2.add (wall.smul inv), rfl, (cv.const_mul inv).congr fun _ => (add_sub_cancel_left ..).symm, j,
    (((v.low.2.1.const_mul j0.le).add cv).add cv).congr fun _ => ?_, (v.low.2.1.const_mul j0.le).congr fun _ => ?_⟩
  all_goals at_place; rw [mul_add j (B _), mul_inv_cancel_left₀ j0.ne']
  ring

theorem FrobeniusLineData.exists_middle (ρ : FrobeniusLineData w n) (sound : IsSound w) {K B y j} (v : (ρ.lined s).Walls (pencils w) K B) (plain : Plain w s y ∧ Plain w s (-y) ∧ Plain w s B)
    (fy : y.FactorsThrough w.σ) (j0 : (0 : ℝ) < j) : ∃ (B' : _) (u : (ρ.lined s).Walls (pencils w) (K + 0) B'), Plain w s B' ∧
      u.b = v.b + (j⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ + j⁻¹ • y⁺) + (j⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ + j⁻¹ • y⁺) ∧ IsConvex (B' - B) ∧
        (placeClassProfile w s ⊓ y - j • C.fast ∘ w.σ)⁺ ∈ Deg ⟨B', u.low.2.1⟩ := by
  have inv := (inv_pos.2 j0).le; have py := plain.1.posPart.smul inv
  generalize eA : j⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ = A
  have pA : Plain w s A := eA ▸ ((Plain.band.sup plain.2.1).smul inv).add Plain.legs.1
  have top : A⁺ ≤ A + j⁻¹ • y⁺ := sup_le (le_add_of_nonneg_right (smul_nonneg inv (posPart_nonneg y))) <| neg_le_iff_add_nonneg.1 <| by
    grw [← smul_neg, ← eA, ← le_sup_right, ← le_posPart]; exact le_add_of_nonneg_right w.grid.first.1
  have one := pA.posPart.mem sound (posPart_nonneg _); have two := (pA.add py).mem sound (one.2.1.trans top); have sum := add_mem one two
  have eq p : (placeClassProfile w s ⊓ y - j • C.fast ∘ w.σ)⁺ p = j * (max (A p) 0 - A p) := by
    rw [← max_sub_sub_right, sub_self, mul_max_of_nonneg _ _ j0.le, mul_zero, max_comm, ← eA]
    exact congrArg (max · 0) (by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.inf_apply, Pi.neg_apply, max_neg_neg, smul_eq_mul]; field_simp; ring)
  refine ⟨_, v.add ⟨_, 0, ρ.old fun p q e => by simp [← eA, placeClassProfile, posPart_def, e, fy e], by simp [Lined.New], ⟨add_mem two two, sum⟩, by simpa using! IsConvex.zero,
    (add_le_add top le_rfl).trans (add_zero _).ge, .of_nonneg (add_nonneg (sub_nonneg.2 sum.2.1) (add_mem two two).2.1)⟩, plain.2.2.add (pA.posPart.add (pA.add py)), (add_assoc ..).symm,
    sum.1.congr fun _ => (add_sub_cancel_left ..).symm, j, (((v.low.2.1.add (one.1.add one.1)).add (py.low sound).1).const_mul j0.le).congr fun _ => ?_,
    ((v.low.2.1.add (two.1.add (pA.low sound).1)).const_mul j0.le).congr fun _ => ?_⟩
  all_goals simp only [Pi.add_apply, Pi.sub_apply, eq]; at_place; ring

end FormsAsCovers.Summit.Far.Long
