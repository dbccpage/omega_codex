import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Rescaling

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {E : Y.Cx H} {ω : ℝ → ℝ} {a m δ K : ℝ}

section
variable {h g v G Z : Deg H} (am : IsAmple (X.self.all.rich H) h)
include am

theorem isAmple_add (c : IsConvex g.1) : IsAmple (X.self.all.rich H) (h + g) := am.imp fun _ => .imp_right fun k => (IsConvex.add k c).congr fun _ => sub_add_eq_add_sub ..

theorem HasModulus₂.less (f : HasModulus₂ h v ω m E) (u : IsUnder X h v) (w : IsUnder X v g) : HasModulus₂ h g ((1 + cost d 1) * ω ·) m E := ⟨f.1, f.2, fun θ mem => by
  have := cost_twist_constant_pos d 1
  have dom : Dom (Y.all.rich H) h (v - g) := (Dom.of_nef (A := Y.all.rich H) u.1.nef u.2).trans (.of_nef w.2 (by rw [sub_sub_cancel]; exact w.1.nef))
  grw [thin_le_thin (Y := Y) (g := θ • v) (v := θ • g) am.nef ((w.2.const_mul mem.1.le).congr fun _ => mul_sub ..) (smul_sub θ v g ▸ (dom.smul mem.1.le).of_le am.nef mem.2), f.thin θ mem]
  linarith⟩

theorem equation_le {R : Type} [Ring R] [RamanujanBound.BigLength R] {E : (Y.all.axes H).Mod R} (Z0 : 0 ≤ Z.1) (le : Z.1 ≤ G) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) (G - Z)) :
    loss h Z (Y.all.of Z 1) E ≤ (1 + cost d 1) * loss h G (Y.all.of G 1) E := by
  have rest := Y.all.one (D := ↑(G - Z)) (sub_nonneg.2 le)
  have x := Y.all.of_mul (g'' := G) rest (Y.all.one Z0) (sub_add_cancel ..); have y := Y.all.of_mul (g'' := G) (Y.all.one Z0) rest (add_sub_cancel ..)
  rw [one_mul] at x y
  rw [one_add_mul]
  refine le_trans ?_ (add_le_add le_rfl (loss_tw (A := Y.all.rich H) am.nef dom.neg G (Y.all.of G 1) E))
  rw [loss_eq_sum, loss_eq_sum, loss_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have mem {a b : Deg H} (e : a = b) : Y.all.of a 1 ∈ Y.all.deg H b := e ▸ Tests.Filtration.of_mem ..
  have := lossAt_factor (X := E) (a := n • h) (b := n • h + Z) (b' := n • h + G) (a' := n • h + -(G - Z)) (mem (a := Z) (by abel)) (mem (a := G - Z) (by abel))
  rw [← x, ← y] at this
  rwa [lossAt_tw, show n • h + G + -(G - Z) = n • h + Z by abel]

theorem along_le_of_le (Z0 : 0 ≤ Z.1) (le : Z.1 ≤ G) (dom : Dom (Y.all.rich H) ((1 : ℝ) • h) (G - Z)) : along h Z E ≤ (1 + cost d 1) * along h G E := equation_le am Z0 le dom

theorem along_nsmul (G0 : 0 ≤ G.1) {n : ℕ} (dom : ∀ j ≤ n, Dom (Y.all.rich H) h (j • G)) : along h ((n + 1) • G) E ≤ (d + 1) * ((n + 1) * (cost d (d + 1) * along h G E)) := by
  rw [along, loss_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * (cost d (d + 1) * along h G E)) fun k mem => ?_).trans (by simp)
  have one j (l : j ≤ n) := cost_lossAt_le_const_mul_loss (A := Y.all.rich H) (K := d + 1) (a := k • h + j • G) am.nef
    (Dom.of_le (x := k + 1) am.nef ((Dom.of_nef (A := Y.all.rich H) (h := k • h) (nsmul_mem am.nef k) (by simp)).add (dom j l)).congr (by norm_cast; grind)) G (Y.all.of G 1) E
  induction n with
  | zero => simpa using! one 0 le_rfl
  | succ n ih =>
  have e := Y.all.of_mul (g := G) (g' := (n + 1) • G) (g'' := (n + 1 + 1) • G) (Y.all.one G0) (Y.all.one (nsmul_nonneg G0 (n + 1))) (by module)
  rw [one_mul] at e
  grw [e, lossAt_mul (b := k • h + (n + 1) • G) (by simpa using Tests.Filtration.of_mem ..), ih (fun j _ => dom j (by omega)) fun j _ => one j (by omega),
    succ_nsmul G (n + 1), ← add_assoc, one _ le_rfl, along]
  push_cast; linarith

theorem along_even (G0 : 0 ≤ G.1) (dom : Dom (Y.all.rich H) h G) {r : ℕ} {e θ : ℝ} (even : (r + 1 : ℕ) * along h (((r + 1 : ℕ) : ℝ)⁻¹ • G) E ≤ e * m) (mem : θ ∈ Ioc 0 1) :
    along h (θ • G) E ≤ m * ((1 + cost d 1) * (d + 1) * cost d (d + 1) * e * (θ + 1 / (r + 1))) := by
  have θ0 := mem.1; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (d + 1)
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n / (r + 1) ≤ θ ∧ θ ≤ (n + 1) / (r + 1) :=
    ⟨⌊θ * (r + 1)⌋₊, (div_le_iff₀ (by positivity)).2 (Nat.floor_le (by positivity)), (le_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one _).le⟩
  have eq (j : ℕ) : j • ((r + 1 : ℕ) : ℝ)⁻¹ • G = (j / (r + 1) : ℝ) • G := by push_cast; module
  have small {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) := (dom.smul p).of_le am.nef q
  have pos : 0 ≤ along h (((r + 1 : ℕ) : ℝ)⁻¹ • G) E := loss_nonneg ..
  grw [along_le_of_le am (Z := θ • G) (G := (n + 1) • ((r + 1 : ℕ) : ℝ)⁻¹ • G) (smul_nonneg θ0.le G0) (by rw [eq, Nat.cast_succ]; exact smul_le_smul_of_nonneg_right hi G0)
    (by rw [eq, Nat.cast_succ, ← sub_smul _ θ G]; exact small (sub_nonneg.2 hi) (by grw [add_div, lo, add_sub_cancel_left]; exact div_le_self zero_le_one (by simp))),
    along_nsmul am (G := ((r + 1 : ℕ) : ℝ)⁻¹ • G) (smul_nonneg (by positivity) G0) fun j l => by rw [eq]; exact (small (x := j / (r + 1)) (by positivity) (by grw [l, lo, mem.2])).congr,
    show m * (_ * e * _) = (1 + cost d 1) * (d + 1) * cost d (d + 1) * (θ + 1 / (r + 1)) * (e * m) by ring, ← even, ← lo]
  apply le_of_eq; push_cast; field_simp

theorem HasModulus₂.along_le (f : HasModulus₂ h v ω m E) (u : IsUnder X h v) (G0 : 0 ≤ G.1) (dom : Dom (Y.all.rich H) h G) {r : ℕ} {e R θ : ℝ} (R1 : 1 ≤ R) (le : G.1 ≤ R • v.1)
    (even : (r + 1 : ℕ) * along h (((r + 1 : ℕ) : ℝ)⁻¹ • G) E ≤ e * m) (mem : θ ∈ Ioc 0 1) :
    along h (θ • G) E ≤ m * ((1 + cost d 2) * coarse d R ω θ) ∧ type_of% (along_even am G0 dom even mem) :=
  ⟨(loss_le_thin (U := injective Y H) ⟨θ • G, _, Y.all.one (smul_nonneg mem.1.le G0), isUnit_one, rfl⟩ (Tests.Filtration.of_mem ..)).trans ((f.of_le am u dom R1 le).thin θ mem),
    along_even am G0 dom even mem⟩

theorem along_part (dom : Dom (Y.all.rich H) h G) (G0 : 0 ≤ G.1) {r : ℕ} {e θ : ℝ} (even : (r + 1 : ℕ) * along h (((r + 1 : ℕ) : ℝ)⁻¹ • G) E ≤ e * m) (mem : θ ∈ Ioc 0 1) {u w : P → ℝ}
    (first : IsConvex u ∧ 0 ≤ u) (second : IsConvex w ∧ 0 ≤ w) (eq : Z.1 = u) (sum : θ • G.1 - u = w) :
    along h Z E ≤ (1 + cost d 1) ^ 2 * (d + 1) * cost d (d + 1) * e * (θ + 1 / (r + 1)) * m := by
  subst eq sum
  have := cost_twist_constant_pos d 1
  grw [along_le_of_le am (E := E) (G := θ • G) first.2 (sub_nonneg.1 second.2) (((dom.smul mem.1.le).of_le am.nef mem.2).trans (.of_nef second.1 (by rw [sub_sub_cancel]; exact first.1))),
    along_even am G0 dom even mem]
  linarith

end

variable (X H δ K) in
structure Ladder where
  {I : Type}
  l : Filter I
  N : I → ℝ
  pos (i) : 0 < N i
  lim : Tendsto N l atTop
  big : X.IsBig H
  (U B U₁ B₁ V G L z : Deg H)
  (g u Z : ℕ → Deg H)
  under : IsUnder X U U₁
  nefParts : IsConvex B₁.1 ∧ IsConvex L.1 ∧ IsConvex (B - B₁ - L).1
  more (r) : IsConvex (g r).1 ∧ IsConvex (u r).1
  rough : ∃ R ≥ (1 : ℝ), IsConvex (R • B₁ - B).1 ∧ L.1 ≤ R • B₁.1
  nonneg : 0 ≤ U₁.1 ∧ ∀ r, 0 ≤ (g r).1
  small : ∀ w ∈ [V, G, L, z], 0 ≤ w.1 ∧ Dom (X.self.all.rich H) (δ • B) w
  moved (r : ℕ) : 0 ≤ (Z r).1 ∧ Dom (X.self.all.rich H) (δ • g r) (Z r) ∧ ((r + 1 : ℕ) : ℝ)⁻¹ • V.1 ≤ G + Z r
  wall : ∀ η > 0, ∀ᶠ r in atTop, IsBelowDominatedDivisor X K η B (g r)
  unit (r) : ∃ U' : Deg H, IsConvex U'.1 ∧ IsConvex (K • U - U').1 ∧ ∃ M ≥ (0 : ℝ), |(u r).1 - U'| ≤ M • L.1

theorem pseudo_of_convex {u : P → ℝ} (c : IsConvex u) : X.Pseudo u :=
  .of_limit fun _ e => ⟨u, c, fun p => le_add_of_nonneg_right (mul_pos e (Grand.Limit.majorant_pos p)).le⟩

namespace Ladder
variable (S : Ladder X H δ K) (r : ℕ) (i : S.I)

def n : ℝ := ((r + 1 : ℕ) : ℝ)⁻¹ * S.N i
def h : Deg H := S.U + S.N i • S.B
def h₁ : Deg H := S.h i + S.N i • S.g r
def h₂ : Deg H := S.h₁ r i + S.u r
def v : Deg H := S.U + S.n r i • (S.B + S.g r)
def v₁ : Deg H := S.U₁ + S.n r i • (S.B₁ + S.g r)
def v₂ : Deg H := S.v₁ r i + S.N i • S.L
def D : Set (P → ℝ) := {(S.N i • S.Z r).1, (S.n r i • S.V).1, (S.N i • S.V).1}

theorem n_mem : S.n r i ∈ Ioc 0 (S.N i) := ⟨mul_pos (by positivity) (S.pos i), mul_le_of_le_one_left (S.pos i).le (Nat.cast_inv_le_one _)⟩

theorem nef : S.B ∈ (X.self.all.rich H).nef := by convert (X.self.all.rich H).nef.add_mem (x := S.B₁ + S.L) (y := S.B - S.B₁ - S.L) (S.nefParts.1.add S.nefParts.2.1) S.nefParts.2.2 using 1; module

theorem ample : IsAmple (X.self.all.rich H) S.U := by simpa using isAmple_add S.under.1 S.under.2

theorem am : IsAmple (X.self.all.rich H) (S.h i) := isAmple_add S.ample ((X.self.all.rich H).nef.smul_mem (S.pos i).le S.nef)
theorem am₁ : IsAmple (X.self.all.rich H) (S.h₁ r i) := isAmple_add (S.am i) ((S.more r).1.const_mul (S.pos i).le)
theorem am₂ : IsAmple (X.self.all.rich H) (S.h₂ r i) := isAmple_add (S.am₁ r i) (S.more r).2

theorem below : IsUnder X (S.v r i) (S.v₁ r i) := ⟨isAmple_add S.under.1 ((S.nefParts.1.add (S.more r).1).const_mul (S.n_mem r i).1.le),
  (S.under.2.add ((S.nefParts.2.1.add S.nefParts.2.2).const_mul (S.n_mem r i).1.le)).congr fun _ => by simp [v, v₁]; ring⟩

theorem under₀ : IsUnder X (S.h₁ r i) (S.v r i) := ⟨isAmple_add S.ample ((IsConvex.add S.nef (S.more r).1).const_mul (S.n_mem r i).1.le),
  ((IsConvex.add S.nef (S.more r).1).const_mul (sub_nonneg.2 (S.n_mem r i).2)).congr fun _ => by simp [v, h₁, h]; ring⟩

theorem under₁ : IsUnder X (S.h₁ r i) (S.v₁ r i) := ⟨(S.below r i).1, ((S.under₀ r i).2.add (S.below r i).2).congr fun _ => sub_add_sub_cancel ..⟩

theorem under₂ : IsUnder X (S.h₁ r i) (S.v₂ r i) := ⟨isAmple_add (S.below r i).1 (S.nefParts.2.1.const_mul (S.pos i).le),
  ((S.under.2.add (S.nefParts.2.2.const_mul (S.pos i).le)).add ((S.nefParts.1.add (S.more r).1).const_mul (sub_nonneg.2 (S.n_mem r i).2))).congr fun _ => by simp [v₂, v₁, h₁, h]; ring⟩

theorem exists_ratio {h v : ℕ → S.I → Deg H} (le : ∀ r i, IsConvex (S.h₂ r i - h r i).1 ∧ IsConvex (v r i - ((r + 1 : ℕ) : ℝ)⁻¹ • S.v₁ r i).1) (r) :
    ∃ R > (0 : ℝ), ∀ i, IsConvex (R • v r i - h r i).1 := by
  obtain ⟨c, c1, base, -⟩ := S.rough
  obtain ⟨R, dom, big⟩ := ((S.under.1.eventually (S.U + S.u r)).and (eventually_ge_atTop c)).exists
  have R1 := c1.le.trans big
  refine ⟨R * (r + 1) ^ 2, by positivity, fun i => (((le r i).1.add ((le r i).2.const_mul (by positivity : 0 ≤ R * (r + 1) ^ 2))).add (IsConvex.add (IsConvex.add dom.2 (IsConvex.const_mul S.under.1.nef (by positivity : 0 ≤ R * r)))
    (((base.add (S.nefParts.1.const_mul (sub_nonneg.2 big))).add ((S.more r).1.const_mul (sub_nonneg.2 R1))).const_mul (S.pos i).le))).congr fun _ => ?_⟩
  simp [h₂, h₁, Ladder.h, v₁, n]; field_simp; ring

theorem rest : IsConvex (S.v₁ r i - ((r + 1 : ℕ) : ℝ)⁻¹ • S.v₁ r i).1 := (isUnder_smul (S.below r i).1 ⟨by positivity, Nat.cast_inv_le_one _⟩).2

theorem rest₂ : IsConvex (S.v₂ r i - ((r + 1 : ℕ) : ℝ)⁻¹ • S.v₁ r i).1 := ((S.rest r i).add (S.nefParts.2.1.const_mul (S.pos i).le)).congr fun _ => sub_add_eq_add_sub ..

variable {S} {x : ℝ} (δ0 : 0 ≤ δ) (le : δ ≤ x)
include δ0 le

theorem dom {w} (m : w ∈ [S.V, S.G, S.L, S.z] := by simp) : 0 ≤ (S.N i • w).1 ∧ Dom (X.self.all.rich H) (x • S.h i) (S.N i • w) :=
  ⟨smul_nonneg (S.pos i).le (S.small w m).1, Dom.of_le (S.am i).nef (((S.small w m).2.smul (S.pos i).le).mono
    (by convert (X.self.all.rich H).nef.smul_mem δ0 S.ample.nef using 1; unfold h; module)) le⟩

theorem dom₁ {w} (m : w ∈ [S.V, S.G, S.L, S.z] := by simp) : 0 ≤ (S.N i • w).1 ∧ Dom (X.self.all.rich H) (x • S.h₁ r i) (S.N i • w) :=
  (dom i δ0 le m).imp_right (·.mono (by convert (X.self.all.rich H).nef.smul_mem (x := S.g r) (mul_nonneg (δ0.trans le) (S.pos i).le) (S.more r).1 using 1; unfold h₁; module))

theorem areSmall : AreSmall X.self (S.D r i) (x • S.h₁ r i) := by
  obtain ⟨pos, band⟩ := dom₁ (w := S.V) r i δ0 le
  rintro _ (rfl | rfl | rfl)
  · exact ⟨smul_nonneg (S.pos i).le (S.moved r).1, _, rfl, Dom.of_le (S.am₁ r i).nef (((S.moved r).2.1.smul (S.pos i).le).mono
      (by convert (X.self.all.rich H).nef.smul_mem δ0 (S.am i).nef using 1; unfold h₁; module)) le⟩
  · exact ⟨smul_nonneg (S.n_mem r i).1.le (S.small _ (by simp)).1, _, rfl,
      by simpa only [n, mul_smul, one_smul] using (band.smul (by positivity)).of_le ((X.self.all.rich H).nef.smul_mem (δ0.trans le) (S.am₁ r i).nef) (Nat.cast_inv_le_one (r + 1))⟩
  exact ⟨pos, _, rfl, band⟩

theorem areSmall₂ {D} (s : AreSmall X.self D (x • S.h₁ r i)) : AreSmall X.self D (x • S.h₂ r i) := fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right
  (·.mono (by convert (X.self.all.rich H).nef.smul_mem (x := S.u r) (δ0.trans le) (S.more r).2 using 1; unfold h₂; module)))

end FormsAsCovers.Summit.Far.Long.Ladder
