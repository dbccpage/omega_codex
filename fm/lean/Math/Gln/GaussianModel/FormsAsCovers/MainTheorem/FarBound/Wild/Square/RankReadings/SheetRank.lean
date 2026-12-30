import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.AbstractLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.ConcreteData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.UniformLetters

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Grand.Variety (late ev od emb)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume

variable {P I : Type} [Divisors P] {d n r k N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} {D : Data X c} {H : (convex P).Convex}

variable {R : ℕ} (p : PolarisationChoice D H) (S : Robustness.Scale I H)

omit [NeZero d] in
theorem tame_le {𝕋} {A : Side X H _} {p Z θ B B' δ η η' R'} (h : A.IsTame 𝕋 p Z N R r θ B δ η) (few : k ≤ N) (e : R' = R) (a : B ≤ B') (b : η ≤ η') : A.IsTame 𝕋 p Z k R' r θ B' δ η' := by
  subst e
  exact ⟨h.1, h.2, h.3, let ⟨Γ, M, j, f, x, y, z, l⟩ := h.bed; ⟨Γ, M, j, f, x, y, z, (l · · |>.trans a)⟩,
    h.dies.imp fun _ => .imp_right (.imp (fun l j i => l j ⟨i.1, i.2.trans few⟩) (·.trans (ENNReal.coe_le_coe.2 b)))⟩

omit [NeZero d] in
theorem regular_le {𝕋} {A : Side X H _} {p am ξ s η η'} (h : A.IsRegular 𝕋 (p := p) am r ξ s η) (le : η ≤ η') : A.IsRegular 𝕋 am r ξ s η' :=
  ⟨(h.1 · · |>.trans le), h.2, fun _ _ a b c => (h.3 a b c).imp (·.trans (ENNReal.coe_le_coe.2 le)) (·.trans (ENNReal.coe_le_coe.2 le))⟩

namespace Course
variable {p S} (Γ : Course N p S) {M : ℕ} {Z : Budget r} {t : I → Summit.Transport.Test H} {cell : Set (Blur.Diagonal.Label n)} {𝓐 : Finset (Op (Sht (matrices Ω) n))} {𝓛 : Finset ℚ}
  {Λ η δ : ℝ≥0} {C b v : ℝ} {bound : ℝ → ℝ≥0} {σ : Bool → (∀ q, (Γ.stage q).Mod) → ℝ} {g : c.𝔾} {υ : Whole.Level → Deg H} {ζ : ℚ}

variable (M Z t cell 𝓐 𝓛 Λ C σ ζ) in
structure RanksReadTest : Prop where
  serves (K : Case (slowLevel p S) S.l Z D.rest ζ cell 𝓐) : letI L := slowLevel p S
    (∀ᶠ q : Whole.Level in levels, ∀ j ∈ Finset.Icc 1 M, Ranks.koszulHomologyLength₃ (L (K.s q)).ample.axes ((K.A q).G.sp (K.A q).N) (j • (L (K.s q)).p) ≤ C * Z.η) ∧
    ∀ ⦃σ N⦄, Join.Reads levels (L <| K.s ·) K.𝕋 (fun q => t (K.s q)) σ → ∀ b, Ranks.IsRank levels (L := fun q => Values.stage (K.𝕋 q) (L (K.s q)).ample (Values.kind _ _ ∅)) N (σ b) →
      |σ b (fun q => (K.A q).G.sp (K.A q).N) - σ b fun q => (K.B q).G.sp (K.B q).N| ≤ C * Z.η
  step : 0 < ζ ∧ Λ * (ζ : ℝ) ≤ Z.e₀
  rows : ∀ x ∈ Z.𝓠, x ∈ 𝓛 ∧ x + ζ ∈ 𝓛
  κ : Z.κ = p.κ
  reads : Join.Reads levels Γ.level Γ.copier (fun q => t (Γ.s q)) σ
  rank (i : Bool) : Ranks.IsRank levels (L := Γ.stage) r (σ i)
  long : M + d < r ∧ 2 ^ (d + 1) ≤ r

theorem isRank_irr (long : M + d < r ∧ 2 ^ (d + 1) ≤ r) : ∀ j ∈ Finset.Icc 1 M, Ranks.IsRank levels (L := Γ.stage) r (Ranks.irr (L := Γ.stage) levels j) := fun j i =>
  Ranks.isRank_irr (by clear * - i; grind) (by clear * - i long; grind) long.2

variable (tilt : ∀ q, (υ q).1 = D.tilt p.κ q.1.1 g)
include tilt

theorem orders (x : ℚ) (q : Whole.Level) : letI u := originUnit (D.hosts.fn.comp (c.M.acts.hom g)) x; letI a := (x : ℝ) • ((p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q)
    letI b := (x : ℝ) • Γ.polar q + (x : ℝ) • υ q; u.1 ∈ X.self.secs ↑(a - b) ∧ u⁻¹.1 ∈ X.self.secs ↑(b - a) := by
  have order : (x : ℝ) • D.pole (g.1 • (c.γ 0).1) = ((x : ℝ) • ((p.net Γ.scales).h q.1 + (p.net Γ.scales).ray q) - ((x : ℝ) • Γ.polar q + (x : ℝ) • υ q)).1 := by
    rw [eq_add_of_sub_eq (Γ.sub_polar q)]
    generalize Γ.polar q = y
    push_cast; rw [tilt, Data.tilt, pole_eq]; module
  exact ⟨Summit.Model.Over.IsCleared.sections_le_of_le order.le (origin_mem D g x),
    Summit.Model.Over.IsCleared.sections_le_of_le (by rw [Rat.cast_neg, neg_smul, order]; exact (neg_sub ..).le) (origin_mem D g (-x))⟩

variable {Γ} (h : Γ.RanksReadTest M Z t cell 𝓐 𝓛 Λ C σ ζ) (mem : g.1 ∈ Subtype.val '' cell) (le : Z.k ≤ k ∧ b ≤ Z.b ∧ bound ≤ Z.bound ∧ η ≤ Z.η)
include h mem le

set_option maxHeartbeats 800000 in
theorem RanksReadTest.compare {y : ℝ≥0∞} (same : y = Z.η) {A B : ∀ q, Side D.slow H (Γ.copier q).base.Cᵐᵒᵖ} (left : Tames (slowLevel p S) Z (s := Γ.s) Γ.copier A)
    (right : Γ.IsTrue σ k Z.R r (5 * Z.θ) Z.ξ b Z.s v (Z.δ / 2) η bound B) : letI := D.hosts.consts; ∀ {ν F}, Γ.toOver.Copies r ν δ A F →
    (∃ (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (Γ.copier q).base.Cᵐᵒᵖ ((A q).V × (B q).V)) (W : _),
      IsSpread (c := c.toSetup) D.hosts.Z (D.π ∘ c.Θ.Q D.χ) D.hosts.fn levels.1 (·.1.1) (fun q => (D.hosts.nearlyExactPairing q.1.1).pairing) D.rest (fun q => (Γ.level q).Z) 𝓛 g 𝓐 Z.𝓠 Z.e₀ Λ Z.B (Z.δ / 9) φ W ∧
      (∀ q x, (A q).both (B q) x = φ q (x, twice (D.label (D.lift g⁻¹)) x)) ∧ ∀ t ∈ Z.𝓠, t ∈ 𝓛 → ∀ᶠ q in levels, letI a := (t : ℝ) • Γ.polar q + (t : ℝ) • υ q
        Compare.IsNearIsoToQuotients (((A q).top (B q)).row a) ((W t (t, t) q).map (φ q (origins D g (-t)))) ((A q).ker (B q) · |>.row a) y) →
    letI F q : (Γ.stage q).Mod := (slower H D.same).res (F q); letI ε : ℝ := r * (r * δ) + (C * Z.η + η)
    (∀ i, |ν * σ i F - cond i v (-v)| ≤ ε) ∧ ∀ j ∈ Finset.Icc 1 M, |ν * Ranks.irr (L := Γ.stage) levels j F - 0| ≤ ε := by
  subst same
  have total {x y w v a b c : ℝ} (p : |x - y| ≤ a) (q : |x - w| ≤ b) (r : |w - v| ≤ c) : |y - v| ≤ a + (b + c) :=
    (abs_sub_le y x v).trans (add_le_add ((abs_sub_comm ..).trans_le p) ((abs_sub_le x w v).trans (add_le_add q r)))
  refine fun {ν F} copies joined => joined.elim fun φ joined => joined.elim fun W joined => ?_
  have main := h.serves (joined.1.case (L := slowLevel p S) (z := Z) (s := Γ.s) (𝕋 := Γ.copier) left
    ⟨right.finite, right.tame.mono fun _ k => tame_le k le.1 rfl le.2.1 le.2.2.2, fun x => (right.bounded x).mono fun _ l => l.trans (ENNReal.coe_le_coe.2 (le.2.2.1 x))⟩ joined.2.1
    h.step.1 h.step.2 h.rows Γ.eventually_le Γ.deep mem (right.regular.mono fun _ k => regular_le k le.2.2.2) υ (fun q => (tilt q).trans (congrArg (D.tilt · _ g) h.κ.symm)) joined.2.2)
  have side {σ} (k : Ranks.IsRank levels (L := Γ.stage) r σ) := rank_side D (𝕋 := Γ.𝕋) (p.net Γ.scales).ample (⟨Γ.U, Γ.V ·, ∅⟩) Γ.link k copies
  refine ⟨fun i => ?_, fun j i => ?_⟩
  · exact total (side (h.rank i)).2 (main.2 h.reads i (h.rank i)) (right.rank i)
  replace side := side (Γ.isRank_irr h.long j i)
  refine total (w := 0) side.2 ?_ (by rw [sub_self, abs_zero]; exact η.2)
  exact le_of_tendsto ((side.1.tendsto_irr (n := j) (Nat.ne_of_gt (Finset.mem_Icc.1 i).1) ((Nat.add_le_add_right (Finset.mem_Icc.1 i).2 d).trans_lt h.long.1)).sub_const 0).abs
    (main.1.mono fun _ k => (abs_of_nonneg (sub_nonneg.2 Ranks.koszulHomologyLength_nonneg₂)).trans_le ((sub_zero _).trans_le (k j i)))

set_option maxHeartbeats 800000 in
theorem RanksReadTest.sheet {z : I → Deg H} {T a w e : ℚ} {m K : ℝ≥0} {ξ : ℝ} {j ν} (eq : ∀ i, S.𝒵 i = {(z i).1}) (up : ∀ᶠ q : Whole.Level in levels, 0 ≤ (Γ.polar q).1 ∧ ∀ g ∈ S.𝒵 (Γ.s q), 0 ≤ g)
    (step : Middle.Input.Sheet.IsStep c.toSetup w (r + 1 + a) Z.e₀ m K Z.B δ) (a0 : 0 ≤ a) (tiny : Z.e₀ ≤ ξ) (twist : e ∈ Icc 0 (1 / 16)) (narrow : w ≤ 1 / 32)
    (small : 8 * δ < Z.δ / 9 ∧ δ < 2 * η) (eη : Z.η = 12 * (2 * η)) (eR : Z.R = R + 1) (row : R < N) (mesh : 5 * Z.θ ∈ Icc 0 (1 / 32))
    (slope : Short.slope (2 * frank n - 2) r K m Λ * (5 * Z.θ) < (Z.δ / 2 : ℝ≥0))
    (size : Short.bound d (2 * frank n - 2) N K m (d + 2) ≤ Z.b ∧ Short.bound d (2 * frank n - 2) N K m ≤ Z.bound) : letI := D.hosts.consts
    ∀ {U : Middle.Input Γ.scene T m} {𝓑 level place} {F : U.Sheet} {B}, Γ.Suits k R z U → U.IsRuled r Λ Γ.toOver 𝓑 level (5 * Z.θ) r Γ.polar →
      U.IsPlanar Λ 𝓑 level D.rest (fun q => (Γ.level q).Z) 𝓛 place → F.IsBuilt → F.Alike B ν j g a w (r + 1 + a) δ K ξ 𝓐 →
      U.HasSide 𝓑 level r j a e η (X₁ := D.slow) (twice (D.label (D.lift g⁻¹))).toRingHom (origins D g · |>.2) (fun x q => (x : ℝ) • Γ.polar q + (x : ℝ) • υ q)
        (Γ.IsTrue σ k Z.R r (5 * Z.θ) Z.ξ b Z.s v (Z.δ / 2) η bound) →
      letI F q : (Γ.stage q).Mod := (slower H D.same).res (Whole.read F ⟨e - a, B.gen, B.rel⟩ q); letI ε : ℝ := r * (r * δ) + (C * Z.η + η)
      (∀ i, |ν * σ i F - cond i v (-v)| ≤ ε) ∧ ∀ j ∈ Finset.Icc 1 M, |ν * Ranks.irr (L := Γ.stage) levels j F - 0| ≤ ε := by
  have same : (12 * ↑(2 * η) : ℝ≥0∞) = Z.η := by rw [eη]; norm_cast
  have pos : 0 < Z.η := eη ▸ mul_pos (by norm_num) (pos_of_gt small.2)
  let := D.hosts.consts
  intro U 𝓑 level place F B suits ruled plane built alike has
  have key := ruled.exists_spread (Tame := Tames (slowLevel p S) Z (s := Γ.s) Γ.copier) (𝓠 := Z.𝓠) (ε := Z.δ / 9) (η := 2 * η) (p := (twice (D.label (D.lift g⁻¹))).toRingHom)
    (Good := Γ.IsTrue σ k Z.R r (5 * Z.θ) Z.ξ b Z.s v (Z.δ / 2) η bound) (deg := fun x q => (x : ℝ) • Γ.polar q + (x : ℝ) • υ q) plane built alike step a0 tiny twist ⟨narrow, le_rfl⟩
    (fun x i => Z.mem x (Z.eq ▸ Finset.mem_image_of_mem _ i)) small (originUnit (D.hosts.fn.comp (c.M.acts.hom g))) (originUnit D.hosts.fn) (Γ.orders tilt)
  replace key := key (by rw [mul_div_cancel_left₀ η two_ne_zero]; exact has) fun M x slim good => by
    refine ⟨fun q => ⟨by apply Middle.Input.Sheet.finite_side, inf_le_left⟩, ?_, fun x => (slim.bounded x).mono fun _ l => l.trans (ENNReal.coe_le_coe.2 (size.2 x))⟩
    exact (Γ.tames (l := Z.k) (R := R) eq mesh slope row le.1 pos up suits slim good).mono fun _ k => tame_le k le_rfl eR size.1 le_rfl
  refine key.elim fun A key => key.elim fun B key => ?_
  exact h.compare tilt mem le same key.1 key.2.1 key.2.2.1 key.2.2.2

end Course

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
