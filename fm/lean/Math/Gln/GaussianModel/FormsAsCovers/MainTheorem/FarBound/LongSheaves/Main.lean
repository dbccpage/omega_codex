import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FactorSteps.LargeRings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.NumericallySmallParts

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

def OnPlain (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) (U : P → ℝ) (m c : ℝ) (X' : Summit.Model P d) : Prop := ∃ b ≥ 0, Plain w s b ∧
  ∃ᶠ H in polars P, majorant ≤ H.1 ∧ ∀ S : Scale X, S.H = H → IsConvex (S.U.1 - U) → S.U.1 ∈ Icc majorant (m • majorant) → IsSaturatedBaseScale w s S → Plain w s S.B →
    (∃ κ > (0 : ℝ), κ • b ≤ S.B.1 ∧ IsConvex (S.B.1 - κ • b) ∧ κ • pencils w ≤ S.B.1) → ∃ j, Blurred S (test w s (raw s k) (spare w s) S) (plains w s) (core w s (spare w s) j) c X'

def OnStrips (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) (U V y : P → ℝ) (a : ℝ) : Prop :=
  ∀ R : ℕ, ∃ b ≥ 0, Plain w s b ∧ b.FactorsThrough w.σ ∧ ∀ e > (0 : ℕ), ∃ᶠ j : ℕ in atTop, OnStrip w s k (U + (R + 1 : ℝ)⁻¹ • V) y b j e a

def IsBounded (k : List (((P → C.T.P × ℝ) × ℂ) × Bool)) : Prop := ∃ b, ∀ᶠ H in polars P, ∀ S : Scale X, S.H = H → majorant ≤ S.U.1 → IsSaturatedBaseScale w s S →
  ∀ᶠ i in S.l, Spare.IsFull X (S.fits.family.h i) (test w s (raw s k) (spare w s) S i) b

variable {w s}

theorem IsFixed.add {H U u} (f : IsFixed X H U) (c : IsConvex u) (pos : 0 ≤ u) (mem : u ∈ Deg H) : IsFixed X H ⟨U.1 + u, IsConvex.add U.2 c⟩ :=
  have total := IsConvex.add U.2 c
  ⟨f.1, ⟨total, add_nonneg f.2.2 pos, f.2.3.trans_le (Summit.Free.vol_mono (X := X) U.2 total (le_add_of_nonneg_right pos))⟩,
    Fibres.deg_le ⟨1, (total.add U.2).congr (by simp), c.congr (by simp)⟩ f.maj, add_mem f.deg mem,
    f.ample.imp fun _ => .imp_right fun k => (IsConvex.add k c).congr fun _ => sub_add_eq_add_sub .., le_add_of_le_of_nonneg f.low pos⟩

theorem strip_le {y} {i j : ℕ} (l : i < j) : strip w s y j ≤ core w s (spare w s) i := by
  rw [core, sub_sub, strip, smul_add, add_comm, ← Nat.cast_smul_eq_nsmul ℝ]
  exact sub_le_sub inf_le_left (add_le_add ((le_add_of_nonneg_right (ends_nonneg _)).trans
    (le_smul_of_one_le_left (add_nonneg (ends_nonneg _) (ends_nonneg _)) (Nat.one_le_cast.2 (by omega)))) (smul_le_smul_of_nonneg_right (Nat.cast_le.2 l.le) w.grid.first.1))

theorem scales_any {Z} {p : Scale X → Prop} (h : ∀ᶠ S in scales X Z, p S) : ∀ᶠ S in scales X Z, ∀ T : Scale X, T.H = S.H → T.base = S.base → p T := by
  obtain ⟨T, sub, count, le⟩ := mem_countableGenerate_iff.1 h
  refine mem_countableGenerate_iff.2 ⟨T, sub, count, fun S all S' e f => le fun t m => ?_⟩
  obtain ⟨u, rfl⟩ := sub m
  simpa only [mem_ofPred_eq, e, f] using all _ m

abbrev bare (S : Scale X) {H U} (f : IsFixed X H U) (B : (convex P).Convex) (mem : B.1 ∈ Deg H) (pos : 0 ≤ B.1) : Scale X := { f, S with
  H := H, U := U, B := B, mem := mem, nonneg := pos, base := ⊥, posPart := by simp +contextual
  sub := by rintro _ rfl; exact ⟨1, one_pos, by simpa [Tests.Space.Dominates] using B.2⟩ }

abbrev enlargedScale (S : Scale X) {U} (f : IsFixed X S.H U) (B : (convex P).Convex) (mem : B.1 ∈ Deg S.H) (pos : 0 ≤ B.1) {ν : ℝ} (p : 0 < ν) : Scale X := { f, S with
  U := U, B := ⟨B.1 + ν • S.B.1, IsConvex.add B.2 (IsConvex.const_mul S.B.2 p.le)⟩, mem := add_mem mem (Submodule.smul_mem _ _ S.mem), nonneg := add_nonneg pos (smul_nonneg p.le S.nonneg)
  sub m := let ⟨x, x0, k⟩ := S.sub m; ⟨x / ν, by positivity, k.mono ((IsConvex.const_mul B.2 (div_pos x0 p).le).congr fun _ => by at_place; field_simp; ring)⟩ }

theorem deep_multiple {F : Family X} {t D U u a} {x : ℝ} (s : F.Small D) (h : F.HasDeepNormOnLayer t D U a) (a0 : 0 ≤ a) (m : u ∈ F.base) (le : u ∈ Icc 0 U⁺) (x0 : 0 < x) (k : F.Dom (slight d / 2) (x • u)) :
    F.Deep t (F.add (x • u) D) (singleCutConstant d * a) :=
  Small.deep (F := { F with
    base := F.base.map (DistribSMul.toAddMonoidHom _ x)
    posPart := fun ⟨u, m, e⟩ => ⟨u⁺, F.posPart m, e ▸ funext fun _ => by simp [posPart_def, mul_max_of_nonneg _ _ x0.le]⟩
    scaled := fun ⟨_, m, e⟩ => (F.scaled m).elim fun y k => ⟨x * y, mul_pos x0 k.1, e ▸ Family.Dom.smul (F := F) k.2 x0.le⟩ })
    s h a0 ⟨u, m, rfl⟩ (smul_nonneg x0.le le.1) (smul_le_smul_of_nonneg_left le.2 x0.le) k

variable (X) in
theorem exists_descent : ∃ A ≥ (1 : ℝ), ∀ ⦃S : Scale X⦄ ⦃U⦄ (f : IsFixed X S.H U) ⦃B⦄ (mem pos) ⦃t : S.I → Test S.H⦄ ⦃W V u a b⦄, S.l.IsCountablyGenerated → 0 ≤ a →
    (∃ κ > (0 : ℝ), X.Pseudo (B.1 - κ • S.B.1)) → (∀ᶠ i in S.l, Spare.IsFull X ((bare S f B mem pos).fits.family.h i) (t i) b) → W ∈ S.base ∧ V ∈ S.base ∧ u ∈ S.base →
    u ∈ Icc 0 V → W⁺ ∈ Deg B → u ∈ Deg B → (∀ ⦃ν⦄ (p : 0 < ν), (enlargedScale S f B mem pos p).fits.family.HasDeepNormOnLayer t (fun _ => ∅) (W ⊓ V) a) → OnBoth (bare S f B mem pos) t u W⁺ (A * a) := by
  obtain ⟨δ, δ0, J, J1, A, A0, enlarge⟩ := Spare.exists_enlarge X
  obtain ⟨c, frames⟩ := Transport.exists_frames (d := d) J
  have c1 := frames.1; have t1 := one_le_singleCutConstant d
  refine ⟨max (c * cost d J * A * singleCutConstant d ^ 2) 1, le_sup_right, fun S U f B mem pos t W V u a b _ a0 ⟨κ, κ0, low⟩ full ⟨mW, mV, mu⟩ le dW du on => ?_⟩
  have tiny {u} (m : u ∈ Deg B) := eventually_mem_nhdsWithin.and ((eventually_dominates m (slight_pos d)).and ((eventually_dominates m (half_pos (slight_pos d))).and
    ((eventually_dominates m δ0).and (eventually_dominates m (by positivity : 0 < c⁻¹)))))
  filter_upwards [(tiny du).prod_mk (tiny dW)] with ⟨x, y⟩ ⟨⟨(x0 : 0 < x), x₁, x₂, x₃, x₄⟩, (y0 : 0 < y), _, y₂, y₃, y₄⟩
  have dom {T : Scale X} {δ u} (k : (convex P).Dominates (δ • B.1) u) (p : (0 : ℝ) < δ) (l : IsConvex (T.B.1 - B.1)) : T.fits.family.Dom δ u := fun i =>
    have rest := (IsConvex.add T.U.2 (l.const_mul (T.pos i).le)).const_mul p.le
    show (convex P).Dominates (δ • (T.U.1 + T.N i • T.B.1)) (T.N i • u) from
      ⟨((IsConvex.const_mul k.1 (T.pos i).le).add rest).congr fun _ => by at_place; ring, ((IsConvex.const_mul k.2 (T.pos i).le).add rest).congr fun _ => by at_place; ring⟩
  have u0 := smul_nonneg x0.le le.1; have W0 := smul_nonneg y0.le (posPart_nonneg W)
  have small {δ : ℝ} (p : 0 < δ) (k : (convex P).Dominates (δ • B.1) (x • u)) (l : (convex P).Dominates (δ • B.1) (y • W⁺)) (i) :
      AreSmall X.self {S.N i • x • u, S.N i • y • W⁺} (δ • (bare S f B mem pos).fits.family.h i) :=
    have one {u} k := dom (T := bare S f B mem pos) (u := u) k p (IsConvex.zero.congr fun _ => (sub_self _).symm)
    forall_mem_insert.2 ⟨⟨smul_nonneg (S.pos i).le u0, (one k).deg i, rfl, one k i⟩, forall_mem_singleton.2 ⟨smul_nonneg (S.pos i).le W0, (one l).deg i, rfl, one l i⟩⟩
  refine Family.mono (F := (bare S f B mem pos).fits.family) (Short.deep_shorter (enlarge (l := S.l) (H := fun _ => S.H) (t := t) (a := singleCutConstant d * (singleCutConstant d * a))
    (e := fun i => (S.N i * κ) • ⟨S.B, S.mem⟩) (full.mono fun i k => have p := (mul_pos (S.pos i) κ0).le; ⟨S.large, k, small δ0 x₃ y₃ i, IsConvex.const_mul S.B.2 p, smul_nonneg p S.nonneg,
      ((low.smul (S.pos i).le).add (.of_nonneg f.big.2)).mono (le_of_eq (show _ = U.1 + S.N i • B.1 - (S.N i * κ) • S.B.1 by module))⟩) (by positivity)
    (eventually_mem_nhdsWithin.mono fun ν (ν0 : 0 < ν) => ?_)) J1 frames (fun _ => S.large) (bare S f B mem pos).fits.family.ample (small (by positivity) x₄ y₄) (by positivity))
    (by grw [← le_max_left]; linarith only) fun _ => le_rfl
  have p := mul_pos ν0 κ0
  have one {δ u} k q := dom (T := enlargedScale S f B mem pos p) (δ := δ) (u := u) k q ((IsConvex.const_mul S.B.2 p.le).congr fun _ => (add_sub_cancel_left ..).symm)
  have s : (enlargedScale S f B mem pos p).fits.family.Small fun _ => ∅ := fun _ _ => False.elim
  obtain ⟨z, z0, small, edge⟩ := s.nest (on p) mW mV
  have := deep_multiple (s.add u0 (one x₁ (slight_pos d))) (U := W) ⟨z, z0, Family.mono (deep_multiple small edge a0 mu
    ⟨le.1, le.2.trans (le_posPart V)⟩ x0 (one x₂ (half_pos (slight_pos d)))) le_rfl fun _ => (insert_comm ..).le⟩ (mul_nonneg (zero_le_one.trans t1) a0)
    (S.posPart mW) ⟨posPart_nonneg W, le_rfl⟩ y0 (one y₂ (half_pos (slight_pos d)))
  rw [show _ + ν • _ = (enlargedScale S f B mem pos p).fits.family.h from funext fun i =>
    Subtype.ext (show U.1 + S.N i • B.1 + ν • (S.N i * κ) • S.B.1 = U.1 + S.N i • (B.1 + (ν * κ) • S.B.1) by module)]
  exact Family.mono this le_rfl fun _ => by simp [Family.add, pair_comm]

theorem exists_sum {l : List (P → ℝ)} (each : ∀ u ∈ l, Plain w s u ∧ 0 ≤ u) : ∃ D ≥ 0, Plain w s D ∧ ∀ u ∈ l, u ≤ D ∧ Plain w s (D - u) := by
  induction l with
  | nil => exact ⟨0, le_rfl, .zero, nofun⟩
  | cons u l ih =>
  obtain ⟨⟨plain, pos⟩, rest⟩ := List.forall_mem_cons.1 each
  obtain ⟨D, D0, old, above⟩ := ih rest
  exact ⟨D + u, add_nonneg D0 pos, old.add plain, List.forall_mem_cons.2 ⟨by simpa using ⟨D0, old⟩,
    fun v m => (above v m).imp (le_add_of_le_of_nonneg · pos) fun c => (c.add plain).congr fun _ => sub_add_eq_add_sub ..⟩⟩

set_option maxHeartbeats 3200000 in
theorem FrobeniusLineData.exists_on [NeZero n] (ρ : FrobeniusLineData w n) (sound : IsSound w) {U} (cU : IsConvex U) (U0 : 0 ≤ U) : ∃ m, ∃ A ≥ (1 : ℝ), ∀ᶠ s : ℝ in atTop, ∀ ⦃k y V a c X'⦄, k.map Prod.fst = w.l →
    y ∈ Grand.Limit.units P → Plain w s y → Plain w s (-y) → y.FactorsThrough (fun p => (C.pr (w.σ p)).det) → IsConvex V → 0 ≤ V → 1 ≤ a → 1 ≤ c →
    letI Φ W a := ∀ᶠ S in scales X (pencils w), IsConvex (S.U.1 - (U + majorant)) → IsSaturatedBaseScale w s S →
      S.fits.family.HasDeepNormOnLayer (test w s (raw s k) (spare w s) S) (fun _ => ∅) (core w s (spare w s) (depth s) ⊓ W) a
    X.Hom X' id → IsBounded w s k → OnPlain w s k (U + majorant) m c X' → OnStrips w s k (U + majorant) V y a → Φ (C.fast ∘ w.σ + tips w s) a →
      Ahead X' w s k (U + majorant) (core w s (spare w s) (depth s) ⊓ y) (A * c * a) := by
  obtain ⟨K, K1, K2, K3, K4⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop (4 * w.l.length + 3 : ℝ)).and <| (eventually_ge_atTop (2 * (Five.coords w).length + (w.l.length + 1) : ℝ)).and
    (eventually_ge_atTop (w.l.length * (Summit.Line.hi C.classes.far.Z - Summit.Line.lo C.classes.far.Z) + 3))).exists
  obtain ⟨⟨g, -, A, A1, main⟩, ⟨A', A1', descent⟩, q, frames⟩ := And.intro (Long.exists_on d n K1) (And.intro (exists_descent X) (Transport.exists_frames (d := d) K))
  have k1 := cost_one_le_constant d 1; have q1 := frames.1
  obtain ⟨bound, smaller⟩ := exists_fixed w cU U0
  refine ⟨bound, max (q * cost d K * cost d 1 * A * (A' + cost d 1 + 3)) 1, le_sup_right, ?_⟩
  filter_upwards [smaller, eventually_ge_atTop 0] with s smaller s0 k y V a c X' e unit py ny fy cV V0 a1 c1 faster ⟨_, full⟩ ⟨β, β0, pβ, blur⟩ long edge
  obtain ⟨⟨B₀, B0, raws⟩, Z, v₀, ⟨pZ, pv⟩, below, walls⟩ := And.intro (exists_areUnreducedClasses sound) (ρ.exists_walls (s := s) sound (.refl _))
  obtain ⟨f, raw⟩ := raws s k e
  choose b b0 pb fb long using long
  have z0 : 0 ≤ C.fast ∘ w.σ := w.grid.first.1; have lL := ρ.low_tips sound s
  have fast : (ρ.lined s).IsLineInvariant (C.fast ∘ w.σ) := ρ.old fun _ _ => congrArg C.fast; have old : (ρ.lined s).IsLineInvariant (placeClassProfile w s) := ρ.old fun _ _ e => by simp [placeClassProfile, e]
  have has {u : P → ℝ} (c : IsConvex u) := polars_mem (mem_div (Y := convex P) c)
  have line {B : P → ℝ} (c : IsConvex (B - tips w s)) (υ) (m : υ ∈ units w s (spare w s)) : IsConvex (B - υ⁺) := ((c.add ((convex_ends fun _ => unit_of_mem).2 υ m)).add
    (convex_ends (l := (units w s (spare w s)).map (-·)) (List.forall_mem_map.2 fun _ m => neg_mem (unit_of_mem m))).1).congr fun _ => by simp only [tips]; at_place; ring
  have wide {S : Scale X} (h : IsSaturatedBaseScale w s S) : IsConvex ((2 * (Five.coords w).length : ℝ) • S.B.1 - tips w s) :=
    (show (units w s (spare w s)).length = (Five.coords w).length by simp [units_eq]) ▸ convex_tips fun υ m => ⟨unit_of_mem m, h.line υ m⟩
  have pW : Plain w s (-(core w s (spare w s) (depth s) ⊓ y)) := neg_inf (α := P → ℝ) .. ▸ .sup (((Plain.band.add (.ends (l := units w s (spare w s)) fun _ m => (Plain.line 1 m).congr
    fun _ => one_mul _)).add (Plain.legs.1.smul (depth s).cast_nonneg)).congr fun _ => by simp only [core, Pi.neg_apply, ← Nat.cast_smul_eq_nsmul ℝ]; at_place; rw [Pi.neg_apply]; ring) ny
  have tops {u} (l : -y ≤ u) : 0 ≤ u + y⁺ := (neg_add_cancel y).ge.trans (add_le_add l (le_posPart y))
  choose D D0 pD parts using fun R => exists_sum (w := w) (s := s) (l := [(C.fast + C.slow) ∘ w.σ, C.fast ∘ w.σ, tips w s, v₀.b, β, b R, (-y)⁺, y⁺, -placeClassProfile w s ⊔ -y + y⁺, -(core w s (spare w s) (depth s) ⊓ y) + y⁺,
    (-(core w s (spare w s) (depth s) ⊓ y))⁺]) <| by
      simp only [List.forall_mem_cons]
      exact ⟨⟨Plain.legs.1.add Plain.legs.2, fun p => add_nonneg (z0 p) (Grand.Chain.z_nonneg _)⟩, ⟨Plain.legs.1, z0⟩, ⟨.tips, lL.2.1⟩, ⟨pv, v₀.low.1.2.1⟩, ⟨pβ, β0⟩, ⟨pb R, b0 R⟩,
        ⟨ny.posPart, posPart_nonneg _⟩, ⟨py.posPart, posPart_nonneg _⟩,
        ⟨(Plain.band.sup ny).add py.posPart, tops le_sup_right⟩, ⟨pW.add py.posPart, tops (neg_le_neg inf_le_right)⟩, ⟨pW.posPart, posPart_nonneg _⟩, nofun⟩
  have target (R E j : ℕ) (m : 0 < j ∧ OnStrip w s k (U + majorant + (R + 1 : ℝ)⁻¹ • V) y (b R) j E a ∧ 0 < E ∧ (1 + cost d 1) ^ 2 * (d + 1) * cost d (d + 1) * g ≤ E) :
      ∀ᶠ H in polars P, ∀ S : Scale X, S.H = H → IsConvex (S.U.1 - (U + majorant)) → IsSaturatedBaseScale w s S →
      letI t := S.fits.family.exact f (spare w s) 1; letI W := (core w s (spare w s) (depth s) ⊓ y)⁺
      (∀ u ∈ [C.fast ∘ w.σ, tips w s, W, letI A := (j : ℝ)⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ + (j : ℝ)⁻¹ • y⁺
        v₀.b + (j : ℝ)⁻¹ • (y⁺ + (-y)⁺) + A + A + 2 • ((j : ℝ)⁻¹ • (-placeClassProfile w s ⊔ -y) + C.fast ∘ w.σ + (2 * (j : ℝ)⁻¹) • y⁺ + b R)], u ∈ Deg S.B) →
      IsConvex (S.U.1 - (R + 1 : ℝ)⁻¹ • V) → b R ∈ Deg S.B → Plain w s S.B → (∃ x ≥ (0 : ℝ), Plain w s (x • S.B.1 - W) ∧ (placeClassProfile w s ⊓ y)⁺ ≤ x • S.B.1) → ∃ (U B : _) (v : (ρ.lined s).Walls (pencils w) K B),
        Suits (ρ.lined s) S (plains w s) K j U (C.fast ∘ w.σ) (core w s (spare w s) (depth s) ⊓ y) (placeClassProfile w s ⊓ y) v ∧
          OnThin (ρ.lined s) S t U B (strip w s y j)⁺ (C.fast ∘ w.σ) g E ((A' + cost d 1 + 3) * a) := by
    have j1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 m.1
    obtain ⟨B₂, v₂, p₂, eq₂, more₂, wall⟩ := ρ.exists_wall sound v₀ ⟨py, ny, pZ⟩ (fun _ _ e => fy (by simp only [e])) (one_pos.trans_le j1)
    obtain ⟨B₁, v₁, p₁, eq₁, more₁, middle⟩ := ρ.exists_middle sound v₂ ⟨py, ny, p₂⟩ (fun _ _ e => fy (by simp only [e])) (one_pos.trans_le j1)
    obtain ⟨B, v, pB, eq, more, lines, mb, inner, killer⟩ := ρ.exists_scale sound (K := K) v₁ (by linarith only [K4]) unit ⟨py, ny, pb R, p₁⟩ (fun _ _ e => fy (by simp only [e])) j1 (b0 R) (fb R)
    replace wall : _ ∈ Deg ⟨B, v.low.2.1⟩ := Fibres.deg_le (H := ⟨B₂, v₂.low.2.1⟩) ⟨1, (v.low.2.1.add v₂.low.2.1).congr (by simp), (more.add more₁).congr (by simp)⟩ wall
    replace more₁ : IsConvex (B₁ - Z) := (more₁.add more₂).congr fun _ => sub_add_sub_cancel ..
    rw [eq₂] at eq₁
    replace middle : _ ∈ Deg ⟨B, v.low.2.1⟩ := Fibres.deg_le (H := ⟨B₁, v₁.low.2.1⟩) ⟨1, (v.low.2.1.add v₁.low.2.1).congr (by simp), more.congr (by simp)⟩ middle
    replace more : IsConvex (B - Z) := (more.add more₁).congr fun _ => sub_add_sub_cancel ..
    rw [eq₁] at eq
    obtain ⟨H, ⟨big, long⟩, thin, smaller, mV, mB⟩ := Frequently.exists <| Frequently.and_eventually m.2.1 <| (eventually_onThin (W := strip w s y j) (ρ.lined s) f raw.exact (exp_pos _).le (zero_le_one.trans a1)
      (Nat.cast_pos.2 m.2.2.1) m.2.2.2 ((pb R).low sound).1 (ρ.old (fb R)) w.grid.first.convex z0 (isConvex_neg_band w s) ⟨fast, old⟩ (fun x m => by
        obtain ⟨x, m, a, e⟩ := raw.classes x m
        exact e ▸ ⟨(C.classes.far.valid a).pull (Basic.pulls w s m), fun r => Exact.Class.pull_pull.trans
          (congrArg (Exact.Class.pull _) (funext fun p => congrArg (Exact.place C.k (-s)) (ρ.factor x m r p)))⟩) (raw.lines ▸ fun _ m => ⟨unit_of_mem m, ρ.line m⟩)
      (fun x m => sub_le_sub inf_le_left ((le_add_of_nonneg_of_le z0 (le_add_of_le_of_nonneg (List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _
        (List.mem_map_of_mem (raw.lines ▸ List.mem_append_left _ (List.mem_map_of_mem m)))) (ends_nonneg _))).trans (le_smul_of_one_le_left (add_nonneg z0 lL.2.1) j1))) fun x m r => by
        obtain ⟨x, m, eq⟩ := raw.walls x m
        have := ρ.thin_eq (s := s) m 1 r
        rw [one_div] at this
        exact List.forall_mem_cons.2 ⟨by rw [(eq _).1, (eq _).1, ← this]; rfl, List.forall_mem_singleton.2 (by rw [(eq _).2, (eq _).2, ← this]; rfl)⟩).and <|
      smaller.and ((has cV).and (has v.low.2.1))
    have pull {u} (c : IsConvex u) := eventually_countable_forall.2 fun r => has (((ρ.lined s).hom r).isPull.convex c)
    filter_upwards [thin, has H.2, pull H.2, has (ρ.Λ.f.hom.isPull.convex ρ.Λ.X₀.isConvex_first)] with _ thin mH dom first
    rintro S rfl fixed heavy base light extra own outer
    obtain ⟨U', new, above, top, -, below⟩ := smaller big S heavy fixed mH
    have cV := cV.const_mul (by positivity : 0 ≤ (R + 1 : ℝ)⁻¹)
    replace new := new.add (u := (R + 1 : ℝ)⁻¹ • V) cV (smul_nonneg (by positivity) V0) (Submodule.smul_mem _ _ mV)
    let S' := bare S new ⟨B, v.low.2.1⟩ mB v.low.2.2.1
    have second : IsSaturatedBaseScale w s (everyLevel S') :=
      isHeavy_of_isConvex (fun u m => ((top u m).add (cV.const_mul (exp_pos (s ^ 2)).le)).congr fun _ => by simp only [S']; at_place; ring)
        (comap.isCountablyGenerated ..) v.low.2 (fun x m => (more.add (walls x m)).congr fun _ => sub_add_sub_cancel ..) (line lines)
    exact ⟨S'.U, B, v, ⟨j1, ⟨fast, fun r p => congrArg₂ min (old r p) (fy (congrArg (C.pr · |>.det) (ρ.base r p)))⟩,
      ⟨z0, inf_le_inf_right _ ((sub_le_self _ (nsmul_nonneg z0 _)).trans (sub_le_self _ (ends_nonneg _)))⟩, eq ▸ base, ⟨own, outer, ρ.plain inner⟩,
      ((wide heavy).add (IsConvex.const_mul S.B.2 (sub_nonneg.2 (le_of_add_le_of_nonneg_left K3 (by positivity))))).congr fun _ => by at_place; ring, fun r => (ρ.plain pB r).smul (by positivity),
      ⟨S'.U.2, new.big.2, ((below.add light).add (IsConvex.const_mul S.U.2 (sub_nonneg.2 K2))).congr fun _ => by simp only [S']; at_place; ring⟩, killer,
      fun r => ⟨(((ρ.lined s).hom r).isPull.deg (dom r) ⟨_, mB⟩).2, (((ρ.lined s).hom r).isPull.deg (dom r) ⟨_, new.deg⟩).2⟩, first⟩,
      Eventually.mono (thin S S' rfl rfl extra (List.forall_mem_cons.2 ⟨raw.heavy heavy, List.forall_mem_singleton.2 (raw.heavy (S := everyLevel S') second)⟩)
        (raw.test _ ▸ long (everyLevel S') rfl (above.congr fun _ => (add_sub_add_right_eq_sub ..).symm) second mb killer middle wall)) fun _ k _ _ _ _ _ x₁ x₂ x₃ x₄ x₅ x₆ => (k x₁ x₂ x₃ x₄ x₅ x₆).mono le_rfl (by nlinarith only [a1, A1'])⟩
  refine ahead sound faster blur ?_
  filter_upwards [scales_polars ((eventually_countable_forall.2 fun R => eventually_countable_forall.2 fun E => eventually_countable_forall.2 fun j =>
    eventually_imp_distrib_left.2 (target R E j)).and (smaller.and (full.and (raw.exact 1 ⟨one_pos, le_rfl⟩)))), scales_any edge, scales_base (Plain.legs (s := s) |>.1.low sound).2,
    scales_base (.of_mem lL), scales_base (pW.low sound).2, scales_polars (has cV), eventually_countable_forall.2 fun R => scales_base ((pD R).low sound).2, scales_base (pZ.low sound).2]
    with S ⟨target, smaller, full, exact⟩ edge mz mL mW mV mD mZ blur fixed heavy
  rw [neg_mem_iff] at mW
  obtain ⟨U', new, above, top, bounded, under⟩ := smaller S.large S heavy fixed ((convex P).polar S.H).2
  obtain ⟨R, light⟩ : ∃ R : ℕ, IsConvex (U'.1 - (R + 1 : ℝ)⁻¹ • V) := new.ample.elim fun x ⟨x0, ample⟩ =>
    ((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))).eventually (eventually_dominates mV x0)).exists.imp
      fun _ k => (IsConvex.add ample k.2).congr fun _ => sub_add_sub_cancel ..
  specialize D0 R; specialize pD R; specialize parts R; specialize mD R; specialize pb R
  generalize D R = D at D0 pD parts mD
  obtain ⟨κ, ⟨κ0, κ1⟩, -, tiny⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (eventually_dominates (S.mem_deg mD) one_pos)).exists
  have plain := (pZ.add .tips).add (pD.smul κ0.le); have cD := (pD.low sound).1.const_mul κ0.le
  have low := plain.mem sound (add_nonneg (add_nonneg v₀.low.2.2.1 lL.2.1) (smul_nonneg κ0.le D0))
  have mem : Z + tips w s + κ • D ∈ Deg S.H := Fibres.deg_le S.mem (add_mem (S.mem_deg (add_mem mZ mL)) (Submodule.smul_mem _ _ (S.mem_deg mD)))
  have weighs {T : Scale X} (e : T.U = U') (count) (low) (c : IsConvex (T.B.1 - (Z + tips w s + κ • D))) : IsSaturatedBaseScale w s T := isHeavy_of_isConvex (e ▸ top) count low
    (fun x m => (((c.add (walls x m)).add lL.1).add cD).congr fun _ => by at_place; ring) (line (((c.add v₀.low.2.1).add cD).congr fun _ => by at_place; ring))
  let T := bare S new ⟨_, low.1⟩ mem low.2.1
  have second : IsSaturatedBaseScale w s T := weighs rfl heavy.1 low (IsConvex.zero.congr fun _ => (sub_self _).symm)
  have legs : κ • pencils w ≤ Z + tips w s + κ • D := by
    have : 0 ≤ ((Five.coords w).map abs).sum := List.sum_nonneg (List.forall_mem_map.2 fun _ _ => abs_nonneg _)
    refine (smul_le_smul_of_nonneg_left (ρ.le.trans (add_comm ..).le) κ0.le).trans ((smul_add ..).trans_le (add_le_add ?_ (smul_le_smul_of_nonneg_left (parts _ (.head _)).1 κ0.le)))
    exact le_add_of_nonneg_of_le v₀.low.2.2.1 ((smul_le_smul_of_nonneg_right (κ1.trans (Real.one_le_exp s0)) this).trans (tips_eq w s).ge)
  have deg {u} (p : Plain w s u) (m) : u ∈ Deg T.B := ⟨κ⁻¹, (low.1.const_mul (inv_pos.2 κ0).le).add (p.low sound).1,
    (((v₀.low.2.1.add lL.1).const_mul (inv_pos.2 κ0).le).add ((parts u m).2.low sound).1).congr fun _ => by simp only [T]; at_place; field_simp; ring⟩
  have dz := deg Plain.legs.1 (by repeat constructor); have dL := deg .tips (by repeat constructor); have dy := deg py.posPart (by repeat constructor)
  have dW : (core w s (spare w s) (depth s) ⊓ y)⁺ ∈ Deg T.B := mem_of_eq_of_mem ((eq_add_of_sub_eq' (posPart_sub_negPart _)).trans (sub_neg_eq_add ..).symm)
    (sub_mem (deg pW.posPart (by repeat constructor)) ((add_mem_cancel_right dy).1 (deg (pW.add py.posPart) (by repeat constructor))))
  obtain ⟨least, blur⟩ := blur T rfl above ⟨new.low, bounded⟩ second plain <| have part := parts β (by repeat constructor)
    ⟨κ, κ0, le_add_of_nonneg_of_le (add_nonneg v₀.low.2.2.1 lL.2.1) (smul_le_smul_of_nonneg_left part.1 κ0.le),
      ((v₀.low.2.1.add lL.1).add ((part.2.low sound).1.const_mul κ0.le)).congr fun _ => by simp only [T]; at_place; ring, legs⟩
  have both {u} (m : u ∈ S.base) (le : u ∈ Icc 0 (C.fast ∘ w.σ + tips w s)) (du : u ∈ Deg T.B) := descent new (B := ⟨_, low.1⟩) mem low.2.1 heavy.1 (zero_le_one.trans a1) (by
    obtain ⟨x, x0, k⟩ := heavy.low.2.2
    refine ⟨κ / (x + 1), by positivity, (k.smul (by positivity : 0 ≤ κ / (x + 1))).mono ((smul_sub ..).trans_le (sub_le_sub_right ?_ _))⟩
    exact le_of_eq_of_le (by module) ((smul_le_smul_of_nonneg_left legs (by positivity : 0 ≤ x / (x + 1))).trans (smul_le_of_le_one_left low.2.1 (div_le_one_of_le₀ (by simp) (by positivity)))))
    (full T rfl new.low second) ⟨mW, add_mem mz mL, m⟩ le dW du fun ν p => Small.on (fun _ _ => False.elim) (edge (enlargedScale S new ⟨_, low.1⟩ mem low.2.1 p) rfl rfl above
      (weighs rfl heavy.1 (add_mem low ((X.lows _).smul_mem p.le heavy.low)) ((IsConvex.const_mul S.B.2 p.le).congr fun _ => (add_sub_cancel_left ..).symm)))
      (S.fits.family.inf_mem mW (add_mem mz mL)) 1 ((posPart_mono (inf_le_inf_right _ inf_le_left)).trans (one_smul ..).ge)
  have more {t u W} (k : OnBoth T t u W (A' * a)) : OnBoth T t u W ((A' + cost d 1 + 3) * a) := Eventually.mono k fun _ k => Family.mono k (by nlinarith only [a1, k1]) fun _ => le_rfl
  obtain ⟨E, main, large⟩ := ((main (ρ.lined s) (S := T) heavy.1 (by nlinarith only [a1, k1, A1']) c1 (add_mem dz dL)
    (raw.test T ▸ raw.abs_value_le_mul_size_of_isThick second (exact ⟨S.lim, fun _ => ((convex P).polar S.H).2⟩)) (more (both (add_mem mz mL) ⟨add_nonneg z0 lL.2.1, le_rfl⟩ (add_mem dz dL)))
    (more (both mL ⟨lL.2.1, le_add_of_nonneg_left z0⟩ dL)) blur).and ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + cost d 1) ^ 2 * (d + 1) * cost d (d + 1) * g)))).exists
  obtain ⟨j, on, deep⟩ := ((long R E large.1).and_eventually (eventually_gt_atTop least)).exists
  replace target := target R E j ⟨by omega, on, large⟩ T rfl above second
  simp only [List.forall_mem_cons, raw.test] at target
  have dA := add_mem (add_mem (Submodule.smul_mem _ (j : ℝ)⁻¹ ((add_mem_cancel_right dy).1 (deg ((Plain.band.sup ny).add py.posPart) (by repeat constructor)))) dz)
    (Submodule.smul_mem _ (j : ℝ)⁻¹ dy)
  obtain ⟨_, _, _, suits, thin⟩ := target ⟨dz, dL, dW, add_mem (add_mem (add_mem (add_mem (deg pv (by repeat constructor)) (Submodule.smul_mem _ _ (add_mem dy (deg ny.posPart (by repeat constructor))))) dA) dA)
    (nsmul_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _
    ((add_mem_cancel_right dy).1 (deg ((Plain.band.sup ny).add py.posPart) (by repeat constructor)))) dz) (Submodule.smul_mem _ _ dy)) (deg pb (by repeat constructor))) 2), nofun⟩ light (deg pb (by repeat constructor)) plain
    ⟨κ⁻¹, (inv_pos.2 κ0).le, ((((pZ.add .tips).smul (inv_pos.2 κ0).le).add (parts (-(core w s (spare w s) (depth s) ⊓ y))⁺ (by repeat constructor)).2).add pW).congr fun p => by
      generalize core w s (spare w s) (depth s) ⊓ y = W
      rw [← sub_add_cancel W⁺ W⁻, posPart_sub_negPart, posPart_neg]; simp only [T, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; field_simp; ring,
      (posPart_mono inf_le_right).trans ((le_inv_smul_iff_of_pos κ0).2 (le_add_of_nonneg_of_le (add_nonneg v₀.low.2.2.1 lL.2.1)
        (smul_le_smul_of_nonneg_left (parts y⁺ (by repeat constructor)).1 κ0.le)))⟩
  obtain ⟨x, final, x0, dom⟩ := ((main suits (strip_le deep) thin).and (eventually_dom (F := S.fits.family) (S.posPart mW) (by positivity : 0 < q⁻¹))).exists
  exact ⟨x, x0, deep_mono (Short.deep_shorter (X := X') (h := S.fits.family.h) (Boundary.deep_more final (by positivity) (.of_forall fun i => ⟨(T.fits.family.ample i).nef,
    (((under.add S.U.2).add (IsConvex.const_mul S.U.2 (sub_nonneg.2 K2))).add (((((below S.B (heavy.factor · · |>.2)).add (wide heavy)).add tiny).add
      (IsConvex.const_mul S.B.2 (sub_nonneg.2 K3))).const_mul (S.pos i).le)).congr fun p => by
        change _ = K * (S.U.1 p + S.N i * S.B.1 p) - (U'.1 p + S.N i * (Z + tips w s + κ • D) p); at_place; ring⟩)) K1 frames (fun _ => blur.1.2.1) S.fits.family.ample
    (fun i => forall_mem_singleton.2 ⟨smul_nonneg (S.pos i).le (smul_nonneg x0.le (posPart_nonneg _)), dom.deg i, rfl, dom i⟩) (by positivity))
    (by grw [← le_max_left]; linarith only)⟩

end FormsAsCovers.Summit.Far.Long
