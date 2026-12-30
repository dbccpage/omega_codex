import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.RectangularBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Main

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Boxes (Surface Cross Sheet onSheets)
open scoped ENNReal NNReal

variable {K F P I E T : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Algebra ℚ F] {S : Surface K F P} {D₀ : S.Excess} {r : ℕ} {Q : Set Site} (b : Blocks Q)
  (part : Fin 3 → Option T) (J : Type)

open _root_.FormsAsCovers.Summit.Far.Line Lift.Worlds
open Grand.Limit (Divisors)

variable {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' N L : ℕ} [NeZero d'] {Y : Summit.Model P₁ d} {Y' : Summit.Model P₂ d'}
  {g : Line.Product ι Y Y'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} (fits : g.lines.Fits H H') (a : ℕ → ℝ) {C : ℝ} {c : ℝ≥0}

set_option maxHeartbeats 800000 in
variable (κ r D₀) in
theorem exists_piece_le (p : HasRounds ι d d' L N C) (pos : 0 ≤ C) (far : (Lift.numbers d').N < L ∧ L ≤ N) (c0 : 0 < (c : ℝ)) (i j : ℕ) (y) : ∃ A : ℝ≥0,
    ∀ ⦃f⦄ ⦃X : Cross S f⦄ ⦃M : ℕ⦄ ⦃ε⦄ (low : Letters (Lift.Sym (Y'.self.all.rich H')) I E X.degrees Q), 4 * (r + 1) ^ 2 ≤ M → S.dot X.A X.A ≤ M → ε ∈ Set.Ioc 0 1 →
      ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, ∀ (B : Sheet S r D₀) (π : Line.Pairing κ I E N L fits X.degrees Q a c ε) (w : κ → T → ℤ) ⦃U Z Z'⦄, X.Piece B k n 0 Z Z' →
        π.low.ring = low.ring → (layout part).arrows (.range' i j) ⊆ U → (∀ x ∈ π.𝓓, X.top B 0 ≤ (X.bot B k n 0).comap (B.φ x)) →
          |onSheets (π.low.setup J b part) (ruleOf π.near w) i j U y B Z Z' - onSheets (π.top.setup J b part) (ruleOf π.far w) i j U y B Z Z'| ≤
            A * (ε * (M ^ 3 * n ^ 2 * B.rows.u)) := by
  obtain ⟨A, main⟩ := Line.Pairing.exists_gauge_le κ fits a b part J p pos far c0 i j y
  refine ⟨A * 13, fun f X M ε low big dot mem => ?_⟩
  filter_upwards [eventually_gt_atTop 0, (Finset.range (i + j)).powerset.insertNone.eventually_all.2 fun o _ => eventually_roomy D₀ X (tame_rings low b o) big dot mem]
    with k k0 all n le B π w U Z Z' piece ring sub dead
  have := B.rows.pos; have := mem.1; have := k0.trans_le le; have : 0 < M := big.trans_lt' (by positivity)
  obtain ⟨e, eq⟩ : ∃ e : ℝ≥0, e = ε * (M ^ 3 * n ^ 2 * B.rows.u) := ⟨.mk _ (by positivity), rfl⟩
  have e0 : 0 < e := NNReal.coe_pos.1 (by rw [eq]; positivity)
  have x : (rectangle X B k n).Between Z := ⟨piece.lo.trans piece.le, piece.hi.trans (hi_rectangle X B).ge, fun m _ v => piece.stable.1 m ⟨_, v, rfl⟩⟩
  have hi : x.sub.hi = Z := (rectangle X B k n).mono.directed_le.iSup_inf_eq.symm.trans (inf_eq_right.2 x.hi)
  have z : x.sub.Between Z' := ⟨piece.lo, piece.le.trans hi.ge, fun m _ v => piece.stable.2 m ⟨_, v, rfl⟩⟩
  have key (L : Letters (Lift.Sym (Y'.self.all.rich H')) I E X.degrees Q) (R) : onSheets (L.setup J b part) R i j U y B Z Z' = L.gauge z.quot b part J R i j U y :=
    (congrArg (onSheets (L.setup J b part) R i j U y B · Z') hi.symm).trans <| Boxes.gaugeOf_eq _ _ _ _ _ <|
      ((Gauge.closure_left ..).trans (Gauge.closure_right ..)).symm.trans_ne (pair_ne (z.quot.pair ((L.setup J b part).rings (.Ico i (i + j))).tame))
  rw [key, key, ← eq]
  refine (main π w (M := z.quot) (e := 13 * e) (by positivity) sub ⟨?_, fun a m _ v => piece.lo (dead a m (piece.hi (hi.le v)))⟩
    (holdsOnQuotients_of_roomy π.low b (e := 3 * e) (p := 4 * e + 3 * e) (le_of_eq (by ring)) (fun o m => ring ▸ ((all o m n le B e eq).2.sub x).quot z) _ _)).trans_eq (by push_cast; ring)
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) ((Gauge.mono_left _ inf_le_left).trans (all none (by simp) n le B e eq).1)) mem.1.le).trans
    (by push_cast; linarith only [eq, e.coe_nonneg])

end FormsAsCovers.Summit.Far.Cone
