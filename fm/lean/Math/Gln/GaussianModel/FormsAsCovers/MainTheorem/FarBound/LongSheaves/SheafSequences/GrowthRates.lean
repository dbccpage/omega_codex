import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.CornersInWindow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.IteratedAveraging.FiltrationSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.AnnihilatingPowers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Cuts
open Filter Main Fibres Joint
open Short (Rig Pick cone_congr polarisationWithoutLines)
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : FactorWithLines C.pr C.total X} {mid : P → P} {H : (convex P).Convex} {H₀ : (convex P₀).Convex}
  {s : ℚ} {ρ : Rig w s} {φ : Grand.Exponent (Graph.base G.n)} {guides : Finset (Option ℝ)} {x : Far.Steady.FlatGeometry ι X₀ turn mid ρ φ guides} {pick : Pick w}
  {W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)} (U : Line.Widths ι d₀ d) (L : Line.Levels x.R.along.lines H₀ H) {g : Line.Levels x.R.along.lines H₀ H}
  {L₀ : ℕ → Line.Levels x.R.along.lines H₀ H} {l j r γ n c N : ℕ} {m : ℕ → ℕ} {t y K : ℝ} {Z D b : P → ℝ}

theorem stretch_zero (f : Line.Product ι X₀ X) (r p) : f.stretch r (f.lines.zero p) = f.lines.zero p := by
  change f.stretch r (f.pair p 0) = f.pair p 0
  simp only [Line.Product.stretch, f.fst_pair, f.υ_pair, Pi.zero_apply, mul_zero]; rfl

set_option maxHeartbeats 800000 in
variable (x l) in
theorem off_le : ∃ c : ℕ, ρ.b.z + off x l ≤ c • (x.S.link ⊤).pull ((x.foot.crosses x.S.upon.base).cross 1).A := by
  have := Far.Supply.exists_poles x.foot (x.S.link ⊤) l
  simp only [← x.S.blank_ord ⊤] at this
  exact this.imp fun _ => (congrArg (· + off x l) x.leads.cuts.fast).trans_le

set_option maxHeartbeats 1200000 in
theorem exists_stepSystem (two : 2 ≤ d) (card : w.spare.length + w.l.length = Fintype.card ι) (deep : 4 * (l + x.T.K) ≤ j)
    (chosen : Chosen x.R W (B x l) (D₀ x l j) (strip w s (flat w s φ) j) r (4 ^ γ) t H Z D b) (pos : 0 < y) (dyadic : ∃ q : ℚ, q = 4 ^ γ * y ∧ q ≤ 1) (convex : IsConvex ρ.b.Z)
    (h : Short.IsApt x.R.toFooted H.1 Z ((4 ^ γ * y * 2⁻¹) • (strip w s (flat w s φ) j)⁺) ∅ N ρ.b fun i => (4 ^ γ * y) • (Ω x l j i)⁺)
    {E : Short.Sequence X H.1 Z ((4 ^ γ * y * 2⁻¹) • (strip w s (flat w s φ) j)⁺) ∅ K} (long : E.IsLong (C.fast ∘ w.σ) b) (wide : 1 ≤ Layers.slight d * K)
    (scale : ∀ i, (4 ^ (n + d + 1) * 2 ^ m i : ℝ) = 4 ^ γ * 4 ^ E.n i) (room : 1 ≤ c ∧ ∀ i, 4 * U.N * (2 ^ m i * c) ≤ 4 ^ E.n i)
    (low : ∀ i, W.IsLow D (fun k => (4 ^ (n + d + 1) * 2 ^ m i : ℝ) • y • (Ω x l j k)⁺) (8 * t) U.z g n (m i) (L₀ i)) {𝒜 : ℕ → Set (P → ℝ)} {u : ℕ → P → ℝ}
    (borne : ∀ i, ∀ v ∈ insert (u i) (𝒜 i), IsAdmissibleTwist x l b (2 * 4 ^ E.n i) v) (large : ∀ i, (4 ^ E.n i : ℝ) • (ρ.b.z + off x l) ≤ u i) :
    ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ k : ℕ, ∃ stepSystem : StepParameters E, stepSystem.AdmitLadders x.R 𝒜 ∧ ∀ ⦃base⦄ ⦃I : Type⦄ [Countable I] ⦃𝓵⦄ ⦃ψ : I → ℕ × ℕ⦄ (F : Feet x.R stepSystem 𝓵 ψ base) (z : F.Rungs), F.θ = θ →
      (∀ i, (F.foot i).1 + (F.u + 1 : ℝ) • (E.h (ψ i).2).1 ≤ (k : ℝ) • (E.h (ψ i).2).1) → End.IsSupplied x W U L 𝓵 z.M (fun i => F.rung i (F.Φ i 0)) (z.sub · 0)
        (fun i => z.kernel (u (ψ i).2) i) (fun i => L₀ (ψ i).2) l (fun i => 2 ^ m (ψ i).2) fun i => 2 ^ m (ψ i).2 * c := by
  intro θ narrow most
  obtain ⟨q, eq, q1⟩ := dyadic
  have q0 : (0 : ℝ) < q := by rw [eq]; positivity
  replace q1 : (q : ℝ) ≤ 1 := mod_cast q1
  have cv {D} (m : D ∈ x.R.map.base.cone) := x.R.map.base.convex m
  have up {D} (m : D ∈ x.R.map.base.cone) := (x.R.mem_cone.1 m).2
  have both := add_mem (fast_mem x) (off_mem x l).1
  have less : b - (ρ.b.z + off x l) ∈ x.R.map.base.cone := cone_congr (add_mem chosen.long (off_mem x l).2)
  have above : IsConvex (Z - b) := let ⟨_, _, _, _, a, k⟩ := chosen.above
    Boxes.isConvex_congr (Boxes.isConvex_add₂ (cv (add_mem k (add_mem a chosen.extra.1))) (Boxes.isConvex_add₂ convex (Boxes.isConvex_smul (Global.convex_tips x.R.along.toProduct) (4 ^ γ))))
  have dom {D} (a : IsConvex D) (k : IsConvex (b - D)) : (Summit.convex P).Dominates ((1 : ℝ) • Z) D :=
    ⟨Boxes.isConvex_congr (V := (1 : ℝ) • Z + D) (Boxes.isConvex_add₂ (Boxes.isConvex_add₂ above k) (Boxes.isConvex_add₂ a a)), Boxes.isConvex_congr (V := (1 : ℝ) • Z - D) (Boxes.isConvex_add₂ above k)⟩
  have inside {p} (k : 0 < ((4 ^ γ * y * 2⁻¹) • (strip w s (flat w s φ) j)⁺) p) (i) : 0 < cut x l i p :=
    have k := posPart_pos_iff.1 ((mul_pos_iff_of_pos_left (by positivity)).1 k)
    (mul_pos_iff_of_pos_left two_pos).1 (k.trans_le (strip_le x card deep k (some i)))
  have under i : (4 ^ γ * y * 2⁻¹) • (strip w s (flat w s φ) j)⁺ ≤ (q : ℝ) • (cut x l i)⁺ := by rw [mul_smul, ← eq]; exact smul_le_smul_of_nonneg_left (le x card deep (some i)) q0.le
  have bears := @fun ε T => eventually_bears (ε := ε) (z := ρ.b.z) (O := off x l) h (ρ.eq.1 ▸ long) wide (up (fast_mem x)) (up (off_mem x l).1)
    (fun p k => (Finset.sum_apply ..).trans (Finset.sum_eq_zero fun i _ => negPart_eq_zero.2 (inside k i).le)) zero_le_one (by
      simp only [List.forall_mem_cons]
      exact ⟨dom (cv (fast_mem x)) (cv (cone_congr (add_mem less (off_mem x l).1))), dom (cv (cone_congr (add_mem less both))) ((sub_self b).symm ▸ .zero),
        dom (cv (off_mem x l).1) (cv (cone_congr (add_mem less (fast_mem x)))), nofun⟩) T
  have carried {S v} (k : IsAdmissibleTwist x l b S v) : Far.Supply.IsCarried x.R.map.base (ρ.b.z + off x l) b S v := ⟨k.mem, k.le, k.less⟩
  have key := Far.Supply.exists_stepSystem x W U L (θ := θ) (E := E) (Λ := ρ.b.z + off x l) (b := b) (𝒜 := 𝒜) (v := u) (L₀ := L₀) (depth := l) (wall := (2 ^ m ·)) (width := (2 ^ m · * c)) two h
    ⟨both, less, above, add_le_add le_rfl (core_le x l), off_le x l, fun T ε ε0 => (bears ε (3 * T) ε0).mono fun i h A k => h A (cv k.mem)
      ⟨up k.mem, k.le.trans (smul_le_smul_of_nonneg_right (by gcongr; omega) (up both))⟩
      (cv (cone_congr (add_mem k.less (x.R.map.base.cone.smul_mem (r := (3 * T * 4 ^ E.n i : ℝ)) (by positivity) (fast_mem x)))))⟩
    ((under (.inl false)).trans (smul_le_of_le_one_left (posPart_nonneg _) q1))
    (fun i v k => carried (borne i v k)) large room.2 ⟨4 ^ (n + d + 1), fun i => ?_⟩ fun i f mem => ?_
  · exact (key narrow most).imp fun _ => .imp_right fun h a I _ l ψ => @h a I l ψ
  · have one : 0 < U.N := by have := U.le; omega
    have short : 2 ^ m i * c ≤ 4 ^ E.n i := (Nat.le_mul_of_pos_left _ (by omega)).trans (room.2 i)
    exact ⟨(Nat.le_mul_of_pos_right _ room.1).trans short, (Nat.le_mul_of_pos_left _ (pow_pos four_pos γ)).trans_eq (mod_cast (scale i).symm), short.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  obtain ⟨g, val, range⟩ := (low i).kill
  obtain ⟨k, rfl⟩ := range.le mem
  have same p : (g k).1 p = q * 4 ^ E.n i * (Ω x l j k (x.R.along.stretch (2 ^ (-m i : ℤ)) p))⁺ := by
    rw [val, scale, eq]; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.posPart_apply]; ring
  refine ⟨g k, q, k.getD (.inl false), rfl, fun p => (mul_nonneg (by positivity) (posPart_nonneg _)).trans (same p).ge, ⟨q0.le, q1⟩, fun p => ?_, under _⟩
  rw [same, stretch_zero x.R.along.toProduct]
  refine mul_le_mul_of_nonneg_left (le_sup_of_le_left ?_) (by positivity)
  cases k; swap; · exact le_rfl
  exact (sub_eq_self.2 (mul_eq_zero_of_right _ (by simp [Global.tips, x.R.along.lines.υ_zero]))).ge

end FormsAsCovers.Summit.Far.Long.Cuts
