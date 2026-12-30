import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ProjectionFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open Grand Grand.Limit Filter Topology
open FormsAsCovers.Graph (Meets)

variable {P₀ P P' : Type} [Meets 1 P₀] {d e : ℕ} [Meets d P] [Divisors P'] {W : Counted P} {A : W.Atlas} {Δ R : Val W.E → ℝ} {h g : P' → ℝ} {v w : ℕ → P' → ℝ}

variable (A Δ) in
def IsCharted : Prop := ∀ᶠ n in atTop, ∃ Q, IsPolytope Q ∧ (fun G => Q (G.comp (A.piece n).V.subtype.toAddMonoidHom)) = Δ

theorem IsCharted.polytope (h : IsCharted A Δ) : IsPolytope Δ := let ⟨_, _, q, e⟩ := h.exists; e ▸ q.comp _

theorem IsCharted.add (h : IsCharted A Δ) (k : IsCharted A R) : IsCharted A (Δ + R) := (h.and k).mono fun _ ⟨⟨_, p, a⟩, _, q, b⟩ => ⟨_, p.add q, a ▸ b ▸ rfl⟩

theorem IsCharted.convex (h : IsCharted A Δ) (Y : A.Places P') : IsConvex (Δ <| Y.val ·) := let ⟨n, _, q, e⟩ := h.exists; e ▸ Y.model.isConvex (n := n) q

theorem IsCharted.vol (h : IsCharted A Δ) (Y : A.Places P') : Y.model.vol (Δ <| Y.val ·) = W.numbers.num (.of Δ ^ (d + 1)) / (d + 1).factorial :=
  let ⟨n, _, q, e⟩ := h.exists; e ▸ Y.vol_num (m := n) q

structure Nears (X : Model P' e) (h : P' → ℝ) (v : ℕ → P' → ℝ) : Prop where
  convex : IsConvex h
  terms (n : ℕ) : IsConvex (v n)
  lim : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ p, |v n p - h p| ≤ δ * X.weak p

theorem Nears.add {X : Model P' e} (a : Nears X h v) (b : Nears X g w) : Nears X (h + g) (v + w) := ⟨a.1.plus b.1, fun n => (a.2 n).plus (b.2 n), fun δ z =>
  ((a.3 _ (half_pos z)).and (b.3 _ (half_pos z))).mono fun n l p => by dsimp; grw [add_sub_add_comm, abs_add_le, l.1, l.2]; linarith⟩

theorem Nears.tendsto {X : Model P' e} (a : Nears X h v) : Tendsto (X.vol <| v ·) atTop (𝓝 (X.vol h)) := X.tendsto_weakly a.1 fun δ z => (a.3 δ z).mono fun n l => ⟨a.2 n, l⟩

theorem Nears.pull {M : Model P₀ 2} {X : Model P' e} {pull D x} (a : Nears M D x) (g : M.Hom X pull) : Nears X (pull D) (pull <| x ·) := by
  obtain ⟨C, C0, le⟩ := g.weak
  refine ⟨g.isPull.convex a.1, (g.isPull.convex <| a.2 ·), fun δ z => (a.3 _ (div_pos z C0)).mono fun n l p => ?_⟩
  obtain ⟨q, e⟩ | e := g.isPull.apply p
  · grw [e, e, l, ← e M.weak, le]; exact le_of_eq (by field)
  · simpa [e] using (mul_pos z (X.weak_pos p)).le

theorem exists_nears (Y : A.Places P') (c : IsConvex h) : ∃ Δ : ℕ → _, (∀ n, IsCharted A (Δ n)) ∧ Nears Y.model h fun n => (Δ n <| Y.val ·) := by
  choose m Q q l using fun n : ℕ => Y.dense c (1 / (n + 1)) (by positivity)
  have charted (n) : IsCharted A fun G => Q n (G.comp (A.piece (m n)).V.subtype.toAddMonoidHom) :=
    (eventually_ge_atTop (m n)).mono fun _ l => ⟨_, (q n).comp (Submodule.inclusion (A.mono l)).toAddMonoidHom, rfl⟩
  exact ⟨_, charted, c, (charted · |>.convex Y), fun δ z => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).mono fun n k p =>
    (l n p).trans (mul_le_mul_of_nonneg_right k (Y.model.weak_pos p).le)⟩

theorem projects_of {W₀ : Counted P₀} {A₀ : W₀.Atlas} (Y : A.Places P') {pull} (g : A₀.model.Hom Y.model pull) {f : W₀.E →+ W.E}
    (mem : ∀ n, ∀ ψ ∈ (A₀.piece n).V, f ψ ∈ (A.piece n).V) (val : ∀ ψ, (Y.val · (f ψ)) = pull (W₀.val · ψ)) (covers : Summit.Square.Covers W.numbers W₀.numbers f)
    (big : ∃ D, IsConvex D ∧ ∃ c > 0, ∀ b : ℕ, c * b ^ 2 ≤ Y.model.vol (Y.model.first + (b : ℝ) • pull D)) : Projects Y.model g.isPull.linear := by
  obtain ⟨m, dim⟩ := Nat.exists_eq_add_of_le' covers.le
  have mixed (D E : P₀ → ℝ) : A₀.model.vol (D + E) - (A₀.model.vol D + A₀.model.vol E) = dot D E := by simp [volume_eq, dot_comm E D]; ring
  have poly {Δ} (q : IsCharted A Δ) : ∃ u, ∀ ⦃R S⦄, IsCharted A₀ R → IsCharted A₀ S →
      second Y.model g.isPull.linear (Δ <| Y.val ·) (R <| W₀.val ·) (S <| W₀.val ·) = u * dot (R <| W₀.val ·) (S <| W₀.val ·) := by
    obtain ⟨c, e⟩ := covers.exists_eq (Summit.Square.pow_mem_degree (GaussianTensorProducts.Product.Transfer.free_of q.polytope) m) (by omega)
    have vol {R} (k : IsCharted A₀ R) : Y.model.vol ((Δ <| Y.val ·) + pull (R <| W₀.val ·)) = Y.model.vol (Δ <| Y.val ·) +
        ((m + 2) * W.numbers.num (Chow.map f (.of R) * .of Δ ^ (m + 1)) + (m + 2).choose 2 * c * (2 * A₀.model.vol (R <| W₀.val ·))) / (d + 1).factorial := by
      have r := k.polytope
      have up : IsCharted A fun G => R (G.comp f) := k.mono fun n ⟨_, q, e⟩ =>
        ⟨_, q.comp ((f.comp (A₀.piece n).V.subtype.toAddMonoidHom).codRestrict _ fun ψ => mem n _ ψ.2), e ▸ rfl⟩
      have eq : pull (R <| W₀.val ·) = fun p => R ((Y.val p).comp f) := funext fun p => by
        obtain ⟨q, e⟩ | e := g.isPull.apply p
        · exact (e _).trans (congrArg R (AddMonoidHom.ext fun ψ => ((congrFun (val ψ) p).trans (e _)).symm))
        rw [e, show (Y.val p).comp f = 0 from AddMonoidHom.ext fun ψ => (congrFun (val ψ) p).trans (e _)]
        obtain ⟨t, ne, rfl⟩ := r; simp
      obtain ⟨x, cube⟩ := exists_cube (Chow.map f (.of R)) (.of Δ) m
      have pow (z : Chow W.E) : z ^ (d + 1) = z ^ (m + 2) := congrArg _ dim
      refine (congrArg (Y.model.vol <| _ + ·) eq).trans (((q.add up).vol Y).trans ?_)
      rw [q.vol Y, show A₀.model.vol (R <| W₀.val ·) = _ from k.vol A₀.places, Chow.of_add q.polytope.toric (r.comp _).toric, ← Chow.map_of _ r.toric, pow, pow, cube, map_add,
        map_add, map_add, covers.vanish (GaussianTensorProducts.Product.Transfer.free_of r), map_nsmul, map_nsmul, ← map_pow, e]
      simp; ring
    refine ⟨(m + 2).choose 2 * 2 * c / (d + 1).factorial, fun R S r s => congr($(vol (r.add s)) + Y.model.vol (Δ <| Y.val ·) - ($(vol r) + $(vol s))).trans ?_⟩
    rw [Chow.of_add r.polytope.toric s.polytope.toric, show ((R + S) <| W₀.val ·) = (R <| W₀.val ·) + (S <| W₀.val ·) from rfl, ← mixed]
    simp only [map_add, add_mul]; ring
  have first := A₀.model.isBig_first
  have pos : 0 < dot A₀.model.first A₀.model.first := by linarith [first.3.trans_eq (volume_eq A₀.model.first)]
  have rank {h} (c : IsConvex h) : ∃ u, ∀ ⦃D E⦄, IsConvex D → IsConvex E → second Y.model g.isPull.linear h D E = u * dot D E := by
    refine ⟨second Y.model g.isPull.linear h A₀.model.first A₀.model.first / dot A₀.model.first A₀.model.first, fun D E a b => ?_⟩
    obtain ⟨⟨Δ, q, c⟩, ⟨R, r, a⟩, ⟨S, s, b⟩, T, t, f⟩ :=
      And.intro (exists_nears Y c) (And.intro (exists_nears A₀.places a) (And.intro (exists_nears A₀.places b) (exists_nears A₀.places first.1)))
    have up {D x} (a : Nears A₀.model D x) := (c.add (a.pull g)).tendsto
    have lim {D E x y} (a : Nears A₀.model D x) (b : Nears A₀.model E y) := ((up (a.add b)).add c.tendsto).sub ((up a).add (up b))
    have low {D E x y} (a : Nears A₀.model D x) (b : Nears A₀.model E y) : Tendsto (fun n => dot (x n) (y n)) atTop (𝓝 (dot D E)) := by
      simpa only [Pi.add_apply, mixed] using (a.add b).tendsto.sub (a.tendsto.add b.tendsto)
    rw [div_mul_eq_mul_div, eq_div_iff pos.ne']
    refine tendsto_nhds_unique ((lim a b).mul (low f f)) (((lim f f).mul (low a b)).congr fun n => ?_)
    obtain ⟨u, e⟩ := poly (q n)
    exact (congrArg (· * _) (e (t n) (t n))).trans ((mul_right_comm ..).trans (congrArg (· * _) (e (r n) (s n))).symm)
  obtain ⟨D, convex, c, c0, large⟩ := big
  refine ⟨g.isPull.convex, rank, by_contra fun no => ?_⟩
  have slow (n : ℕ) : Y.model.vol (Y.model.first + ((2 ^ n : ℕ) : ℝ) • pull D) ≤ 2 ^ n * Y.model.vol (Y.model.first + pull D) := by
    induction n with
    | zero => simp
    | succ n k =>
      have := not_lt.1 fun p => no ⟨_, _, Y.model.isConvex_first, Divisors.smul_mem (2 ^ n : ℕ).cast_nonneg convex, p⟩
      rw [second, ← add_smul, map_smul, map_smul, ← Nat.cast_add, ← Nat.two_pow_succ] at this
      rw [pow_succ (2 : ℝ)]; linarith! [Y.model.isBig_first.3]
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt (Y.model.vol (Y.model.first + pull D) / c) one_lt_two
  have := (large (2 ^ n)).trans (slow n)
  push_cast at this
  linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ c0).1 l) (pow_pos (two_pos (α := ℝ)) n)]

end FormsAsCovers.Summit.Far.Wild.Base
