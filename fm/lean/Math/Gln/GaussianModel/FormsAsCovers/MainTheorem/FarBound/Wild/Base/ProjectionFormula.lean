import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SurfaceBundle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open Grand Grand.Limit Filter Topology MeasureTheory
open FormsAsCovers.Graph (Meets IsPoly weak)

variable {P₀ P : Type} [Meets 1 P₀] {d : ℕ} {D E : P₀ → ℝ} {h : P → ℝ}

theorem exists_linear {l : (P₀ → ℝ) → ℝ} (add : ∀ ⦃D E⦄, IsConvex D → IsConvex E → l (D + E) = l D + l E)
    (low : ∀ ⦃D⦄, IsConvex D → ∃ c, ∀ t ≥ (0 : ℝ), c * t ^ 2 ≤ l (t • D)) : ∃ f : (P₀ → ℝ) →ₗ[ℝ] ℝ, ∀ ⦃D⦄, IsConvex D → 0 ≤ f D ∧ f D = l D := by
  have zero : l 0 = 0 := by simpa using add convex_zero convex_zero
  have nat {D} (c : IsConvex D) (n : ℕ) : l ((n : ℝ) • D) = n * l D := n.rec (by simpa) fun n i => by
    rw [Nat.cast_succ, add_smul, one_smul, add (Divisors.smul_mem n.cast_nonneg c) c, i, add_one_mul]
  have pos {D} (c : IsConvex D) : 0 ≤ l D := let ⟨b, k⟩ := low c
    le_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat b) <| (eventually_gt_atTop 0).mono fun n p => by
      have z : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
      grw [← smul_inv_smul₀ (inv_pos.1 z).ne' D, nat (Divisors.smul_mem z.le c), ← k _ z.le]; exact le_of_eq (by field)
  have le {D t} (c : IsConvex D) (p : 0 ≤ t) : t * l D ≤ l (t • D) :=
    le_of_tendsto (((tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).mul_const _) <| (eventually_gt_atTop 0).mono fun n z => by
      have k := Divisors.smul_mem (sub_nonneg.2 (Nat.floor_le (mul_nonneg p n.cast_nonneg))) c
      have := add k (Divisors.smul_mem ⌊t * n⌋₊.cast_nonneg c)
      rw [nat c, show _ + _ = (n : ℝ) • t • D by module, nat (Divisors.smul_mem p c)] at this
      rw [Function.comp_apply, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]; linarith [pos k]
  have smul {D t} (c : IsConvex D) (p : 0 ≤ t) : l (t • D) = t * l D := (le c p).antisymm' <| p.eq_or_lt.elim (by rintro rfl; simp [zero]) fun z =>
    (inv_mul_le_iff₀ z).1 ((le (Divisors.smul_mem p c) (inv_nonneg.2 p)).trans_eq (by rw [inv_smul_smul₀ z.ne']))
  let Γ : Submodule ℝ ((P₀ → ℝ) × ℝ) :=
    { carrier := {(D - E, l D - l E) | (D) (E) (_ : IsConvex D) (_ : IsConvex E)}
      zero_mem' := ⟨0, 0, convex_zero, convex_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩
        exact ⟨_, _, a.plus c, b.plus d, by rw [add a c, add b d, add_sub_add_comm, add_sub_add_comm]; rfl⟩
      smul_mem' := by
        rintro t _ ⟨_, _, a, b, rfl⟩
        obtain p | p := le_total 0 t
        · exact ⟨_, _, Divisors.smul_mem p a, Divisors.smul_mem p b, by simp [smul, *, smul_sub, mul_sub]⟩
        rw [← neg_nonneg] at p
        exact ⟨_, _, Divisors.smul_mem p b, Divisors.smul_mem p a, by rw [smul a p, smul b p]; exact Prod.ext (by dsimp; module) (by dsimp; ring)⟩ }
  obtain ⟨f, ne, ker⟩ := Γ.exists_le_ker_of_notMem (v := (0, 1)) fun ⟨_, _, _, _, e⟩ => by simp [sub_eq_zero.1 congr($e.1)] at e
  refine ⟨-(f (0, 1))⁻¹ • f ∘ₗ .inl .., fun D c => and_iff_right_of_imp (·.symm ▸ pos c) |>.2 ?_⟩
  have : f ((D, 0) + l D • (0, 1)) = 0 := ker ⟨D, 0, c, convex_zero, by simp [zero]⟩
  rw [map_add, map_smul] at this
  simp [eq_neg_of_add_eq_zero_left this]; field

section
variable [Divisors P] (X : Model P d) (pull : (P₀ → ℝ) →ₗ[ℝ] P → ℝ)

def second (h : P → ℝ) (D E : P₀ → ℝ) : ℝ := X.vol (h + pull (D + E)) + X.vol h - (X.vol (h + pull D) + X.vol (h + pull E))

structure Projects : Prop where
  convex {D : P₀ → ℝ} : IsConvex D → IsConvex (pull D)
  rank {h : P → ℝ} : IsConvex h → ∃ u, ∀ ⦃D E⦄, IsConvex D → IsConvex E → second X pull h D E = u * dot D E
  pos : ∃ h D, IsConvex h ∧ IsConvex D ∧ 0 < second X pull h D D

namespace Projects
variable {X pull} (k : Projects X pull)
include k

theorem exists_vol (c : IsConvex h) : ∃ (u : ℝ) (lin : (P₀ → ℝ) →ₗ[ℝ] ℝ), ∀ ⦃D⦄, IsConvex D → 0 ≤ lin D ∧ X.vol (h + pull D) = u * dot D D / 2 + lin D + X.vol h := by
  obtain ⟨u, e⟩ := k.rank c
  refine ⟨u, (exists_linear (l := fun D => X.vol (h + pull D) - X.vol h - u * dot D D / 2) (fun D E a b => ?_) fun D a => ⟨-(u * dot D D / 2), fun t p => ?_⟩).imp
    fun _ e _ a => (e a).imp_right fun e => by linarith⟩
  · have := e a b
    simp only [second, map_add, LinearMap.add_apply, dot_comm E D] at this ⊢; linarith
  have b := k.convex (Divisors.smul_mem p a)
  have := ((Model.Effective.of_convex (X := X) b).mono (add_sub_cancel_left h _).ge).vol_le c (c.plus b)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this ⊢; linarith

theorem exists_rank (big : X.IsBig h) : ∃ u > (0 : ℝ), ∃ lin : (P₀ → ℝ) →ₗ[ℝ] ℝ, ∀ ⦃D⦄, IsConvex D → 0 ≤ lin D ∧ X.vol (h + pull D) = u * dot D D / 2 + lin D + X.vol h := by
  obtain ⟨g, D, c, a, pos⟩ := k.pos
  obtain ⟨⟨u, lin, e⟩, v, l, f⟩ := And.intro (k.exists_vol big.1) (k.exists_vol c)
  obtain ⟨t, eff, (z : 0 < t)⟩ := ((big.eventually_smul c).and self_mem_nhdsWithin).exists
  rw [second, (f (a.plus a)).2, (f a).2] at pos
  replace pos : 0 < t ^ d * (v * dot D D / 2) := mul_pos (pow_pos z d) (by simp only [map_add, LinearMap.add_apply] at pos; linarith)
  refine ⟨u, lt_of_not_ge fun neg => ?_, lin, e⟩
  obtain ⟨n, one, large⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const pos).eventually_gt_atTop (t * lin D + X.vol h))).exists
  have p := zero_le_one.trans one
  have b : IsConvex (n • D) := Divisors.smul_mem p a
  have w := c.plus (k.convex b)
  have := (eff.mono (w := h + pull (t • n • D) - t • (g + pull (n • D))) (le_of_eq (by rw [map_smul]; module))).vol_le (Divisors.smul_mem z.le w)
    (big.1.plus (k.convex (Divisors.smul_mem z.le b)))
  grw [Summit.Free.vol_smul X w z.le, (f b).2, (e (Divisors.smul_mem z.le b)).2, ← (f b).1, ← Summit.Free.vol_nonneg X c,
    mul_nonpos_of_nonpos_of_nonneg neg (dot_nonneg (Divisors.smul_mem z.le b) (Divisors.smul_mem z.le b))] at this
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, id] at this large
  nlinarith [mul_lt_mul_of_pos_left large (one_pos.trans_le one), big.3]

open Summit.Line in
theorem line : Projects X.line (.funLeft ℝ ℝ Prod.fst ∘ₗ pull) where
  convex c := isConvex_fst (k.convex c)
  rank {h} c := by
    have int {u} (c : IsConvex u) : Integrable (X.profile u) := IntegrableOn.integrable_of_forall_notMem_eq_zero (s := .Ioo (lo u) (hi u))
      (Integrable.of_bound (X.measurable_profile c).restrict _ (.of_forall fun _ => X.abs_profile_le c)) fun _ o => Set.indicator_of_notMem o _
    have eq {B : P → ℝ} (b : IsConvex B) : X.profile (h + B ∘ Prod.fst) = (Set.Ioo (lo h) (hi h)).indicator fun t => X.vol (slice h t + B) := by
      obtain ⟨C, l⟩ := b.isDivisor.exists_le
      have ends : HasEnds (h + B ∘ Prod.fst) (lo h) (hi h) := ⟨(hasEnds c).1, fun ε p => let ⟨M, k⟩ := (hasEnds c).2 ε p
        ⟨M + C, fun x => by dsimp; grw [add_sub_right_comm, abs_add_le, k, l.2]; linarith⟩⟩
      rw [Model.profile, ends.eq.1, ends.eq.2]
      refine Set.indicator_congr fun t m => congrArg _ (funext fun p => ?_)
      obtain ⟨η, z, M, -, l⟩ := (hasEnds c).proper m
      refine .trans (iInf_congr fun _ => add_sub_right_comm ..) (ciInf_add ⟨-(M * majorant p), Set.forall_mem_range.2 fun υ => ?_⟩ (B p)).symm
      linarith [(l p).2 υ, mul_nonneg z.le (abs_nonneg υ)]
    choose! u e using fun t m => k.rank (isConvex_slice (t := t) c m)
    refine ⟨∫ t, (Set.Ioo (lo h) (hi h)).indicator u t, fun D E a b => ?_⟩
    have i {D} (a : IsConvex D) : Integrable (X.profile (h + pull D ∘ Prod.fst)) := int (c.plus (isConvex_fst (k.convex a)))
    refine .trans ?_ ((integral_sub' ((i (a.plus b)).add (int c)) ((i a).add (i b))).symm.trans ((congrArg _ (funext fun t => ?_)).trans (integral_mul_const ..)))
    · rw [integral_add' (i (a.plus b)) (int c), integral_add' (i a) (i b)]; rfl
    rw [eq (k.convex a), eq (k.convex b), eq (k.convex (a.plus b))]
    by_cases m : t ∈ Set.Ioo (lo h) (hi h)
    · simpa only [Pi.sub_apply, Pi.add_apply, Model.profile, Set.indicator_of_mem m] using! e t m a b
    · simp [Model.profile, m]
  pos := by
    obtain ⟨h, D, c, a, pos⟩ := k.pos
    have e {B} (b : IsConvex B) : X.line.vol (h ∘ Prod.fst + Near.Line.pt + B ∘ Prod.fst) = X.vol (h + B) :=
      .trans (congrArg _ (by rw [one_smul, add_right_comm]; rfl)) ((X.vol_line_pt (c.plus b) zero_le_one).trans (one_mul _))
    exact ⟨_, D, (isConvex_fst c).plus isConvex_pt, a, pos.trans_eq (.symm congr($(e (k.convex (a.plus a))) + $(show X.line.vol (h ∘ Prod.fst + Near.Line.pt) = X.vol h by
      simpa using e convex_zero) - ($(e (k.convex a)) + $(e (k.convex a)))))⟩

end Projects
end

variable [Meets d P] {g : P → ℝ} {v w : ℕ → P → ℝ}

structure Approach (h : P → ℝ) (v : ℕ → P → ℝ) : Prop where
  convex : IsConvex h
  terms (n) : IsConvex (v n)
  lim : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ p, |v n p - h p| ≤ δ * weak p

theorem exists_approach (c : IsConvex h) : ∃ v, Approach h v ∧ ∀ n, IsPoly (v n) := by
  choose v q l using fun n : ℕ => Meets.dense c (1 / (n + 1)) (by positivity)
  exact ⟨v, ⟨c, (q · |>.convex), fun δ z => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).mono fun n k p =>
    (abs_sub_comm ..).trans_le ((l n p).trans (mul_le_mul_of_nonneg_right k (Graph.weak_pos p).le))⟩, q⟩

theorem Approach.add (a : Approach h v) (b : Approach g w) : Approach (h + g) (v + w) := ⟨a.1.plus b.1, fun n => (a.2 n).plus (b.2 n), fun δ z =>
  ((a.3 _ (half_pos z)).and (b.3 _ (half_pos z))).mono fun n l p => by dsimp; grw [add_sub_add_comm, abs_add_le, l.1, l.2]; linarith⟩

theorem Approach.tendsto {W : Counted P} (A : W.Atlas) (a : Approach h v) : Tendsto (Tests.volume <| v ·) atTop (𝓝 (Tests.volume h)) :=
  A.model.tendsto_weakly a.1 fun δ z => (a.3 δ z).mono fun n l => ⟨a.2 n, l⟩

theorem volume_polytope (W : Counted P) {Δ} (q : IsPolytope Δ) : Tests.volume (Δ <| W.val ·) = W.numbers.num (.of Δ ^ (d + 1)) / (d + 1).factorial := by
  simpa only [Fin.prod_const] using! congr($(W.computes (j := d + 1) fun _ => q.toric) / ((d + 1).factorial : ℝ))

theorem exists_cube {R : Type} [CommRing R] (z H : R) (m : ℕ) : ∃ r, (H + z) ^ (m + 2) = H ^ (m + 2) + (m + 2) • (z * H ^ (m + 1)) + (m + 2).choose 2 • (z ^ 2 * H ^ m) + z ^ 3 * r :=
  m.rec ⟨0, by simp; ring⟩ fun m ⟨r, e⟩ => ⟨(m + 2).choose 2 • H ^ m + r * (H + z), by
    rw [pow_succ _ (m + 2), e, Nat.choose_succ_succ' (m + 2), Nat.choose_one_right]; simp only [Nat.succ_eq_add_one]; ring⟩

theorem projects {W : Counted P} (B : W.Base 1) (covers : Summit.Square.Covers W.numbers B.source.numbers B.hom.exp) (A : W.Atlas) (A₀ : B.counted.Atlas) : Projects A.model B.pull := by
  have dim : d + 1 = B.m + 2 := by have := B.dim; omega
  have poly {Δ c} (q : IsPolytope Δ) (e : ∀ z, W.numbers.num (Chow.map B.hom.exp z * .of Δ ^ B.m) = c * B.source.numbers.num z) {D E : B.Place → ℝ} (a : IsPoly D) (b : IsPoly E) :
      second A.model B.pull (Δ <| W.val ·) D E = (B.m + 2).choose 2 * 2 * c / (d + 1).factorial * dot D E := by
    have vol {R} (r : IsPolytope R) : Tests.volume ((Δ <| W.val ·) + B.pull (R <| B.counted.val ·)) = Tests.volume (Δ <| W.val ·) +
        ((B.m + 2) * W.numbers.num (Chow.map B.hom.exp (.of R) * .of Δ ^ (B.m + 1)) +
          (B.m + 2).choose 2 * c * (2 * Tests.volume (R <| B.counted.val ·))) / (d + 1).factorial := by
      obtain ⟨x, eq⟩ := exists_cube (Chow.map B.hom.exp (.of R)) (.of Δ) B.m
      have pow (z : Chow W.E) : z ^ (d + 1) = z ^ (B.m + 2) := congrArg _ dim
      refine (congrArg (Tests.volume <| _ + ·) (Counted.Base.pull_toric r.toric)).trans ((volume_polytope W (q.add (r.comp B.hom.exp))).trans ?_)
      rw [volume_polytope W q, volume_polytope B.counted r, Chow.of_add q.toric (r.comp _).toric, ← Chow.map_of _ r.toric, pow, pow, eq, map_add, map_add, map_add,
        covers.vanish (GaussianTensorProducts.Product.Transfer.free_of r), map_nsmul, map_nsmul, ← map_pow, e]
      simp; ring
    obtain ⟨⟨R, r, rfl⟩, S, s, rfl⟩ := And.intro ((Summit.Square.isPoly_iff B.counted.mem_units).1 a) ((Summit.Square.isPoly_iff B.counted.mem_units).1 b)
    refine congr($(vol (r.add s)) + Tests.volume (Δ <| W.val ·) - ($(vol r) + $(vol s))).trans ?_
    rw [Chow.of_add r.toric s.toric, show ((R + S) <| B.counted.val ·) = (R <| B.counted.val ·) + (S <| B.counted.val ·) from rfl]
    simp only [volume_eq, map_add, add_mul, LinearMap.add_apply, dot_comm (S <| B.counted.val ·) (R <| B.counted.val ·)]; ring
  obtain ⟨u, first, all⟩ := exists_approach A₀.model.isBig_first.1
  obtain ⟨F, f, big⟩ : ∃ F : B.Place → ℝ, IsPoly F ∧ 0 < dot F F :=
    let ⟨n, p⟩ := ((first.tendsto A₀).eventually_const_lt A₀.model.isBig_first.3).exists; ⟨_, all n, by rw [volume_eq] at p; linarith⟩
  refine ⟨(·.1), fun {h} c => ⟨second A.model B.pull h F F / dot F F, fun D E a b => ?_⟩, _, F, B.isPoly_fibre.convex, f.convex, ?_⟩
  · obtain ⟨⟨v, c, pv⟩, ⟨x, a, px⟩, ⟨y, b, py⟩, z, f, pz⟩ := And.intro (exists_approach c) (And.intro (exists_approach a) (And.intro (exists_approach b) (exists_approach f.convex)))
    have up {D : B.Place → ℝ} {x} (a : Approach D x) := (c.add (w := (B.pull <| x ·)) ⟨a.1.1, (a.2 · |>.1), fun δ z => (a.3 δ z).mono fun n l p =>
      B.cases p (by simpa using! l ·) fun p e => by simpa [Counted.Base.pull_zero e] using (mul_pos z (Graph.weak_pos p)).le⟩).tendsto A
    have lim {D E : B.Place → ℝ} {x y} (a : Approach D x) (b : Approach E y) := ((up (a.add b)).add (c.tendsto A)).sub ((up a).add (up b))
    have mixed (D E : B.Place → ℝ) : Tests.volume (D + E) - (Tests.volume D + Tests.volume E) = dot D E := by simp [volume_eq, dot_comm E D]; ring
    rw [← mixed D E]
    refine tendsto_nhds_unique (lim a b) ((((lim f f).div (((f.add f).tendsto A₀).sub ((f.tendsto A₀).add (f.tendsto A₀))) ((mixed F F).trans_ne big.ne')).mul
      (((a.add b).tendsto A₀).sub ((a.tendsto A₀).add (b.tendsto A₀)))).congr' ?_) |>.trans (by rw [mixed F]; rfl)
    filter_upwards [(f.tendsto A₀).eventually_const_lt (u := 0) (by rw [volume_eq]; linarith)] with n p
    obtain ⟨Δ, q, e⟩ := (Summit.Square.isPoly_iff W.mem_units).1 (pv n)
    obtain ⟨r, k⟩ := covers.exists_eq (Summit.Square.pow_mem_degree (GaussianTensorProducts.Product.Transfer.free_of q) B.m) (by omega)
    change second A.model B.pull (v n) (z n) (z n) / _ * _ = second A.model B.pull (v n) (x n) (y n)
    replace p : 0 < dot (z n) (z n) := by rw [volume_eq] at p; linarith
    simp only [Pi.add_apply, mixed, ← e, poly q k (pz n) (pz n), poly q k (px n) (py n)]; field
  have := B.pos; have := Nat.choose_pos (Nat.le_add_left 2 B.m)
  rw [poly B.polytope B.numbers f f]; positivity

end FormsAsCovers.Summit.Far.Wild.Base
