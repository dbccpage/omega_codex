import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.HalfBallCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.SheavesOverInfinity

noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open Grand NumberField Filter FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole Set Real
open FormsAsCovers.Graph (IsGauss base Pair thetaUnit)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Infinity.True (IsBasic)
open Layers (Family)

variable {P Q : Type} {z V M : P → ℝ} {graph : P → ℂ} {S : Set (P → ℝ)} {w : ℝ} {l j : ℕ}

variable (z V M graph S w l j) in
structure Balls where
  {J : Type}
  [countable : Countable J]
  ball : J → Ball z V graph S w l
  cover : ∀ ε > 0, ∃ s : Finset J, ∀ p, 0 < z p → j * z p < V p → ε * M p ≤ V p → ∃ i ∈ s, (ball i).core p = z p

def Ball.pull (B : Ball z V graph S w l) (ρ : Q → P) : Ball (z ∘ ρ) (V ∘ ρ) (graph ∘ ρ) ((· ∘ ρ) '' S) w l :=
  have shape {C} (m : C ∈ [B.core, B.wide]) : C ∘ ρ ≤ z ∘ ρ ∧ ∃ u : Fin 4 → Q → ℝ, (∀ i, u i ∈ (· ∘ ρ) '' S) ∧ C ∘ ρ = u 0 ⊓ u 1 ⊓ u 2 ⊓ u 3 :=
    let ⟨le, u, m, e⟩ := B.shape C m; ⟨(le <| ρ ·), (u · ∘ ρ), fun i => ⟨_, m i, rfl⟩, congrArg (· ∘ ρ) e⟩
  ⟨B.β, B.core ∘ ρ, B.wide ∘ ρ, (B.y · ∘ ρ), B.mem, fun n => ⟨_, B.unit n, rfl⟩, List.forall_mem_cons.2 ⟨shape (by simp), List.forall_mem_singleton.2 (shape (by simp))⟩,
    fun _ q => B.on q, fun _ q => B.inside q, fun _ _ q => B.apart q, B.mild.imp fun _ h n _ => h n _, fun n => (B.narrow n).imp fun _ h _ => h _, fun _ _ z => B.alone z⟩

def Balls.pull (A : Balls z V M graph S w l j) (ρ : Q → P) : Balls (z ∘ ρ) (V ∘ ρ) (M ∘ ρ) (graph ∘ ρ) ((· ∘ ρ) '' S) w l j :=
  { A with ball i := (A.ball i).pull ρ, cover ε p := (A.cover ε p).imp fun _ h _ => h _ }

variable [Divisors P]

theorem exists_round {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
    {K : Patch.Complexify (base n) 1} (rot : K.rot = Graph.GraphBandOrders.acting (base n) i) {N o ε ψ} {pr : P → Pair n} {A : Exact.TubeFamily N pr ε} (band : A.IsBand o ψ V)
    (smooth : ContDiff ℝ 1 ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1)
    (T : ∀ {z l}, Ball z V (fun p => Exact.graphOf K (pr p).det) (range fun g p => (pr p).det.G g) (exp (-(l : ℕ) / 4)) l → Prop)
    (all : ∀ {l} (B : TrueBall K (fun p => (pr p).det) V l), IsRound ψ B → T B) : ∃ M ≥ 0, (∃ g, M = fun p => max ((pr p).det.G g) 0) ∧ ∃ C, ∀ l : ℕ,
      ∃ B : Balls (fun p => (pr p).chain.z) V M (fun p => Exact.graphOf K (pr p).det) (range fun g p => (pr p).det.G g) (exp (-l / 4)) l (l + C), ∀ j, T (B.ball j) := by
  obtain ⟨_, polar⟩ := isPolar hi two rot band smooth near one
  obtain ⟨C, balls⟩ := polar.exists_balls
  obtain ⟨g, above⟩ : ∃ g, ∀ c : Chain (base n), IsQuaternion c → 0 < c.z → 0 < c.mirror.z → |spot c| ≤ 1 / 5 → depth c ≤ c.G g := by
    have e : base n = 2 := by simp [base, two]
    obtain ⟨D, -, theta⟩ := exists_isOrder_theta e
    obtain ⟨a, a0, low⟩ := (isCompact_Icc (a := -(1 / 5)) (b := 1 / 5)).exists_forall_le' (FormsAsCovers.Graph.GraphBandOrders.decays_profile (d := base n) 0).choose_spec.continuous.continuousOn
      fun σ _ => FormsAsCovers.Graph.GraphBandOrders.profile_pos e.le σ
    obtain ⟨B, eB⟩ := Exact.exists_anomaly (base n)
    refine ⟨a⁻¹ • ((thetaUnit (base n) 0).1 + D • (B + Test.mirror B)), fun c q z z' l => ?_⟩
    have := (abs_le.1 ((theta 0 c q.1).2 q)).1
    simp only [mul_zero, abs_zero, exp_zero, mul_one, sub_zero] at this
    rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ a0, map_add, map_smul, map_add, ← Chain.mirror_G, show c.G B = c.z by have := eB c; grind,
      show c.mirror.G B = c.mirror.z by have := eB c.mirror; grind]
    rw [smul_eq_mul, ← Chain.val_apply]
    linarith [mul_le_mul_of_nonneg_right (low _ (abs_le.1 l)) (depth_nonneg c)]
  refine ⟨_, fun _ => le_max_right .., ⟨g, rfl⟩, C, fun l => ?_⟩
  choose J _ B round cover using fun k : ℕ => balls l (1 / (k + 1)) (by positivity)
  rw [← funext fun p => (legs_det (pr p)).1]
  refine ⟨⟨fun x : Σ k, J k => B x.1 x.2, fun ε ε0 => ?_⟩, fun x => all _ (round x.1 x.2)⟩
  obtain ⟨k, small⟩ := exists_nat_one_div_lt ε0
  refine ⟨(finite_range (Sigma.mk k)).toFinset, fun p z deep margin => ?_⟩
  have V0 : 0 < V p := lt_of_le_of_lt (by positivity) deep
  have legs := legs_det (pr p)
  have z' := (pr p).det.mirror.z_nonneg.lt_of_ne' fun e => z.ne' (legs.1.trans ((band.legs p V0).2 (legs.2.symm.trans e)))
  have le := above _ (isQuaternion_det hi two (legs.1 ▸ z) (legs.2 ▸ z')).1 z z' (near _ fun e => by have := (polar.labels z z').choose_spec.2.1; rw [e] at this; linarith)
  obtain ⟨j, e⟩ := cover k p z z' (mod_cast deep.le) ((mul_le_mul small.le (le_max_of_le_left le) (depth_nonneg _) ε0.le).trans margin)
  exact ⟨⟨k, j⟩, by simp, e⟩

theorem exists_balls {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
    {K : Patch.Complexify (base n) 1} (rot : K.rot = Graph.GraphBandOrders.acting (base n) i) {N o ε ψ} {pr : P → Pair n} {A : Exact.TubeFamily N pr ε} (band : A.IsBand o ψ V)
    (smooth : ContDiff ℝ 1 ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) : ∃ M ≥ 0, (∃ g, M = fun p => max ((pr p).det.G g) 0) ∧ ∃ C, ∀ l : ℕ,
      Nonempty (Balls (fun p => (pr p).chain.z) V M (fun p => Exact.graphOf K (pr p).det) (range fun g p => (pr p).det.G g) (exp (-l / 4)) l (l + C)) :=
  (exists_round hi two rot band smooth near one (fun _ => True) fun _ _ => trivial).imp fun _ => .imp_right <| .imp_right <| .imp fun _ h l => (h l).nonempty

variable {d : ℕ} [NeZero d] {b : Band P} (sub : S ⊆ Limit.units P)
include sub

theorem Ball.holds (B : Ball b.z b.V b.graph S w l) : b.Holds (b.sector B.β w l) B.core ∧ b.Holds (b.sector B.β w l) B.wide := by
  have each {C} (m : C ∈ [B.core, B.wide]) (pos : ∀ p, 0 < C p → 0 < b.z p → 0 < B.wide p) : b.Holds (b.sector B.β w l) C := by
    obtain ⟨le, u, m, e⟩ := B.shape C m
    have one i := IsConvex.of_unit (neg_mem (sub (m i)))
    exact ⟨e ▸ concave_inf (concave_inf (concave_inf (one 0) (one 1)) (one 2)) (one 3), fun p q => ⟨le p, B.on (pos p q (q.trans_le (le p)))⟩⟩
  exact ⟨each (by simp) fun _ q z => (B.inside q).1 ▸ z, each (by simp) fun _ q _ => q⟩

theorem Balls.eventually_on (A : Balls b.z b.V M b.graph S w l j) (M0 : 0 ≤ M) (w0 : 0 ≤ w) (deep : 4 ≤ l) (small : b.B * (w + exp (-l / 4)) ≤ 1) (k : List (LinePolynomialData d b)) :
    ∀ᶠ G in Fibres.polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃p D W⦄, F.Has G → b.Fits k F p → F.Small D → W ∈ F.base → M ∈ F.base → (∀ i, (A.ball i).core ∈ F.base) →
      (∀ q, 0 < W q → W q ≤ b.z q ∧ W q ≤ b.V q - j * b.z q ∧ ∀ x ∈ k, W q ≤ b.V q - b.z q - x.υ q) →
      ∀ a ≥ 0, (∀ j, F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • single k (F.H i) (A.ball j).β) D (W ⊓ inner k (A.ball j).core) a) →
        F.HasDeepNormOnLayer (fun i => F.N i ^ k.length • global k (F.H i)) D W (290 * Layers.price d ^ 5 * (a + b.error k.length w l / p ^ k.length)) := by
  have := A.countable
  refine (eventually_infinity k w0 (fun i => ⟨(A.ball i).mem, w0, deep, small⟩) fun i => ((A.ball i).holds sub).1).mono fun G h X F p D W has fits s mW mM mC on =>
    h has fits s mW mM M0 mC (fun q p => (on q p).2.2) fun ε ε0 => (A.cover ε ε0).imp fun s h q lt => ?_
  have pos := (mul_nonneg ε0.le (M0 q)).trans_lt lt
  obtain ⟨low, le, -⟩ := on q pos
  have z := pos.trans_le low
  exact (h q z (by linarith) (by linarith [mul_nonneg j.cast_nonneg z.le])).imp fun _ => .imp_right (low.trans ·.ge)

omit sub in
open Layers Layers.Family in
theorem on_of_margin {X : Summit.Model P d} {F : Family X} {m B R δ p D W a} {k : List (Factor d m z V B)} {l} (h : F.IsExact k l R δ) (fits : F.Fits k l R 1 p) (s : F.Small D)
    (base : ∀ υ ∈ Layers.lines k l, υ ∈ F.base) (B0 : 0 ≤ B) (R0 : 0 ≤ R) (j1 : 1 ≤ j) (mem : W ∈ F.base) (inside : Inside z V W (Layers.lines k l) j) (z0 : 0 ≤ z)
    (band : V - z ∈ F.base) (a0 : 0 ≤ a) (bound : F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ (V - z - ends (Layers.lines k l))) a) : F.HasDeepNormOnLayer (F.exact k l 1) D W (singleCutConstant d * (a + wallNormBoundLeak j R p l k)) := by
  obtain ⟨mE, wall⟩ := h.walls fits s base B0 R0 j1 mem inside
  have e0 : 0 ≤ wallNormBoundLeak j R p l k := wallNormBoundLeak_nonneg B0 R0 fits.1.1
  refine s.on (s.union (bound.mono (le_add_of_nonneg_right e0)) (wall.mono (le_add_of_nonneg_left a0)) (by positivity) (inf_mem mem (sub_mem band mE)) (inf_mem mem mE)) mem 2 fun q => ?_
  have := fun pos => (inside q pos).2.1.trans (sub_le_sub_left (le_mul_of_one_le_left (z0 q) (Nat.one_le_cast.2 j1)) _)
  simp only [posPart_def]; dsimp; clear * - this; grind

end FormsAsCovers.Summit.Far.Scales
