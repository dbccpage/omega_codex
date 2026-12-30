import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.Tube
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.DiagonalContinuation
import Gln.GaussianModel.FormsAsCovers.Boundary.Leaf.PlanarPlaces

namespace FormsAsCovers.Infinity.Pole
open GaussianFoundations Grand Grand.𝔸 Set Filter Topology NumberField FormsAsCovers.Graph
open Matrix hiding vec
open FormsAsCovers.Tube (view reframe)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul isComplex_view)

variable {n : ℕ}

theorem isPlanar_smul {c : Chain n} (h : c.IsPlanar) (g : GL (Fin n) 𝔸) : (g • c).IsPlanar := by
  have key {j} {b : BlurredBall n j} (hb : (g • c).IsSmoothedChain b) : ∃ b' : BlurredBall n j, c.IsSmoothedChain b' ∧ b.q.rank ≤ b'.q.rank ∧ b.q'.rank ≤ b'.q'.rank := by
    obtain ⟨b', hb', m, -⟩ := Chain.Motion.exists_isBlurred hb g⁻¹
    rw [inv_smul_smul] at hb'
    generalize (g • c).G _ / _ = a at m
    replace m := (m (-a)).symm
    rw [neg_add_cancel, Chain.SmoothedBallAction.flow_zero] at m
    refine ⟨b', hb', ?_, le_trans (b := (b'.flow (-a)).q'.rank) ?_ ?_⟩
    · rw [← Chain.SmoothedBallAction.rank_flow (b := b') (-a)]
      generalize b'.flow (-a) = b' at m
      choose f fin _ quad using (Chain.Motion.exists_atom m).2
      let l : _ →ₗ[ℚ] _ := ⟨⟨f, fun _ _ => b'.injective_fin (by simp [fin, mulVec_add])⟩, fun _ _ => b'.injective_fin (by simp [fin, mulVec_smul])⟩
      let M := (LinearMap.toMatrix' l).map (algebraMap ℚ ℝ)
      have cast (t) : (fun i => (f t i : ℝ)) = M *ᵥ fun i => t i := funext fun i =>
        .trans (by rw [LinearMap.toMatrix'_mulVec]; rfl) ((algebraMap ℚ ℝ).map_mulVec (LinearMap.toMatrix' l) t i)
      rw [BallForms.eq_of_form_eq (B := Mᵀ * b'.q * M) b.q_nonneg.1 (b'.q_nonneg.conjTranspose_mul_mul_same M).1 fun t => ?_]
      · exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)
      rw [Patch.quad_mul]
      simpa only [cast, Rat.cast_intCast, BallForms.quad] using (quad fun i => t i).symm
    · have u := (isUnit_iff_isUnit_det _).1 (realGL g⁻¹).isUnit
      rw [(Chain.Motion.exists_atom m).1, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_transpose _ u), rank_mul_eq_right_of_isUnit_det _ _ u]
    change (Real.exp _ • b'.q').rank ≤ _
    grw [smul_eq_diagonal_mul, rank_mul_le_right]
  refine ⟨fun _ _ hb => have ⟨_, k, l, _⟩ := key hb; l.trans (h.1 k), fun hb t => ?_⟩
  obtain ⟨_, k, -, l⟩ := key hb
  obtain ⟨_, -, e⟩ := (Chain.inTube_iff _ (.int 1)).1 t
  exact l.trans (h.2 k ((c.inTube_iff (.int 1)).2 ⟨0, by simp [c.times_of_z_pos _ k.z_pos], by simpa [hb.ball_eq, k.ball_eq] using e⟩))

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] {ε : ℝ}

variable (n) in
def good (ε : ℝ) : Set (Pair n) := {p ∈ planar n | IsWeak p.chain ε → ∀ κ, IsWeak p.det κ ↔ IsWeak p.chain κ}

variable [IsGauss (Fld n)]

theorem mapsTo_good (g h e) : MapsTo (Pair.move g h e) (good n ε) (good n ε) :=
  fun _ ⟨⟨⟨t, w⟩, pl⟩, weak⟩ => ⟨⟨⟨mapsTo_move g h e t, w.smul _⟩, isPlanar_smul pl _⟩, by simpa only [Pair.move_chain, Pair.move_det, isWeak_smul] using weak⟩

variable {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem exists_isGood (pε : 0 < ε) : ∃ η > 0, ∀ p ∈ good n ε, IsGood η p := by
  obtain ⟨K, -, -, rot, -⟩ := exists_bases hi two
  obtain ⟨C, pC, comp⟩ := Patch.exists_comparable K
  obtain ⟨η, pη, leaf⟩ := Patch.exists_leaf K
  let M := Fin (frank n) → Fin (frank n) → ℂ
  have c₁ : Continuous fun x : M × M => (of x.1).det := Continuous.matrix_det continuous_fst
  have c₂ : Continuous fun x : M × M => ∑ b, ∑ a, (of x.1).adjugate b a * x.2 a b := continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    ((Continuous.matrix_adjugate continuous_fst).matrix_elem b a).mul (by fun_prop)
  obtain ⟨δ, pδ, small⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((c₂.norm.pow 2).continuousAt.eventually_lt
    ((c₁.norm.pow 2).const_mul (ε ^ 2)).continuousAt (x₀ := (of.symm 1, 0)) (by simp [M]; positivity))
  refine ⟨min η (δ / C), by positivity, fun p ⟨⟨⟨t, _⟩, pl⟩, weak⟩ => ⟨t, pl, fun near => weak ?_⟩⟩
  obtain ⟨x, r⟩ := leaf (isComplex_view hi rot p.fixed pl (one_mem _)) (near.mono (min_le_left ..))
  refine isWeak_smul.1 ((isWeak_iff r near.1).2 (le_of_eq_of_le ?_ (@small (Patch.matrices x) (((comp r).2.1 _ near).trans ((le_div_iff₀' pC).1 (min_le_right ..)))).le))
  simp only [Patch.detSigma, dotProduct, mulVec, Finset.mul_sum, Patch.matrices, Pi.pow_apply]
  congr! 4; ring

theorem almost_mem_good (rank : 2 ≤ frank n) : ∃ ε > 0, ∀ (P : Type) [PairPlaces n P], (∀ p : P, pair p ∈ planar n) → ∀ᶠ p in almost P, pair p ∈ good n ε := by
  obtain ⟨K, -, -, rot, -⟩ := exists_bases hi two
  obtain ⟨δ, pδ, on⟩ := almost_good hi two rank
  refine (Boundary.Leaf.exists_frames K pδ).imp fun ε => .imp_right fun frames P I mem => ?_
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (reframe (n := n) ⁻¹' (linearGL n : Set (GL (Fin n) 𝔸)))
  have eq (u : GL (Fin n) 𝔸) (c : Chain n) : view (reframe u • c) 1 = u • view c 1 := by simp [view, reframe, mul_smul]
  have (u) (m : reframe u ∈ linearGL n) : ∀ᶠ p in almost P, ∀ b, Patch.InPatch (view (reframe u • (pair p).chain) 1) δ b →
      ∀ κ, IsWeak (pair p).det κ ↔ IsWeak (pair p).chain κ := by
    obtain ⟨h, e⟩ := Boundary.Leaf.exists_absDet (n := base n) (absDet_pos (reframe u))
    exact (@on P (Boundary.Leaf.moved I ⟨_, m⟩ h e) fun p => isPlanar_smul (mem p).2 _).mono fun p a b near κ =>
      isWeak_smul.symm.trans ((a.weak near κ).trans isWeak_smul)
  filter_upwards [(eventually_countable_ball count).2 fun u _ => this u.1 u.2] with p a
  refine ⟨mem p, fun w => ?_⟩
  obtain ⟨u, comm, near⟩ := frames _ (isComplex_view hi rot (pair p).fixed (mem p).2 (one_mem _)) (w.smul _)
  obtain ⟨v, m, b, h⟩ := dense.inter_nhds_nonempty ((continuous_subtype_val.tendsto ⟨u, Boundary.Leaf.reframe_mem hi two (rot ▸ comm)⟩).eventually near)
  exact a v m b (by rwa [eq])

theorem exists_places {L : Lin} [World L] [Arith L] (J : Joined L n) (rank : 2 ≤ frank n) {m} (uses : ∀ s ∈ J.𝓖.sights, s.UsesOnly m) :
    ∃ ε > 0, LivesOn J.numbers (Pair.val '' good n ε) ∧ ∃ (P : Type) (_ : PairPlaces n P), Realises P J.numbers (good n ε) :=
  have ⟨P, _, r⟩ := (J.equation_planar rank uses).2
  (almost_mem_good hi two rank).imp fun _ => .imp_right fun h => have l := r.lives (h P r.mem); ⟨l, J.sized.exists_places l⟩

end FormsAsCovers.Infinity.Pole
