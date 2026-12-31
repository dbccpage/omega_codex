import Gln.GaussianModel.AllRanks.Heights.FarHeight
import Gln.GaussianModel.AllRanks.SmallDirections.ExceptionalLattices
import Gln.GaussianModel.AllRanks.Chain.LatticeFlag
import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional.Liouville
import Gln.GaussianModel.AllRanks.ModeratePlaces.Exceptional.FixedChains

namespace Grand

open GaussianFoundations Maass

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n]

structure FarChains (H : FarHeight W n) where
  K : Type
  [space : TopologicalSpace K]
  [compact : CompactSpace K]
  chain : K → Chain n
  inTube (x) : (chain x).InTube
  sharp (x) : (chain x).z = 0
  fixed (x) : (chain x).IsFixed
  continuous (φ) : Continuous fun x => (chain x).val φ
  le_gauge : ∃ j M, ∀ x (φ : Exponent n), |(chain x).val φ| ≤ M * φ.gauge j
  rank_le : ∃ M : ℝ, ∀ {A B : Type} [Fintype A] [Fintype B] (φ : A → B → Exponent n) (σ : H.world.Map Unit Unit) (e : A → H.world.Map (B × Unit) Unit)
    {s t ε : ℝ}, (∀ x, ∃ a, ∀ b, 1 < (chain x).val (φ a b)) → HasSize σ.graph s s → (∀ a, HasSize (e a).graph t t) →
    (∀ a, rk (σ - (e a).comp (.tuple fun b => (H.scalar 0 (φ a b).val).1)).range ≤ ε) → rk σ.range ≤ ε + M * (s + Fintype.card A * t)

namespace FarPlace

structure ExceptionalPlaceData (H : FarHeight W n) (M B : ℝ) where
  k : ℕ
  s : Deep n M
  c : ℝ
  side : s.X = H.side k
  le : ‖c‖ ≤ B
  linear : s.IsLinear

noncomputable def ExceptionalPlaceData.order {H : FarHeight W n} {M B : ℝ} (i : ExceptionalPlaceData H M B) (φ : Exponent n) : ℝ :=
  ∑' t, i.s.term (H.window i.k) φ t - i.c * ∑ t ∈ H.window i.k, φ.val (Scalar.addr (H.side i.k) t)

open Filter Topology in
theorem exists_limit [NeZero n] (H : FarHeight W n) {M : ℝ} (p : 0 < M) (B : ℝ) : ∃ A, ∀ 𝒱 : Ultrafilter (ExceptionalPlaceData H M B), 𝒱.toFilter ≤ comap ExceptionalPlaceData.k (H.𝒰 : Filter ℕ) →
    ∃ c : Chain n, (c.z = 0 ∧ c.InTube ∧ c.IsFixed) ∧ Tendsto ExceptionalPlaceData.order 𝒱.toFilter (𝓝 c.val) ∧ ∀ φ : Exponent n, |c.val φ| ≤ A * φ.gauge (3 * n + 4) := by
  refine (exists_chain n p).imp fun A h 𝒱 l => ?_
  replace l := tendsto_iff_comap.2 l
  have x := H.tendsto_side.comp l
  have x' : Tendsto (fun i : ExceptionalPlaceData H M B => i.s.X) 𝒱.toFilter atTop := x.congr fun i => i.side.symm
  have cov (φ : Test (Fin n) ℝ) : ∀ᶠ i : ExceptionalPlaceData H M B in 𝒱.toFilter, Scalar.Covers i.s.X (H.window i.k) φ := (l.eventually (H.eventually_covers φ)).mono fun i h => i.side ▸ h
  obtain ⟨c, tube, h⟩ := h 𝒱 ExceptionalPlaceData.s x'
  have fixed := isFixed p x' ExceptionalPlaceData.linear (fun i => H.window i.k) fun T le φ => (h T (fun φ => (cov φ).mono fun i h t a b => le i (h t a b)) φ).1
  replace h := h _ cov
  refine ⟨c, ⟨tube.1, tube.2, fixed⟩, tendsto_pi_nhds.2 fun φ => ?_, fun φ => (h φ).2⟩
  obtain ⟨C, le⟩ := exists_sum_le φ.val φ.integral_eq
  refine sub_zero (c.val φ) ▸ (h φ).1.sub (squeeze_zero_norm' ?_ (mul_zero B ▸ (x.const_div_atTop C).const_mul B))
  exact (l.eventually (H.eventually_covers φ)).mono fun i h => norm_mul_le_of_le i.le (le _ (H.dir i.k).one_le _ h)

end FarPlace

open FarPlace Filter Topology in
theorem FarHeight.nonempty_farChains [NeZero n] (H : FarHeight W n) {C : ℝ} (e : ∀ k, H.excess k = C) (inj : ∀ k, Function.Injective (H.dir k).site) :
    Nonempty (FarChains H) := by
  obtain ⟨M, pos, B, h⟩ := exists_places n C
  obtain ⟨P, h⟩ := skolem.1 <| (H.tendsto_side.eventually h).mono fun k h => (by rw [← e k] at h; exact h (H.dir k) (inj k) : ∃ P : Finset _, _)
  obtain ⟨A, lim⟩ := exists_limit H pos B
  let K := {G | MapClusterPt G (comap (ExceptionalPlaceData.k : ExceptionalPlaceData H M B → ℕ) H.𝒰) ExceptionalPlaceData.order}
  have (x : K) : ∃ c : Chain n, (c.z = 0 ∧ c.InTube ∧ c.IsFixed) ∧ c.val = x.1 ∧ ∀ φ : Exponent n, |c.val φ| ≤ A * φ.gauge (3 * n + 4) :=
    have ⟨𝒱, l, t⟩ := mapClusterPt_iff_ultrafilter.1 x.2
    (lim 𝒱 l).imp fun c h => ⟨h.1, tendsto_nhds_unique h.2.1 t, h.2.2⟩
  choose c tube val le using this
  have : CompactSpace K := isCompact_iff_compactSpace.1 <| (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_setOfPred_clusterPt
    fun x m φ _ => abs_le.1 (show |x φ| ≤ _ from congrFun (val ⟨x, m⟩) φ ▸ le ⟨x, m⟩ φ)
  have c0 := e 0 ▸ H.excess_pos 0
  refine ⟨K, c, fun x => (tube x).2.1, fun x => (tube x).1, fun x => (tube x).2.2,
    fun φ => by simp only [val]; exact (continuous_apply φ).comp continuous_subtype_val,
    ⟨_, A, le⟩, 1 + (1 / M / 2 / C)⁻¹, fun φ σ f s t ε cover => ?_⟩
  refine rk_le_of_places H (P := P) (z := fun k 𝔭 => Weil.primes _ (H.side k ^ n) (.inr 𝔭)) (d' := 3 / C) (fun _ _ => Weil.primes_nonneg ..) (by positivity)
    (h.mono fun k h => ?_) ?_
  · have := H.side_pos k
    rw [FarHeight.unit, e]; constructor
    · grw [← h.1]; exact le_of_eq (by field)
    · grw [sum_le_deg (Weil.primes_nonneg _), Weil.deg_primes_le (by positivity)]; exact le_of_eq (by field)
  have : ∀ᶠ i : ExceptionalPlaceData H M B in comap ExceptionalPlaceData.k H.𝒰, ∃ a, ∀ b, 1 < i.order (φ a b) := mem_iff_ultrafilter.2 fun 𝒱 l => by
    obtain ⟨x, -, t, -⟩ := lim 𝒱 l
    obtain ⟨a, h⟩ := cover ⟨_, mapClusterPt_iff_ultrafilter.2 ⟨𝒱, l, t⟩⟩
    rw [val] at h
    exact (eventually_all.2 fun b => (tendsto_pi_nhds.1 t _).eventually_const_lt (h b)).mono fun _ h => ⟨a, h⟩
  filter_upwards [h, eventually_comap.1 this, H.isLinear] with k h deep lin 𝔭 m
  obtain ⟨z, s, c, x, l, eq⟩ := h.2 𝔭 m
  refine (deep ⟨k, s, c, x.side, l, x.isLinear (inj k) (H.e k) (embeddingInAlgebraicClosure₂ n) fun c t => by
    simpa only [H.site_eq, H.lattice_eq, Far.multAt_shrink] using lin.site_multAt c t⟩ rfl).imp fun a h b => ?_
  rw [eq, neg_mul]; exact neg_le_neg (le_mul_of_one_le_right z.le (h b).le)

end Grand
