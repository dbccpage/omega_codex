import Gln.GaussianModel.AllRanks.MirrorAutomorphism.ShortDirections
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.FirstPointGeneric
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.SecondPointGeneric
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.DualLinearity

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Function Far 𝔸 Matrix Lifting

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] (t : FarTest L n) {ε : ℝ}

theorem eventually_le_value (pos : 0 < ε) : ∀ᶠ B in atTop, ∀ p (𝕜 : Residue W p) (c : Crossing n p), c.Apart B →
    (∃ x, 𝕜.Lifts (twist n * c.h) c.π x) → ∀ s > 0, genericCount W t - ε ≤ t.value 𝕜.neutral (𝕜.farModel (twist n * c.h) c.π s) := by
  filter_upwards [Lifting.eventually_far ((eventually_value_agree W t (half_pos pos)).and ((eventually_isLow_of_compact
    (isCompact_iUnion fun s => (t.label s).1.hasCompactSupport)).prod_mk (eventually_of_agree (eventually_le_count W t (half_pos pos)))))] with B h p 𝕜 c a ⟨x, l⟩ s z
  obtain ⟨near, low, le⟩ := h p c a
  linarith [le p _ l.agree _ l.linear, (abs_le.1 (near _ l.agree 𝕜 c.π s)).1,
    AreLow.count_le (t := t) (fun s v m => low _ v l.agree.2 (Set.mem_iUnion_of_mem s (subset_tsupport _ (mem_vectors.1 m)))) 𝕜 z l.has]

variable (L n) in
def Code : Type := Σ a b : ℕ, (Fin a → Fin b) × (Fin b → Pos) × (Fin a → Cond n) × (Const L).Sub (Fin a)

abbrev Code.test (x : Code L n) : FarTest L n := ⟨⟨Fin x.1, Fin x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1⟩, x.2.2.2.2.2⟩

theorem exists_code (S : Finset (FarTest L n)) : ∃ x : Code L n, ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Const L) Ω) T, x.test.value j T = ∑ t ∈ S, t.value j T := by
  obtain ⟨t, h⟩ : ∃ u : FarTest L n, ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Const L) Ω) T, u.value j T = ∑ t ∈ S, t.value j T := by
    induction S using cons_induction with
    | empty => exact ⟨⟨⟨Empty, Empty, id, Empty.elim, Empty.elim⟩, ⊥⟩, fun j T => ((RankTest.value_le_rk ..).trans (by simp)).antisymm (RankTest.value_nonneg ..)⟩
    | cons t S _ h => exact h.elim fun u h => ⟨t.sum u, fun j T => by rw [RankTest.value_sum, h, sum_cons]⟩
  have a := Fintype.equivFin t.Slots
  have b := Fintype.equivFin t.Frames
  let x : Code L n := ⟨_, _, b ∘ t.frame ∘ a.symm, t.kind ∘ b.symm, t.label ∘ a.symm, t.coeff.reindex a⟩
  refine ⟨x, fun j T => ?_⟩
  obtain ⟨g, e, f⟩ := ((x.test.eventually_value j T).and ((tendsto_fresh_comp b.injective).eventually (t.eventually_value j T))).exists
  rw [← h, ← e, ← f, ← rk_reindex a (_ ⊓ j t.coeff)]
  exact congrArg _ (SetLike.ext fun y => by simp [x, spread, a.surjective.forall, Layout.kernels])

variable [HasCopies L]

theorem exists_crossing (pos : 0 < ε) : ∀ᶠ B in atTop, ∃ (p : _) (𝕜 : Residue W p) (c : Crossing n p), (c.Apart B ∧ c.swap.Apart B) ∧
    ((∃ x, 𝕜.Lifts c.g c.α x) ∧ ∃ y, 𝕜.Lifts (twist n * c.h) c.π y) ∧ t.value 𝕜.neutral (𝕜.farModel c.g c.α 1) ≤ genericCount W t + ε ∧
      t.value 𝕜.neutral (𝕜.farModel (twist n * c.h) c.π (1 * density c.g)) ≤ genericCount W t + ε := by
  classical
  have := HasField.neZero n
  have η0 : 0 < ε / 20 := by positivity
  filter_upwards [first_pencil W t η0, second_pencil W t (ε := ε / 6) (by positivity)] with B first second
  obtain ⟨D, often⟩ := exists_first W t η0 B
  obtain ⟨ν, first⟩ := first D
  obtain ⟨J, π, ν', second⟩ := second D
  obtain ⟨δ, d0, fine⟩ := exists_pos_mul_lt η0 #J
  obtain ⟨p, ⟨g, α, count, keeps, lin, cross⟩, split, lifts, second, large, all⟩ := (often.and_eventually (eventually_splits.and ((eventually_lifts W).and
    (second.and (((tendsto_prime.eventually_gt_atTop (ν + ν')).filter_mono largeSplit_le).and
      (J.eventually_all.2 fun h _ => eventually_keeps W t h (π h) (inv_pos.2 (density_pos h)) d0)))))).exists
  obtain ⟨𝕜, small⟩ := exists_residue (W := W) (t := t) (p := p) (J := Option J) (g := (·.elim g (↑))) (α := (·.elim α (π ·)))
    (s := (·.elim 1 fun h => (density h.1)⁻¹)) (ε := (·.elim (2 * (ε / 20)) fun _ => δ)) (η := ε / 6) split (Option.rec keeps fun h => all h h.2) (by simp; linarith)
  obtain ⟨c, k, rfl, eq, one, other, bound, unit⟩ := cross 𝕜
  obtain ⟨k', inv⟩ := ZMod.intCast_surjective (k : ZMod p)⁻¹
  obtain ⟨y, l⟩ := lifts 𝕜 c ⟨c.g, (k' : Motives.Qbar) • intDir α⟩ ⟨⟨lin.stable, Submodule.smul_mem _ _ lin.mem⟩, .refl c.integral_g, fun i => by
    simpa [eq, inv, unit] using has_mul (𝕜.has_int k') (has_resDir 𝕜 split α i)⟩
  obtain ⟨e, d, bad, few, good⟩ := second 𝕜 (fun h m => small (some ⟨h, m⟩)) c y l one bound
  have start : t.value 𝕜.neutral (𝕜.farModel c.g c.α 1) ≤ FarPoint.count W ⟨c.g, intDir α⟩ t + ε / 6 := by
    refine le_trans (ge_of_eq ?_) (small none)
    simp only [Option.elim_none, eq, 𝕜.value_eq_countOn t fun s => subset_biUnion_of_mem (fun s => vectors c.g (t.label s).1) (mem_univ s)]
    exact 𝕜.countOn_congr t (mul_pos one_pos (density_pos _)) unit fun x m => (mem_biUnion.1 m).elim fun s m => (keeps.low s x m.2).res_smul k
  have := first p 𝕜 c e d one other bound badᶜ
  contrapose! this
  refine ⟨fun a m => ?_, by rw [card_compl, Nat.cast_sub (card_le_univ _), ZMod.card]; linarith⟩
  obtain ⟨apart, ⟨y, l⟩, le⟩ := good a (mem_compl.1 m)
  refine ⟨apart, not_lt.1 fun lt => (this p 𝕜 (c.shear d a) ⟨one.shear d a, apart⟩
    ⟨twist_cancel (c.shear d a).g ▸ lifts 𝕜 (c.shear d a).swap.twisted y l, y, l⟩ (lt.le.trans (by linarith))).not_ge ?_⟩
  rw [← 𝕜.farModel_mul _ _ (inv_pos.2 (density_pos _)), ← c.density_mul, mul_comm (density c.g), inv_mul_cancel_left₀ (density_pos _).ne'] at le
  rw [one_mul, c.density_shear]; exact le.trans (by linarith)

instance instNonempty : Nonempty (Mirror W n) := by
  have (i : Code L n × ℕ) := ((eventually_ge_atTop (i.2 : ℝ)).and (exists_crossing W i.1.test (Nat.one_div_pos_of_nat (n := i.2)))).exists
  choose B large p 𝕜 c apart lifts first second using this
  choose x sum using exists_code (L := L) (n := n)
  let F : Filter (Code L n × ℕ) := (atTop.curry atTop).map (Prod.map x id)
  have ev {P : Code L n × ℕ → Prop} (h : ∀ᶠ S in atTop, ∀ᶠ k in atTop, P (x S, k)) : ∀ᶠ i in F, P i := h
  have : F.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => let ⟨_, h⟩ := (eventually_curry_iff.1 h).exists; h.exists.elim fun _ h => ⟨_, h⟩
  have far b : ∀ᶠ k in atTop, ∀ y, (c (y, k)).Apart b ∧ (c (y, k)).swap.Apart b := (tendsto_natCast_atTop_atTop.eventually_ge_atTop b).mono fun k l y =>
    have l := l.trans (large (y, k))
    have {p} {c : Crossing n p} (a : c.Apart (B (y, k))) : c.Apart b := ⟨l.trans a.le, fun z h => a.out z (h.trans l)⟩
    (apart _).imp this this
  have key (T : ∀ i, FarModel (𝕜 i).k n) (hi : ∀ i : Code L n × ℕ, i.1.test.value (𝕜 i).neutral (T i) ≤ genericCount W i.1.test + 1 / (i.2 + 1))
      (lo : ∀ (t : FarTest L n), ∀ ε > 0, ∀ᶠ k in atTop, ∀ y, genericCount W t - ε ≤ t.value (𝕜 (y, k)).neutral (T (y, k))) (t : FarTest L n) :
      Tendsto (fun i => t.value (𝕜 i).neutral (T i)) (Ultrafilter.of F) (𝓝 (genericCount W t)) := by
    classical
    refine .mono_left (Metric.tendsto_nhds.2 fun ε z => ev ((eventually_ge_atTop {t}).mono fun S m => ?_)) (Ultrafilter.of_le F)
    filter_upwards [lo t _ (half_pos z), lo (x (S.erase t)).test _ (half_pos z), tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos z)] with k a b l
    have a := a (x S); have b := b (x S); have h := hi (x S, k)
    simp only [← (universal W n).x.isGeneric _, sum, ← add_sum_erase S _ (singleton_subset_iff.1 m)] at a b h ⊢
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨⟨_, .of F, p, 𝕜, c, fun _ => 1, fun _ => one_pos, fun b => Ultrafilter.of_le F (ev (.of_forall fun _ => (far b).mono fun _ h => h _))⟩, lifts,
    key (fun i => (𝕜 i).farModel (c i).g (c i).α 1) first fun t ε z => (eventually_le_value W t z).exists.elim fun b h => (far b).mono fun k a y => by
      have := h _ (𝕜 (y, k)) _ (a y).2.twisted
      rw [Crossing.twisted_h, twist_cancel] at this
      exact this (lifts _).1 1 one_pos,
    key (fun i => (𝕜 i).farModel (twist n * (c i).h) (c i).π (1 * density (c i).g)) second fun t ε z => (eventually_le_value W t z).exists.elim fun b h =>
      (far b).mono fun k a y => h _ (𝕜 (y, k)) (c (y, k)) (a y).1 (lifts _).2 _ (mul_pos one_pos (density_pos _))⟩

end Grand.Mirror
