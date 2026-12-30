import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.StabilisingOperators
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.UpperBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Main

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late ev od tens excess)
open Grand.Variety.Cover (Row)
open Grand.Volume (Exact)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] {𝓕 : J → Factor} {φ : Flow k} (𝓚 : Compositum 𝓕 φ)

omit [Complete Ω] [Products Ω] [Exact k] in
theorem Compositum.bounded_emb {j} {X : Sys (𝓕 j).F} (x : X.Over (𝓕 j).k ⊤) : 𝓚.smallness.Bounded late fun _ => sysMap (𝓚.emb j) X := fun δ d => by
  have cast : Tendsto (fun t : ℚ => (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_cast_zero, eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => (Rat.cast_pos (K := ℝ)).2 p⟩
  filter_upwards [cast.eventually (Sizes.eventually_tilt_flow (𝓕 j).stable.scales x d), cast self_mem_nhdsWithin] with t h (p : (0 : ℝ) < t)
  convert 𝓚.small_emb j (X := fun _ => (𝓕 j).φ.flow t X) (.of_forall fun _ => ⟨(𝓕 j).φ.over_flow _ x, h⟩) using 2
  rw [← X.sys_source]; simp only [Flow.along_apply, sysMap_sys, Flow.flow_sys, Scaling.flow_sys, 𝓚.flow j p]

theorem Generates.bounded {S : Set (Op Ω)} (gen : Generates (Op k.lin) S) (count : S.Countable) (mem : ∀ s ∈ S, ∃ j x, 𝓚.op j x = s) {X : Sys Ω} (x : X.Over k ⊤) :
    𝓚.smallness.Bounded late fun _ => X := fun δ d => by
  obtain ⟨R⟩ : Nonempty (∀ j, (𝓕 j).Ruler) := inferInstance
  have w := 𝓚.isRuler R
  obtain ⟨𝓢⟩ := w.nonempty_stable
  have (s : S) : ∃ Y N, Y.Over k ⊤ ∧ Row k Y N ∧ s.1 ∈ N ∧ 𝓚.smallness.Bounded late fun _ => Y := by
    obtain ⟨j, g, e⟩ := mem s s.2
    obtain ⟨Y, r⟩ := Volume.exists_sys (𝓕 j).k {1, g}
    have o := r.over (Finset.mem_insert_self ..)
    exact ⟨_, _, over_emb (𝓚.const j) o, 𝓚.row_op (X := Y) ⟨1, {1, g}, .one, by simpa, by simp, rfl⟩, ⟨g, by simp, e⟩, 𝓚.bounded_emb o⟩
  choose Y M y rows mem bounded using this
  have := count.to_subtype
  obtain ⟨P, κ, -, neg, pos, base⟩ := 𝓢.bases ((Set.countable_range fun a : ℚ × S => φ.along a.1 (fun _ => Y a.2) * 𝓚.ruler R).insert (𝓚.ruler R))
  have (X : Sys Ω) (x : X.Over k ⊤) : ∃ S, Row k X S := have ⟨Q, S, q, r, o⟩ := Volume.exists_rep x; ⟨_, Q, S, q, r, o, rfl⟩
  choose! A row using this
  let T (t : ℚ) := φ.along t⁻¹ (P * 𝓚.ruler R)
  have o {t} (p : 0 < t) : Systems k late (T t) := (neg.systems.mul w.systems).along (inv_pos.2 p)
  have lim {t c} (p : 0 < t) (l : 1 ≤ c) : Tendsto (fun n => (T t n).hull k (κ n * c) / (κ n * c)) late (𝓝 c⁻¹) := by
    have z := zero_le_one.trans l
    simpa only [T, Flow.along_apply, φ.hull_flow (Rat.cast_pos.2 (inv_pos.2 p)), 𝓢.ruler z, min_eq_left l, one_div, div_div, mul_comm c, Pi.mul_apply] using
      ((base _ (.inl rfl) w.systems).tendsto_hull z).div_const c
  have large {ε : ℝ} (e : 0 < ε) : ∃ c : ℝ, 1 ≤ c ∧ c⁻¹ < ε := ((eventually_ge_atTop 1).and (tendsto_inv_atTop_zero.eventually_lt_const e)).exists
  have all {p : ℚ × ℕ → Prop} (h : ∀ t > 0, ∀ᶠ n in late, p (t, n)) : ∀ᶠ a in (𝓝[>] 0).curry late, p a := eventually_curry_iff.2 (eventually_mem_nhdsWithin.mono h)
  obtain ⟨m, big⟩ := exists_nat_one_div_lt (half_pos (half_pos d))
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (half_pos (half_pos d)) (m + 3)
  suffices ∀ᶠ a in (𝓝[>] (0 : ℚ)).curry late, excess (Op k.lin) (κ a.2) (tens (OpHom.id (Op Ω) '' A X) (A (T a.1 a.2))) (od '' A (T a.1 a.2)) ≤ θ / 2 by
    obtain ⟨t, p : 0 < t, h⟩ := (eventually_mem_nhdsWithin.and (eventually_curry_iff.1 this)).exists
    filter_upwards [self_mem_nhdsWithin, (neg.along (inv_pos.2 p)).bounded.mul (𝓚.bounded_along R (inv_pos.2 p)) _ (half_pos d)] with s (q : 0 < s) small
    rw [← map_mul] at small
    filter_upwards [small, h, o p, (lim p le_rfl).eventually_const_le (u := 1 - θ) (by simpa)] with n small h o full
    refine 𝓚.smallness.covers small (φ.over_flow (Rat.cast_pos.2 q) x) (φ.covers_flow (Rat.cast_pos.2 q) ?_)
    rw [show OpHom.id (Op Ω) '' A X = A X from Set.image_id _] at h
    obtain ⟨σ, -, u, g, y, norm, mem⟩ := Variety.exists_unit_denominator (row X x).finite (row _ o).finite (row _ o).finite (pos n) (h.trans_lt (half_lt_self θ0)) m.succ_pos
    rw [(row _ o).excess_eq o (pos n), Nat.cast_succ, ← one_div] at norm
    rw [mul_one] at full
    exact (covers_of_mem (N := ev '' A X) x o ((row X x).move _) ((row _ o).copy g) (u.map od)
      (Set.forall_mem_image.2 fun s i => (Variety.commute_evenEmbedding_oddEmbedding s σ).eq ▸ mem s i)).mono (by linarith)
  refine gen.eventually_le (all fun t p => (o p).mono fun n o => ⟨(row _ o).finite, pos n⟩) (fun ε e => (large e).imp fun c ⟨l, lt⟩ => ⟨l, all fun t p => ?_⟩) _
    (fun _ => rfl) (Subtype.forall'.2 fun s ε e => ?_) (row X x).finite (half_pos θ0)
  swap
  · filter_upwards [o p, (lim p l).eventually_le_const lt] with n o h
    rwa [(row _ o).excess_eq o (mul_pos (pos n) (one_pos.trans_le l))]
  obtain ⟨c, l, lt⟩ := large (ε := ε / 3) (by positivity)
  have c0 := one_pos.trans_le l
  obtain ⟨η, η0, near⟩ := 𝓢.small (ε := ε / 3) w.systems c0.le (by positivity)
  refine eventually_curry_iff.2 ?_
  filter_upwards [self_mem_nhdsWithin, bounded s η η0] with t (p : 0 < t) small
  filter_upwards [o p, (((((base _ (.inr ⟨(t, s), rfl⟩) (small.systems.mul w.systems)).tendsto_hull c0.le).div_const c).const_mul (c + 1)).sub
    ((lim p l).const_mul c)).eventually_le_const (u := ε) (by
      dsimp only
      grw [near _ small, 𝓢.ruler c0.le, min_le_left]; linear_combination (norm := skip) lt + ε / 3 * inv_le_one_of_one_le₀ l; exact le_of_eq (by field))] with n o few
  have sum := Variety.excess_add_le (K := Op k.lin) (pos n) c0 (tens (M s) (A (T t n))) (od '' A (T t n))
  rw [Set.union_eq_right.2 (Variety.one_tens (T := A (T t n)) ▸ Variety.tens_mono (Set.one_subset.2 (rows s).one_mem) le_rfl),
    ((rows s).tens (row _ o)).excess_eq ((y s).mul o) (mul_pos (pos n) c0), Row.excess_eq (S := od '' A (T t n)) o (mul_pos (pos n) c0) ((row _ o).move _),
    ← φ.hull_flow (Rat.cast_pos.2 p) (Y s * _), map_mul, show φ.flow t (T t n) = _ from congrFun (φ.along_along_inv p _) n] at sum
  simp only [Pi.mul_apply, Flow.along_apply, mul_left_comm (P n), div_div, mul_comm c (κ n)] at few sum
  exact (drift_le_of_mem (Submodule.subset_span (mem s))).trans (by linarith)

end FormsAsCovers.Powers
