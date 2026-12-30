import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GenericPencils

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {X : Summit.Model P d} {z V υ : P → ℝ} {B : ℝ} {k : List (Factor d m z V B)} {l : List (P → ℝ)} {F : Family X}

theorem value_spare (mem : υ ∈ F.base) {i} {Y : X.Over} (E : Y.Cx (F.H i)) : value (F.times υ⁺ (F.exact k l 1) i) E = value (F.exact k (υ :: l) 1 i) E := by
  obtain ⟨_, -, dom⟩ := F.scaled (F.posPart mem)
  have pos := F.pos i
  have scale := value_times (F := F) (t := F.exact k l 1) dom dom ((F.N i)⁻¹ - 1) E
  rw [sub_smul, one_smul, sub_add_cancel, sub_one_mul, sub_add_cancel, eq_inv_mul_iff_mul_eq₀ pos.ne'] at scale
  have mem : (l.map fun υ => F.N i • Fibres.derive (F.H i) (Tests.Cox.const d 0) (.X υ⁺)).prod * (k.map (·.op F 1 i)).prod ∈ steady (F.H i) :=
    mul_mem (list_prod_mem (List.forall_mem_map.2 fun _ _ => Subalgebra.smul_mem _ (derive_mem _) _))
      (list_prod_mem (List.forall_mem_map.2 fun _ _ => Subalgebra.smul_mem _ (lifted_mem _) _))
  have comm := mem (Fibres.derive (F.H i) (Tests.Cox.const d 0) (.X υ⁺)) ⟨_, rfl⟩
  rw [← scale]
  change _ * F.exact k l 1 i (Fibres.derive _ _ (.X (F.N i • (F.N i)⁻¹ • υ⁺)) _) = _
  rw [smul_inv_smul₀ pos.ne']
  exact congr(F.N i * $comm.symm E.obj.chi 0)

variable (k l) in
def Scale.IsLong (S : Scale X) : Prop := ∀ x > (0 : ℝ), ∃ c ≥ 0, ∀ ⦃b⦄ (f : S.Fits b), (∀ υ ∈ lines k l, (convex P).Dominates (x • b) υ⁺) →
  ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ ⦃D⦄, f.family.Small D → f.family.HasDeepNormOnLayer (f.family.exact k l 1) D ((V - K • ends (lines k l)) ⊓ (V - j • z)) c

variable (k l) in
structure Scale.Holds (S : Scale X) : Prop where
  factor : ∀ x ∈ k, x.H ∘ x.map 1 ∈ Deg S.H ∧ x.Z ∘ x.map 1 ∈ Deg S.B
  line : ∀ υ ∈ lines k l, υ ∈ S.base

omit [NeZero d] in
theorem Scale.Fits.dom {S : Scale X} {b u x κ} (f : S.Fits b) (p : 0 < κ) (m : b - κ • S.B.1 ∈ (Summit.convex P).Convex) (x0 : 0 ≤ x)
    (dom : (Summit.convex P).Dominates (x • S.B.1) u) : f.family.Dom (x / κ) u := fun i => (dom.smul (abs_of_pos (S.pos i)).le).mono <| by
  convert (Summit.convex P).Convex.smul_mem (div_nonneg x0 p.le) (add_mem S.U.2 ((Summit.convex P).Convex.smul_mem (S.pos i).le m)) using 1
  match_scalars <;> field_simp

theorem Scale.Holds.fits {S : Scale X} (h : S.Holds k l) {b} (f : S.Fits b) : ∀ᶠ R : ℝ in atTop, f.family.Fits k l R 1 R⁻¹ := by
  obtain ⟨⟨κ, κ0, more⟩, c, c0, ample⟩ := And.intro f.2 S.ample
  have deg {H : (convex P).Convex} {u} {c : ℝ} (m : u ∈ Deg H) (p : 0 < c) : ∀ᶠ R : ℝ in atTop, (convex P).Dominates ((R * c) • H.1) u :=
    ((tendsto_id.atTop_mul_const p).eventually ((IsAmple.polar (A := X.self.all.rich H)).eventually ⟨u, m⟩)).mono fun _ k => ⟨k.1, k.2⟩
  filter_upwards [eventually_ge_atTop 1, k.finite_toSet.eventually_all.2 fun x m => (deg (h.1 x m).1 c0).and (deg (h.1 x m).2 κ0),
    (lines k l).finite_toSet.eventually_all.2 fun υ m => (eventually_ge_atTop _).mono fun _ => Dom.mono (F := f.family) (f.family.scaled (S.posPart (h.2 υ m))).choose_spec.2]
    with R one factor line
  have R0 : 0 < R := by positivity
  refine ⟨⟨by positivity, inv_le_one_of_one_le₀ one⟩, fun x m i => ⟨((factor x m).1.mono ?_).2, ?_⟩, by rwa [inv_inv]⟩
  · convert (convex P).Convex.smul_mem R0.le (add_mem ample ((convex P).Convex.smul_mem (S.pos i).le f.convex)) using 1; module
  refine Eq.subst (motive := IsConvex) ?_ ((convex P).Convex.smul_mem (inv_pos.2 R0).le (f.dom κ0 more (by positivity) (factor x m).2 i).2)
  match_scalars <;> field_simp

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_boundary : ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ B : ℝ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃m⦄ ⦃z V : P → ℝ⦄ (k : List (Factor d m z V B)) ⦃υ l⦄,
    (∀ u ∈ υ :: l, u ∈ Grand.Limit.units P) → ∀ᶠ H in Fibres.polars P, ∀ ⦃X : Summit.Model P d⦄ ⦃S : Scale X⦄ ⦃D : S.I → Set (P → ℝ)⦄ ⦃f W M⦄ ⦃x : ℕ → ℝ⦄,
    letI E := ends (lines k l); letI F := S.fits.family
    H.1 ∈ Deg S.H → IsSpare X → S.Holds k (υ :: l) → S.IsLong k (υ :: l) → (∀ i, AreSmall X.self (D i) (δ • ⟨S.U, S.deg⟩ : Deg S.H)) →
    {z, V, W, M} ⊆ (S.base : Set (P → ℝ)) → 0 ≤ M → z ∈ Icc 0 W → f ∈ Icc 0 W →
    Approach {y ∈ S.base | ∃ A, S.IsSlow A f ∧ ∃ x > (0 : ℝ),
      (convex P).Dominates (x • A) (y - ends (lines k (υ :: l)))⁺ ∧ ∀ u ∈ lines k (υ :: l), (convex P).Dominates (x • A) u⁺} V W M →
    (∀ j, 0 < x j ∧ (convex P).Dominates (x j • S.B.1) (υ⁺ ⊓ (V - E - j • z)⁺)) →
    (∀ ⦃b⦄ (f : S.Fits b), ∀ ε > 0, ∃ᶠ j in atTop, f.family.HasDeepNormOnLayer (f.family.exact k l 1) D ((V - E - j • z) ⊓ W) (ε / x j)) →
    ∀ G ∈ S.base, (∀ p, 0 < G p → G p ≤ V p - ends (lines k (υ :: l)) p) → ∀ a ≥ 0,
      F.HasDeepNormOnLayer (F.exact k (υ :: l) 1) D (G ⊓ W) a → F.HasDeepNormOnLayer (F.exact k (υ :: l) 1) D G (C * a) := by
  obtain ⟨C, C0, δ, δ0, whole⟩ := exists_whole d
  have s0 := slight_pos d
  refine ⟨C, C0, min δ (slight d), by positivity, ?_⟩
  filter_upwards [eventually_exact d, eventually_ge_atTop 0] with B tests B0 P _ m z V k υ l unit
  filter_upwards [eventually_countable_forall.2 fun R : ℕ => tests k unit (R + 1) (by simp) 1 (by simp)]
    with H tests X S D f W M x mH spare holds long small mem M0 zW fW near walls torsion G mG inside a a0 given
  obtain ⟨mz, mV, mW, mM⟩ : z ∈ S.base ∧ V ∈ S.base ∧ W ∈ S.base ∧ M ∈ S.base := by simpa [insert_subset_iff] using mem
  have mυ := holds.2 υ (by simp)
  have mE : ends (lines k l) ∈ S.base := list_sum_mem (List.forall_mem_map.2 fun u m => S.posPart (holds.2 u (List.mem_append.2 ((List.mem_append.1 m).imp_right (.tail _)))))
  have eq : ends (lines k (υ :: l)) = ends (lines k l) + υ⁺ := by simp [ends]; abel
  have ready {b} (f : S.Fits b) : ∃ R ≥ 0, ∃ p, f.family.IsExact k (υ :: l) R 1 ∧ f.family.Fits k (υ :: l) R 1 p :=
    let ⟨R, h⟩ := ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually (holds.fits f)).exists
    ⟨_, by positivity, _, tests R ⟨S.lim, fun _ => mH⟩, h⟩
  have same {b U a} (f : S.Fits b) : f.family.HasDeepNormOnLayer (f.family.times υ⁺ (S.fits.family.exact k l 1)) D U a ↔ f.family.HasDeepNormOnLayer (f.family.exact k (υ :: l) 1) D U a :=
    exists_congr fun _ => and_congr_right' ⟨(imp · le_rfl fun _ _ E h => ⟨h, (value_spare (F := f.family) mυ E).symm⟩),
      (imp · le_rfl fun _ _ E h => ⟨h, value_spare (F := f.family) mυ E⟩)⟩
  obtain ⟨R, R0, p, test, fits⟩ := ready S.fits
  obtain ⟨Λ, crude⟩ := test.norm fits 1 one_pos
  have p0 := fits.1.1; have := cost_twist_constant_pos d 1; have := one_le_singleCutConstant d
  refine (same S.fits).1 (whole spare (E := ends (lines k l)) (V := V) (b := (B * R ^ (m + 1) / p) ^ ((υ :: l).length + k.length) + 1 + |Λ| * (2 + cost d 1))
    (fun i => (small i).more S.U.2 (by simp) δ0.le (min_le_left ..)) a0 (by positivity)
    (by simpa [insert_subset_iff] using ⟨S.posPart mυ, mE, mV, mW, mM, mG⟩) (posPart_nonneg υ) (ends_nonneg _) M0 fW (fun p l => by simpa only [eq, Pi.add_apply] using inside p l)
    (fun ε ε0 => (near ε ε0).imp fun _ => .imp fun _ => .imp_left (Subset.trans · ?_)) ((crude 1 (by simp)).mono fun i le Y E thick => ?_) ((same S.fits).2 given))
  swap
  · have nef := (S.fits.family.ample i).nef
    have : 0 ≤ gauge (S.fits.family.h i) 1 E := gauge_nonneg zero_le_one
    grw [value_spare (F := S.fits.family) mυ, le thick nofun, le_abs_self Λ, Transport.gauge,
      show thinAt _ 1 E ≤ _ from thin_le_size (A := Y.all.rich S.H) nef (.refl ((Y.all.rich S.H).nef.smul_mem zero_le_one nef)) _ E]
    linarith only
  rintro y ⟨my, A, s, w, w0, wall, points⟩
  obtain ⟨c, c0, long⟩ := long w w0
  refine ⟨my, A, s, ⟨singleCutConstant d * (c + 1), by positivity, fun ε ε0 κ mκ => ?_⟩, w, w0, eq ▸ wall⟩
  have slim := s.fits mκ
  have sm : slim.family.Small D := fun i => (small i).more S.U.2
    (show S.U.1 + _ - S.U.1 ∈ (convex P).Convex by rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem (S.pos i).le slim.convex) s0.le (min_le_right ..)
  obtain ⟨K, long⟩ := long slim fun u m => (points u m).mono (by
    rw [← smul_sub, add_sub_cancel_left]; exact (convex P).Convex.smul_mem w0.le ((convex P).Convex.smul_mem mκ.1.le S.B.2))
  obtain ⟨R, R0, p, test, fits⟩ := ready slim
  have fall : Tendsto (fun j : ℕ => Real.exp (-j / 4)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const four_pos)
  obtain ⟨j, tors, long, j1, (tiny : wallNormBoundLeak j R p (υ :: l) k ≤ 1)⟩ := ((torsion slim _ (mul_pos ε0 mκ.1)).and_eventually (long.and ((eventually_ge_atTop 1).and
    (show ∀ᶠ j in atTop, wallNormBoundLeak j R p (υ :: l) k ≤ 1 from ((fall.const_mul _).const_mul _).eventually_le_const (by simp))))).exists
  have mR := sub_mem (sub_mem mV mE) (nsmul_mem mz j)
  have inf {u v} := inf_mem (F := slim.family) (u := u) (v := v)
  refine ⟨_, mR, (sub_le_self _ (nsmul_nonneg zW.1 j)).trans (sub_le_self _ (ends_nonneg _)), ⟨j, by grw [← zW.2, sub_add_cancel]⟩, (same slim).2 ?_,
    _, div_pos (walls j).1 mκ.1, slim.dom mκ.1 ((add_sub_cancel_right A _).symm ▸ s.convex) (walls j).1.le (walls j).2, div_div_eq_mul_div ε (x j) κ ▸ tors⟩
  have mT := sub_mem mR (S.posPart mυ)
  rw [sub_right_comm, sub_sub V, ← eq] at mT ⊢
  have pos (q) : 0 ≤ ends (lines k (υ :: l)) q ∧ 0 ≤ j * z q := ⟨ends_nonneg _ q, mul_nonneg j.cast_nonneg (zW.1 q)⟩
  have val (q) : (V - ends (lines k (υ :: l)) - j • z) q = V q - ends (lines k (υ :: l)) q - j * z q := by simp
  obtain ⟨sum, rest⟩ := test.walls fits sm holds.2 B0 R0 j1 mT fun q _ => by
    rw [val]
    refine ⟨by linarith only [pos q], by linarith only [pos q], fun u m => ?_⟩
    have : u q ≤ ends _ q := (le_posPart u).trans (List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _ (List.mem_map_of_mem m)) q
    linarith only [this, pos q]
  refine sm.on (sm.union ((long sm).mono (by simp)) (rest.mono (by linarith only [tiny, c0])) (by positivity)
    (inf (sub_mem mV (nsmul_mem sum K)) (sub_mem mV (nsmul_mem mz j))) (inf mT sum)) mT (K + 1) fun q => ?_
  replace pos := pos q
  simp only [posPart_def, Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul (α := ℝ), smul_eq_mul, Pi.zero_apply]
  generalize ends (lines k (υ :: l)) q = e at pos; generalize j * z q = w at pos
  refine max_le ?_ (by positivity)
  have K0 := K.cast_nonneg (α := ℝ)
  have first := mul_nonneg K0 (le_max_right (min (V q - K * e) (V q - w)) 0)
  have second := mul_nonneg K0 (le_max_right (V q - e - w) 0)
  grw [← le_max_left (_ + _) 0, add_one_mul, mul_add, ← first]
  obtain h | h := min_choice (V q - e - w) e <;> rw [h]
  · linarith only [second, le_max_left (V q - e - w) 0, le_max_right (min (V q - K * e) (V q - w)) 0]
  have := mul_nonneg K0 pos.1
  rw [max_eq_left pos.1]; generalize K * e = n at this; clear * - this pos; grind

end FormsAsCovers.Summit.Boundary
