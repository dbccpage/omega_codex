import Gln.GaussianModel.AllRanks.Chain.FullBlock

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j : ℕ} (c : Chain n) {a s t τ : ℝ} {H : AddSubgroup (Fin n → 𝔸)}

def realSpan (H : AddSubgroup (Fin n → 𝔸)) : Submodule ℝ (Euc (Fin n)) := .span ℝ (real '' H)

theorem realSpan_mono : Monotone (realSpan (n := n)) := fun _ _ l => Submodule.span_mono (image_mono l)

theorem IsClosedWithoutLine.rank_eq (h : IsClosedWithoutLine H) (N : Window) : (AtomicBall.sharp (N.image H)).rank = Module.finrank ℝ (realSpan H) := by
  rw [(AtomicBall.isSharp_sharp _).rank_eq, AtomicBall.points_sharp (h.finite_image N)]
  refine congrArg (fun V : Submodule ℝ _ => Module.finrank ℝ V) (Submodule.span_eq_span ?_ ?_)
  · rintro _ ⟨x, ⟨y, -, m⟩, rfl⟩; exact Submodule.subset_span ⟨_, m, rfl⟩
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨D, z, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  obtain ⟨a, i⟩ := (N.exists_inCell (y := finite (D • x))).2 (one_le_lattice (NeZero.ne _) (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, map_smul]; simpa [z] using smul_mem_lattice D l))
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z)).1 <| Submodule.subset_span
    ⟨(real (D • x), a), ⟨_, i, H.nsmul_mem m D⟩, by rw [map_nsmul, Nat.cast_smul_eq_nsmul]⟩

def Inner (s : ℝ) : Prop := c.Atomic s ∧ ∃ a < s, (c.ball (.sym 1) (c.time 1 a)).rank = n

variable (N : Window) (M : ℕ) [NeZero M]

def fullTimes : Set ℝ := {t | t ∈ c.times M ∧ ∃ t' < t, (c.ball (.sym M) t').rank = n}

def InTube : Prop := (c.fullTimes 1).Nonempty

theorem rank_of_sharp (z : c.z = 0) (S : c.Atomic s) : (c.ball N (c.time N.mod s)).rank = Module.finrank ℝ (realSpan (c.fwd.stab s)) := by
  rw [c.ball_of_sharp N z, atoms, S.group_time N.mod, S.lineless.rank_eq]

theorem full_of_sharp (z : c.z = 0) (S : c.Atomic s) : (c.ball N (c.time N.mod s)).rank = n ↔ realSpan (c.fwd.stab s) = ⊤ := by
  rw [c.rank_of_sharp N z S]; exact ⟨fun e => Submodule.eq_top_of_finrank_eq (by simpa), fun e => by rw [e]; simp⟩

theorem rank_time (S : c.Atomic s) : (c.ball N (c.time N.mod s)).rank = (c.ball (.sym 1) (c.time 1 s)).rank := by
  obtain h | ⟨_, b, h⟩ := c.sharp_or_blurred
  · exact (c.rank_of_sharp N h.z_eq_zero S).trans (c.rank_of_sharp (.sym 1) h.z_eq_zero S).symm
  · simp [h.ball_eq]

theorem monotoneOn_rank : MonotoneOn (fun t => (c.ball N t).rank) (c.times N.mod) := fun a A b B l => by
  obtain h | ⟨_, b, h⟩ := c.sharp_or_blurred; swap
  · simp [h.ball_eq]
  simp only [c.ball_of_sharp N h.z_eq_zero, atoms, (c.lineless_group A).rank_eq, (c.lineless_group B).rank_eq]
  exact Submodule.finrank_mono (realSpan_mono (c.group_mono _ l))

theorem mem_fullTimes : t ∈ c.fullTimes M ↔ ∃ s, c.Inner s ∧ c.time M s = t := by
  refine ⟨fun ⟨T, r, l, e⟩ => ?_, fun ⟨s, ⟨S, a, l, e⟩, E⟩ => ?_⟩
  · have R := c.isLowerSet_times M l.le T
    exact ⟨_, ⟨c.atomic_radius T, _, c.strictMonoOn_radius M R T l, (c.rank_time (.sym M) (c.atomic_radius R)).symm.trans (by rwa [c.time_radius R])⟩, c.time_radius T⟩
  · exact E ▸ ⟨S.time_mem M, _, (c.timed M).mono (S.mono l.le) S l, (c.rank_time (.sym M) (S.mono l.le)).trans e⟩

theorem inTube_iff_inner : c.InTube ↔ ∃ s, c.Inner s :=
  ⟨fun ⟨_, h⟩ => ((c.mem_fullTimes 1).1 h).imp fun _ => And.left, fun ⟨s, h⟩ => ⟨_, (c.mem_fullTimes 1).2 ⟨s, h, rfl⟩⟩⟩

theorem inTube_iff : c.InTube ↔ ∃ t ∈ c.times N.mod, (c.ball N t).rank = n := by
  refine c.inTube_iff_inner.trans ⟨fun ⟨s, S, a, l, e⟩ => ⟨_, (S.mono l.le).time_mem _, (c.rank_time N (S.mono l.le)).trans e⟩, fun ⟨t, T, e⟩ => ?_⟩
  obtain ⟨a, A, rfl⟩ := c.exists_time T
  obtain ⟨s, l, S⟩ := A.exists_gt
  exact ⟨s, S, a, l, (c.rank_time N A).symm.trans e⟩

def perp (H : AddSubgroup (Fin n → 𝔸)) : AddSubgroup (Fin n → 𝔸) where
  carrier := {ξ | ∀ u ∈ H, psi (ξ ⬝ᵥ u) = 1}
  zero_mem' := by simp
  add_mem' a b u m := by rw [add_dotProduct, AddChar.map_add_eq_mul, a u m, b u m, one_mul]
  neg_mem' a u m := by rw [neg_dotProduct, AddChar.map_neg_eq_inv, a u m, inv_one]

theorem lineless_perp (h : realSpan H = ⊤) : IsClosedWithoutLine (perp H) := by
  refine ⟨?_, fun ⟨v, z, m⟩ => z ?_⟩
  · change IsClosed {ξ | ∀ u ∈ H, psi (ξ ⬝ᵥ u) = 1}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_psi.comp (continuous_id.dotProduct continuous_const)) continuous_const
  refine inner_self_eq_zero.1 ((h.ge.trans (Submodule.span_le (p := (innerₗ _ v).ker).2 ?_)) (Submodule.mem_top (x := v)))
  rintro _ ⟨u, i, rfl⟩
  by_contra o
  have := m (2⁻¹ / inner ℝ v (real u)) u i
  rw [𝔸.dotProduct_eq, psi_of_mem (by simp), real_vec, real_inner_smul_left, div_mul_cancel₀ _ (by exact o), fourierChar_eq_one] at this
  obtain ⟨k, e⟩ := this
  have : 2 * k = 1 := by rify; simp [e]
  omega

theorem support_subset_perp {r r'} (l : r' ≤ -a) : (c.mirror.fwd.green r r').support ⊆ perp (c.fwd.stab a) := fun ξ m _ i =>
  (c.mirror.isTransform r r').symm.map_add_iff_support.1 (i _ _ (le_neg.1 l)) ξ m

variable {c}

theorem Blurs.hasRealLine {b : BlurredBall n j} {z ρ} (h : c.Blurs b z ρ) (k : IsClosed (H : Set (Fin n → 𝔸))) (l : t < τ)
    (a : ∀ᵐ x ∂c.fwd.green (ρ t) (ρ τ), x ∈ H) : HasRealLine H := by
  obtain ⟨i, e⟩ := not_forall.1 (mt ext_of_mulVec_single h.ne_zero)
  refine ⟨WithLp.toLp 2 (b.q' *ᵥ Pi.single i 1), by simpa using! e, fun r => ?_⟩
  have := h.mem_of_ae k l a 0 (r • (Pi.single i 1 : Fin n → ℝ))
  rwa [SmoothedBallAction.pos_cast_zero, zero_add, map_zero, mulVec_smul] at this

theorem Inner.cases (h : c.Inner s) : c.z = 0 ∨ ∃ b : BlurredBall n n, c.IsSmoothedChain b := c.sharp_or_blurred.imp (·.z_eq_zero) fun ⟨j, b, k⟩ => by
  obtain ⟨-, a, -, e⟩ := h
  obtain rfl : j = n := by simpa [k.ball_eq] using e
  exact ⟨b, k⟩

theorem Inner.mirror (h : c.Inner s) : c.mirror.Inner (-s) ∧ (c.mirror.z = 0 ↔ c.z = 0) := by
  obtain z | ⟨b, k⟩ := h.cases; swap
  · obtain ⟨b', m, -⟩ := k.exists_mirror
    exact ⟨⟨m.atomic _, _, sub_one_lt _, by simp [m.ball_eq]⟩, iff_of_false m.1.ne' k.1.ne'⟩
  obtain ⟨S, a, l, e⟩ := h
  have P := lineless_perp ((c.full_of_sharp (.sym 1) z (S.mono l.le)).1 e)
  have ae {r'} (l : r' ≤ -a) (r) : ∀ᵐ x ∂c.mirror.fwd.green r r', x ∈ perp (c.fwd.stab a) := mem_of_superset Measure.support_mem_ae (c.support_subset_perp l)
  have sharp : c.mirror.fwd.BeginsSharp := c.mirror.sharp_or_blurred.resolve_right fun ⟨_, _, _, ρ, k⟩ =>
    have ⟨t, g⟩ := (Tendsto.eventually_le_atBot k.map_atBot.le (-a)).exists; P.2 (k.hasRealLine P.1 (sub_one_lt t) (ae g _))
  have S' : c.mirror.Atomic (-s) := by
    rintro (k | k)
    · exact P.2 (k.mono fun _ m => c.support_subset_perp le_rfl (c.mirror.mem_support_green m (neg_lt_neg l)))
    obtain ⟨p, g, pp⟩ := (c.leg + 1).exists_infinite_primes
    obtain ⟨y, i, o, m⟩ := (hasLineAt_iff pp).1 (k p pp)
    have p0 : (p : ℚ) ≠ 0 := mod_cast pp.ne_zero
    refine o (mul_one (p : ℚ) ▸ mem_lattice_of_map (u := vec 0 y) pp.ne_zero (P.measure_ne_zero (ae le_rfl _) (fun _ => c.mirror.fwd.pos (neg_lt_neg l)) one_ne_zero) ?_
      (one_smul 𝔸f y ▸ m 1 _ _ le_rfl) (mem_box_zero.2 ⟨rfl, by simpa using i 1 pp.not_dvd_one⟩))
    have e := (c.beginsSharp z).map_smul_green (d := p) (by rw [Nat.prime_dvd_prime_iff_eq c.leg_prime pp]; omega) S l.le
    simp only [← scalarGL_mulVec p0] at e ⊢
    have T := c.isTransform a s
    refine (T.right.map_mulVec _).ext T.right fun φ => ?_
    conv_lhs => rw [integral_map_mulVec, ← T.eq, ← e, integral_map_mulVec, scalarGL_smul, scalarGL_smul, mirror_shrink p0]
    simp [shrink_apply, p0, T.eq]
  obtain ⟨b, g, B⟩ := S.exists_gt
  have B' := S'.mono (neg_le_neg g.le)
  refine ⟨⟨S', -b, neg_lt_neg g, (c.mirror.full_of_sharp (.sym 1) sharp.z_eq_zero B').2 ?_⟩, iff_of_true sharp.z_eq_zero z⟩
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun v m => by_contra fun o => B (.inl ⟨v, o, fun k r r' l => (c.isTransform r r').map_add_iff.2 ?_⟩))
  filter_upwards [ae_mono (c.mirror.fwd.green_mono le_rfl (neg_le_neg l)) (sharp.ae_mem B' (-r'))] with x i
  simp [𝔸.dotProduct_eq, real_inner_smul_right, m _ (Submodule.subset_span ⟨x, i, rfl⟩), Prod.mk_zero_zero]

variable (c)

@[simp] theorem inTube_mirror : c.mirror.InTube ↔ c.InTube := by
  simp only [inTube_iff_inner]; exact ⟨fun ⟨_, h⟩ => ⟨_, h.mirror.1⟩, fun ⟨_, h⟩ => ⟨_, h.mirror.1⟩⟩

theorem mirror_z_eq_zero (h : c.InTube) : c.mirror.z = 0 ↔ c.z = 0 := (c.inTube_iff_inner.1 h).elim fun _ h => h.mirror.2

theorem hasRealLine_core (h : c.InTube) : HasRealLine c.core := by_contra fun no => by
  obtain ⟨s, h⟩ := c.inTube_iff_inner.1 h
  obtain z | ⟨b, k⟩ := h.cases; swap
  · exact no ((hasRealLine_top c.dim_ne_zero).mono (le_iInf₂ fun s a => (a (k.atomic s)).elim))
  obtain ⟨S, a, l, e⟩ := h
  have L : IsClosedWithoutLine c.core := ⟨c.isClosed_core, no⟩
  have top := top_unique (((c.full_of_sharp (.sym 1) z (S.mono l.le)).1 e).ge.trans (realSpan_mono (S.mono l.le).stab_le_core))
  obtain ⟨j, f, E⟩ := (AtomicBall.sharp ((Window.int 2).image c.core)).exists_frame
  obtain rfl : j = n := (congrArg AtomicBall.rank E).trans (by rw [L.rank_eq, top]; simp)
  have P : f.addr.range = (Window.int 2).image c.core := (congrArg AtomicBall.points E).trans (AtomicBall.points_sharp (L.finite_image _))
  have sh : f.ball.IsSharp := E ▸ AtomicBall.isSharp_sharp _
  have even (x : f.Atom) (o : (f.addr x).2 = 0) (i) : (x.1 i : ZMod 2) = 0 := by
    obtain ⟨y, m, e⟩ := exists_smul_eq_of_mem_image (N := .int 2) (fun _ => c.smul_mem_core _) dvd_rfl (P.le ⟨x, rfl⟩) ⟨0, by rw [o, smul_zero]⟩
    obtain ⟨w, rfl⟩ := P.ge m
    rw [← sh.injective ((map_nsmul ..).trans e)]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨w.1 i, by simp⟩
  obtain ⟨y, i, o, m⟩ := (hasLineAt_iff Nat.prime_two).1 (c.hasLine_core.resolve_left no 2 Nat.prime_two)
  obtain ⟨w, i⟩ := ((Window.int 2).exists_inCell (y := y)).2 (by simpa using i 1 (by omega))
  obtain ⟨x, X⟩ := P.ge (x := (0, w)) ⟨y, i, one_smul 𝔸f y ▸ m 1⟩
  have x0 : x.1 = 0 := funext fun i => by simpa using congrFun (sh.injective_pos ((congrArg Prod.fst X).trans f.pos.map_zero.symm)) i
  have cell (v : Fin j → ZMod 2) : (f.addr (fun i => (v i).val, 0)).2 = f.cell *ᵥ v := by simp
  obtain ⟨v, V⟩ : ∃ v, f.cell *ᵥ v = w := Finite.surjective_of_injective ((injective_iff_map_eq_zero f.cell.mulVecLin).2 fun v e =>
    funext fun i => by simpa using even _ ((cell v).trans e) i) w
  obtain rfl : v = 0 := funext fun i => by simpa [x0] using even (((fun i => ((v i).val : ℤ), 0) : f.Atom) - x) (by rw [map_sub, Prod.snd_sub, cell, X, V, sub_self]) i
  exact o ((Window.inCell_zero (N := .int 2)).1 (by rwa [← V, mulVec_zero] at i))

theorem atoms_ne_core (s : c.z = 0) (h : t ∈ c.times N.mod) (r : (c.ball N t).rank = n) : c.atoms N t ≠ N.image c.core := fun e => by
  obtain ⟨u, z, m⟩ := c.hasRealLine_core ((c.inTube_iff N).2 ⟨t, h, r⟩)
  refine infinite_of_injOn_mapsTo (f := fun a : ℝ => (a • u, 0)) (fun _ _ _ _ e => smul_left_injective ℝ z (congrArg Prod.fst e)) (fun a i => ?_)
    (Icc_infinite one_pos) (c.finite_atoms N s h ‖u‖)
  exact ⟨e.ge ⟨0, Window.inCell_zero.2 (zero_mem _), m a⟩, by rw [norm_smul, Real.norm_of_nonneg i.1]; exact mul_le_of_le_one_left (norm_nonneg u) i.2⟩

theorem flip_time (S : c.Atomic s) : c.flip M (c.time M s) = c.mirror.time M (-s) := by rw [flip, S.radius_time M]

theorem flip_mem (h : t ∈ c.fullTimes M) : c.flip M t ∈ c.mirror.fullTimes M := by
  obtain ⟨s, S, rfl⟩ := (c.mem_fullTimes M).1 h
  exact (c.mirror.mem_fullTimes M).2 ⟨_, S.mirror.1, (c.flip_time M S.1).symm⟩

theorem flip_flip (h : t ∈ c.fullTimes M) : c.mirror.flip M (c.flip M t) = t := by
  obtain ⟨s, S, rfl⟩ := (c.mem_fullTimes M).1 h
  rw [c.flip_time M S.1, c.mirror.flip_time M S.mirror.1.1, neg_neg, mirror_mirror]

theorem strictAntiOn_flip : StrictAntiOn (c.flip M) (c.fullTimes M) := fun _ h _ k l => by
  obtain ⟨a, A, rfl⟩ := (c.mem_fullTimes M).1 h
  obtain ⟨b, B, rfl⟩ := (c.mem_fullTimes M).1 k
  rw [c.flip_time M A.1, c.flip_time M B.1]
  exact (c.mirror.timed M).mono B.mirror.1.1 A.mirror.1.1 (neg_lt_neg (((c.timed M).mono.lt_iff_lt A.1 B.1).1 l))

theorem before_flip (h : t ∈ c.fullTimes M) (φ) : c.before M t (Test.mirror φ) + c.mirror.before M (c.flip M t) φ = c.G (Test.mirror φ) := by
  rw [c.before_eq_upto M h.1, c.mirror.before_eq_upto M (c.flip_mem M h).1]
  obtain ⟨s, S, rfl⟩ := (c.mem_fullTimes M).1 h
  rw [c.flip_time M S.1, S.1.radius_time M, S.mirror.1.1.radius_time M, ← mirror_G, ← c.mirror.upto_add_mirror (-s), neg_neg, mirror_mirror, add_comm]

end Grand.Chain
