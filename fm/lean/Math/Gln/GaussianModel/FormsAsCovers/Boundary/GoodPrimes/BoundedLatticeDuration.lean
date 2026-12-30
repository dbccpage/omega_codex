import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FiniteTubes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.LatticeChains
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.MirrorCoordinates

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.𝔸 Set MeasureTheory NumberField
open FormsAsCovers.Tube hiding fibre
open FormsAsCovers.Graph.Horoball (ball lat At move int dual)
open FormsAsCovers.Graph
open scoped Matrix
variable {n : ℕ} {c : Chain n} {w s s' B V : ℝ} {g : GL (Fin n) ℝ}

theorem minkowski (hw : 0 < w) (h : ∀ u ∈ lat g.1, ‖u‖ < w → u = 0) : w ^ n ≤ |g.1.det| := by
  by_contra! l
  have pos := abs_pos.2 g.det_ne_zero
  have : Countable (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ _))
  obtain ⟨⟨x, m⟩, ne, short⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (s := Matrix.toLin' g.1 ⁻¹' Metric.ball 0 w)
    (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume) (by simp [Matrix.mulVec_neg]) ((convex_ball 0 w).linear_preimage _) (by
      rw [Measure.addHaar_preimage_linearMap _ (by simpa using g.det_ne_zero), Real.volume_pi_ball _ hw, ← ENNReal.ofReal_mul (abs_nonneg _),
        ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
      simpa [lt_inv_mul_iff₀' pos, mul_pow])
  choose v e using ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ x).1 m
  have := h _ (Horoball.mem_lat.2 ⟨v, congrArg _ (funext e : int v = x)⟩) (by simpa using short)
  exact ne (Subtype.ext (Matrix.eq_zero_of_mulVec_eq_zero g.det_ne_zero this))

theorem Sparse.det (h : Sparse c ((n + 1) * w) s) (S : c.Atomic s) (hw : 0 < w) (l : lat g.1 ≤ ball c s) : w ^ n ≤ |g.1.det| :=
  minkowski hw fun u m short => congrArg WithLp.ofLp <| h _ ((Horoball.mem_points S).2 (l m)) <| by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    grw [Finset.sum_le_card_nsmul _ _ (w ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans short.le) 2]
    rw [Finset.card_fin, nsmul_eq_mul, mul_pow]
    gcongr; nlinarith [n.cast_nonneg (α := ℝ)]

theorem span_ball (z : c.z = 0) (S : c.Atomic s) (S' : c.mirror.Atomic (-s)) : Submodule.span ℝ (ball c s : Set (Fin n → ℝ)) = ⊤ := by
  by_contra ne
  obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  obtain ⟨u, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective f
  exact S'.lineless.no_line ⟨WithLp.toLp 2 u, by simpa using ne, fun t =>
    Horoball.mem_mirror_stab (w := t • u) z S fun v m => by rw [smul_dotProduct, show u ⬝ᵥ v = 0 from le (Submodule.subset_span m), smul_zero]⟩

theorem time_move (z : c.z = 0) (S : c.Atomic s) (g) : (move c g).time 1 s + c.G (Chain.join g 1 • Chain.origin n) = c.time 1 s := by
  have e (x) : x ∈ win (Chain.join g 1) ↔ x ∈ win 1 := by rw [mem_window_iff_mem_lattice, Horoball.join_inv, Horoball.join_apply, mem_adelicLattice_one_iff]; rfl
  exact ((hour_le z S fun x _ _ => (e x).1).antisymm (hour_le z S fun x _ _ => (e x).2)).trans hour_one

theorem time_mem (a : At c g s) : (move c g).time 1 s ∈ Ico (start (move c g)) (stop (move c g)) :=
  have b := Horoball.at_move.2 a
  a.stays.stay_eq ▸ (Horoball.mem_stay b.atomic).2 b.eq

structure Lasts (c : Chain n) (B V : ℝ) : Prop where
  sharp : c.z = 0
  sharp' : c.mirror.z = 0
  nonneg : 0 ≤ V
  le {g : GL (Fin n) ℝ} : Stays (move c g) → |g.1.det| ∈ Icc B B⁻¹ → duration (move c g) ≤ V

theorem isZLattice (z : c.z = 0) (S : c.Atomic s) (S' : c.mirror.Atomic (-s)) : Module.Finite ℤ (ball c s) ∧ Module.finrank ℤ (ball c s) = n := by
  have : DiscreteTopology (ball c s).toIntSubmodule := continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact <|
    tendsto_cofinite_cocompact_iff.2 fun K k => ((Horoball.finite_ball S k).preimage Subtype.val_injective.injOn).subset fun x m => ⟨m, x.2⟩
  have : IsZLattice ℝ (ball c s).toIntSubmodule := ⟨span_ball z S S'⟩
  exact ⟨ZLattice.module_finite ℝ (ball c s).toIntSubmodule, (ZLattice.rank ℝ (ball c s).toIntSubmodule).trans (by simp)⟩

theorem exists_at (z : c.z = 0) (S : c.Atomic s) (S' : c.mirror.Atomic (-s)) (e : (Fin n → ℤ) ≃+ ball c s) : ∃ g, At c g s ∧ ∀ v, g.1 *ᵥ int v = e v := by
  let A : Matrix (Fin n) (Fin n) ℝ := .of fun i j => (e (Pi.single j 1)).1 i
  have apply (v) : A *ᵥ int v = e v := DFunLike.congr_fun (show A.mulVecLin.toAddMonoidHom.comp int = (ball c s).subtype.comp e.toAddMonoidHom by ext; simp [A]) v
  have eq : ball c s = lat A := AddSubgroup.ext fun u => by
    simp only [Horoball.mem_lat, apply]
    exact ⟨fun m => ⟨e.symm ⟨u, m⟩, by simp⟩, fun ⟨v, h⟩ => h ▸ (e v).2⟩
  have unit : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.1 <| LinearMap.range_eq_top (f := A.mulVecLin).1 <| top_unique <|
    (span_ball z S S').ge.trans (Submodule.span_le.2 fun u m => have ⟨_, h⟩ := Horoball.mem_lat.1 (eq ▸ m); ⟨_, h⟩)
  exact ⟨unit.unit, ⟨z, S, eq⟩, apply⟩

theorem Lasts.time_sub (h : Lasts c (w ^ n) V) (hw : 0 < w) {m : ℕ} (big : (w ^ n)⁻¹ < 2 ^ m * w ^ n) (S : c.Atomic s') (S' : c.mirror.Atomic (-s))
    (a : Sparse c ((n + 1) * w) s') (b : Sparse c.mirror ((n + 1) * w) (-s)) (l : s ≤ s') : c.time 1 s' - c.time 1 s ≤ m * V := by
  have z := h.sharp
  have pos := h.nonneg
  have mono := ((c.beginsSharp z).timed 1).mono
  have basis {r} (m : r ∈ Icc s s') : ∃ g, At c g r := by
    have R' := S'.mono (neg_le_neg m.1)
    obtain ⟨_, rank⟩ := isZLattice z (S.mono m.2) R'
    exact (exists_at z (S.mono m.2) R' (Module.finBasisOfFinrankEq ℤ _ rank).equivFun.symm.toAddEquiv).imp fun _ => And.left
  have range {g r} (k : At c g r) (m : r ∈ Icc s s') : |g.1.det| ∈ Icc (w ^ n) (w ^ n)⁻¹ := by
    refine ⟨a.det S hw (k.eq ▸ Horoball.ball_mono m.2), (le_inv_comm₀ (by positivity) (abs_pos.2 g.det_ne_zero)).1 ?_⟩
    obtain ⟨t, l₁, l₂⟩ := exists_between (time_mem k).2
    obtain ⟨q, Q, rfl⟩ := (move c g).exists_time (k.stays.mem_times l₂)
    have lt := (((move c g).beginsSharp k.stays.sharp).timed 1).mono.lt_iff_lt (atomic_smul.2 k.atomic) Q |>.1 l₁
    obtain ⟨Q', e, e'⟩ := k.stays.flip_time Q ⟨(time_mem k).1.trans_lt l₁, l₂⟩
    have := (Horoball.ball_move_eq fun _ => Horoball.ball_move_mirror).1 ((Horoball.mem_stay Q').1 (k.stays.mirror.mem (by linarith) (by linarith [(time_mem k).1])))
    simpa [dual] using b.det S' hw (this.ge.trans (Horoball.ball_mono (by linarith [m.1])))
  suffices ∀ (m : ℕ) r g, At c g r → r ∈ Icc s s' → (w ^ n)⁻¹ < 2 ^ m * |g.1.det| → c.time 1 r - c.time 1 s ≤ m * V from
    have ⟨g, k⟩ := basis ⟨l, le_rfl⟩
    this m _ g k ⟨l, le_rfl⟩ (big.trans_le (by gcongr; exact (range k ⟨l, le_rfl⟩).1))
  intro m
  induction m with
  | zero => exact fun r g k m l => ((range k m).2.not_gt (by simpa using l)).elim
  | succ m ih => ?_
  intro r g k mem big
  push_cast
  obtain early | late := le_total (c.time 1 r - V) (c.time 1 s)
  · linarith [show 0 ≤ m * V by positivity]
  obtain ⟨q, Q, e⟩ := c.exists_time (c.isLowerSet_times 1 (sub_le_self _ pos) (k.atomic.time_mem 1))
  have le : q ≤ r := (mono.le_iff_le Q k.atomic).1 (by linarith)
  have mem' : q ∈ Icc s s' := ⟨(mono.le_iff_le (S.mono l) Q).1 (by linarith), le.trans mem.2⟩
  obtain ⟨g', k'⟩ := basis mem'
  have double : 2 * |g.1.det| ≤ |g'.1.det| := le_of_not_gt fun lt => by
    have same : At c g q := ⟨z, Q, k'.eq.trans (Horoball.lat_eq_of_det (k.eq ▸ k'.eq ▸ Horoball.ball_mono le) lt).1⟩
    have : stop _ - start _ ≤ V := h.le k.stays (range k mem)
    linarith [(time_mem same).1, (time_mem k).2, time_move z Q g, time_move z k.atomic g]
  linarith [ih q g' k' mem' (by grw [← double, ← mul_assoc, ← pow_succ]; exact big)]

theorem Lasts.mirror (h : Lasts c B V) (hB : 0 < B) : Lasts c.mirror B (B⁻¹ * V) := by
  have := h.nonneg
  refine ⟨h.sharp', by simpa using h.sharp, by positivity, fun {g} s m => ?_⟩
  have s := Horoball.stays_dual s
  rw [Chain.mirror_mirror] at s
  have pos := abs_pos.2 g.det_ne_zero
  have det : |(dual g).1.det| = |g.1.det|⁻¹ := by simp [dual]
  have le := h.le s (det ▸ ⟨(le_inv_comm₀ pos hB).1 m.2, inv_anti₀ hB m.1⟩)
  rw [← s.duration_mirror, ← s.mirror.dualGL_inv_smul_mirror.2.1, Horoball.join_dual, Horoball.dual_dual, Horoball.absDet_join, det, inv_mul_le_iff₀ pos] at le
  grw [le, m.2]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem duration_le {τ} (f : c.IsFixed) (trop : Tropical c τ) (stays : Stays (move (view c 1) g)) : duration (move (view c 1) g) ≤ τ (-Real.log |g.1.det|) := by
  obtain ⟨t, m⟩ := nonempty_Ioo.2 stays.start_lt
  obtain ⟨s, S, rfl⟩ := Chain.exists_time _ (stays.mem_times m.2)
  have k : At (view c 1) g s := Horoball.at_move.1 ⟨stays.sharp, S, (Horoball.mem_stay S).1 (stays.mem m.1.le m.2)⟩
  have S' := (Horoball.atomic_smul_mirror _).1 (stays.flip_time S m).1
  let ρ : 𝓞 (Fld n) →+* Matrix (Fin n) (Fin n) ℤ := (toInt (coords n).vec).comp (algebraMap _ _)
  have hρ (a) : ρ a = toInt (coords n).vec (a • 1) := congrArg (toInt _) (Algebra.algebraMap_eq_smul_one a)
  let _ : Module (𝓞 (Fld n)) (Fin n → ℝ) := .compHom _ ((Matrix.toLinAlgEquiv' (R := ℝ)).toRingHom.comp ((Int.castRingHom ℝ).mapMatrix.comp ρ))
  let L : Submodule (𝓞 (Fld n)) (Fin n → ℝ) := ⟨(ball (view c 1) s).toAddSubmonoid, fun a u m => by
    obtain rfl | ne := eq_or_ne a 0
    · simp
    obtain ⟨x, ⟨mem, fin⟩, rfl⟩ := Horoball.mem_ball.1 m
    have o : (Units.mk0 (a : Fld n) (by simpa)).1 = a := rfl
    have i := isInt_mult o
    refine Horoball.mem_ball.2 ⟨_, ⟨conj_mult (one_mem _) (Units.mk0 (a : Fld n) (by simpa)) ▸
      (keeps_mult f (view_z.symm.trans k.sharp) o).conj _ s k.atomic x mem, i.mem fin⟩, funext fun p => ?_⟩
    rw [i, ← hρ]
    exact Prod.fst_sum⟩
  obtain ⟨fin, rank⟩ := isZLattice k.sharp k.atomic S'
  have : Module.Finite ℤ L := fin
  have : Module.Finite (𝓞 (Fld n)) L := .of_restrictScalars_finite ℤ ..
  have : Module.IsTorsionFree (𝓞 (Fld n)) L := .of_smul_eq_zero fun a u e => or_iff_not_imp_left.2 fun ne => by
    obtain ⟨N, ne, b, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
    have : N • u = 0 := by rw [← algebraMap_smul (𝓞 (Fld n)), h, mul_comm, mul_smul, e, smul_zero]
    exact Subtype.ext ((smul_eq_zero_iff_right ne).1 (congrArg Subtype.val this))
  have rank' : Module.finrank (𝓞 (Fld n)) L = frank n := Nat.eq_of_mul_eq_mul_left (fieldDegree_pos n) <| by
    rw [mul_comm _ (frank n), fieldRank_mul_finrank, fdeg, ← RingOfIntegers.rank, Module.finrank_mul_finrank]; exact rank
  let e := (Module.finBasisOfFinrankEq _ _ rank').equivFun.symm
  obtain ⟨g', k', apply⟩ := exists_at k.sharp k.atomic S' ((coords n).vec.symm.trans e.toAddEquiv)
  replace apply (v) : g'.1 *ᵥ int ((coords n).vec v) = (e v).1 := (apply _).trans (congrArg (fun v => (e v).1) ((coords n).vec.symm_apply_apply v))
  have comm (a) : g'.1 * (ρ a).map Int.cast = (ρ a).map Int.cast * g'.1 := Matrix.ext_of_mulVec_single fun j => by
    obtain ⟨v, h⟩ := (coords n).vec.surjective (Pi.single j 1)
    have cast (v) : (ρ a).map Int.cast *ᵥ int v = int (ρ a *ᵥ v) := by ext; simp [Matrix.mulVec, dotProduct]
    rw [← Horoball.int_single, ← h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cast, apply, hρ, Tube.scalar_mulVec, apply, map_smul, ← hρ]; rfl
  have linear : 1 * reframe (Chain.join g' 1) ∈ linearGL n := mul_mem (one_mem _) <| reframe_mem fun a => by
    rw [← hρ, Horoball.join_eq]
    refine Matrix.ext fun p q => Prod.ext ?_ ?_
    · simpa [Matrix.mul_apply, Prod.fst_sum, joinGL] using congrFun₂ (comm a) p q
    · simp [Matrix.mul_apply, Prod.snd_sum, joinGL, Matrix.one_apply]
  have same := k.eq.symm.trans k'.eq
  have pos : position (1 * reframe (Chain.join g' 1)) = -Real.log |g.1.det| := by
    rw [(Horoball.det_le_of_lat same.ge).antisymm (Horoball.det_le_of_lat same.le)]
    simp [position, reframe, Horoball.absDet_join]
  obtain ⟨i, le⟩ := (trop _ linear (by rw [view_reframe]; exact k'.stays)).le
  rw [pos, view_reframe] at le
  exact (Horoball.duration_le stays same).trans
    ((le_add_of_le_of_nonneg (le_add_of_nonneg_right (k'.stays.age_nonneg _)) (k'.stays.mirror.age_nonneg _)).trans le)

theorem isBase {P : Type} {c : P → Chain n} {τ : P → ℝ → ℝ} {𝒱 : PointedCone ℝ (P → ℝ)} (f : ∀ p, (c p).IsFixed) (trop : ∀ p, Tropical (c p) (τ p))
    (sharp : ∀ p, (c p).z = 0 ∧ (c p).mirror.z = 0) (nonneg : ∀ V ∈ 𝒱, 0 ≤ V) (fibres : ∀ N ≠ 0, ∃ V ∈ 𝒱, ∀ p, (c p).zp N ≤ V p ∧ (c p).mirror.zp N ≤ V p)
    (graphs : ∀ B, ∃ V ∈ 𝒱, ∀ p σ, |σ| ≤ B → τ p σ ≤ V p) : IsBase 𝒱 fun p => view (c p) 1 := by
  have z (p) : (view (c p) 1).z = 0 := by simp [sharp p]
  have z' (p) : (view (c p) 1).mirror.z = 0 := by simp [view_mirror_z, sharp p]
  have lasts {B : ℝ} (hB : 0 < B) : ∃ V ∈ 𝒱, ∀ p, Lasts (view (c p) 1) B (V p) := (graphs (-Real.log B)).imp fun V ⟨m, le⟩ =>
    ⟨m, fun p => ⟨z p, z' p, nonneg V m p, fun s k => (duration_le (f p) (trop p) s).trans (le p _ (by
      rw [abs_neg, abs_le, neg_neg, ← Real.log_inv]; exact ⟨Real.log_le_log hB k.1, Real.log_le_log (hB.trans_le k.1) k.2⟩))⟩⟩
  have main {d : P → Chain n} (lasts : ∀ {B : ℝ}, 0 < B → ∃ V ∈ 𝒱, ∀ p, Lasts (d p) B (V p))
      (fibres : ∀ N ≠ 0, ∃ V ∈ 𝒱, ∀ p, fibre (d p) N ≤ V p) : Bounds 𝒱 d := by
    refine ⟨nonneg _, fibres _, fun N w w' hw hw' => ?_⟩
    have := NeZero.pos N.mod
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (show 0 < min (w / N.mod) w' by positivity) (n + 1 : ℝ)
    obtain ⟨V, mem, lasts⟩ := lasts (pow_pos hδ n)
    obtain ⟨m, big⟩ := pow_unbounded_of_one_lt ((δ ^ n)⁻¹ / δ ^ n) one_lt_two
    refine ⟨_, 𝒱.smul_mem m.cast_nonneg mem, fun p A s S clean => stop_sub_le A (lasts p).sharp S hw (le_min_iff.1 small.le).1
      (mul_nonneg m.cast_nonneg (lasts p).nonneg) fun s' l S' sparse => (lasts p).time_sub hδ ((div_lt_iff₀ (by positivity)).1 big) S' clean.atomic sparse ?_ l⟩
    exact sparse_of_lt (lasts p).sharp' clean.atomic hw' (clean.lt (Classical.arbitrary (Atoms _ (.int 1)))) (by simpa using (le_min_iff.1 small.le).2)
  refine ⟨main lasts fun N ne => (fibres N ne).imp fun V h => ⟨h.1, fun p => by simp [fibre, sharp p, h.2 p]⟩,
    main (fun hB => ?_) fun N ne => (fibres N ne).imp fun V h => ⟨h.1, fun p => by simp [fibre, z', view_mirror_zParameter, h.2 p]⟩⟩
  obtain ⟨V, m, h⟩ := lasts hB
  exact ⟨_, 𝒱.smul_mem (inv_pos.2 hB).le m, fun p => (h p).mirror hB⟩

end FormsAsCovers.Boundary.Good
