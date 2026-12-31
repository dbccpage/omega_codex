import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.FibreTransport

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open Filter Topology Set Transport Layers Layers.Family
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {F : Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {U : P → ℝ}

theorem on_empty (s : F.Small D) (l : U ≤ 0) : F.HasDeepNormOnLayer t D U 0 := by
  refine ⟨1, one_pos, Deep.of_linear fun ε p => ⟨0, fun θ _ => .of_forall fun i Y E f => ?_⟩⟩
  rw [posPart_of_nonpos l, smul_zero] at f
  obtain ⟨c, -, k⟩ := (eventually_dom (zero_mem F.base) (slight_pos d)).exists
  rw [smul_zero] at k
  have z := s.killedByEquation_of_isFine le_rfl k f
  rw [show k.deg i = 0 from Subtype.ext (smul_zero _), Frame.KilledByEquation, FormsAsCovers.Tests.Cox.form_zero] at z
  rw [(additive_value (t i)).zero (RamanujanBound.FinPart.isZero_iff.2 ((FormsAsCovers.Tests.Mods.avoids_one _).isZero (FormsAsCovers.Tests.Mods.nil_of_kills z)))]
  simpa using mul_nonneg p.le (size_nonneg (F.h i) E)

variable (d) in
theorem exists_on_times : ∃ C ≥ (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃F : Family X⦄ ⦃t D U u a x⦄, F.Small D → U ∈ F.base → u ∈ F.base → 0 ≤ u → 0 < x →
    F.Dom x u → 0 ≤ a → F.HasDeepNormOnLayer t D (U ⊓ u) a → F.HasDeepNormOnLayer (F.times u t) D U (C * (x * a)) := by
  obtain ⟨C, C0, times⟩ := exists_times d
  have := tiny_pos (d := d)
  refine ⟨C / tiny d, by positivity, fun P _ X F t D U u a x s mU m p x0 k a0 on => ?_⟩
  obtain ⟨y, y0, s, z, z0, on⟩ := s.nest on mU m
  have q : 0 ≤ (tiny d / x) • u := by positivity
  have := times (F := F.ray p m) s ⟨tiny d / x, rfl⟩ q ((k.smul (by positivity)).mono (div_mul_cancel₀ _ x0.ne').le) a0 (t := t)
    ⟨z / (tiny d / x), by positivity, show F.Deep t (F.add (_ • ((tiny d / x) • u)⁺) _) a by
      rwa [posPart_of_nonneg q, smul_smul, div_mul_cancel₀ _ (by positivity), ← posPart_of_nonneg p]⟩
  refine ⟨y, y0, imp (smul (F := F) this (x / tiny d)) (le_of_eq (by rw [abs_of_pos (by positivity)]; ring)) fun i Y E f => ⟨f, ?_⟩⟩
  have := value_times (t := t) k k (tiny d / x - 1) E
  rw [sub_smul, one_smul, sub_add_cancel] at this
  change _ = _ * value (F.times ((tiny d / x) • u) t i) E
  rw [this]; field_simp; ring

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_spare : ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → ∀ ⦃S : Scale X⦄ ⦃A f⦄ (s : S.IsSlow A f) ⦃t⦄ ⦃D : S.I → Set (P → ℝ)⦄ ⦃U W G G' a c⦄,
    (∀ i, AreSmall X.self (D i) (δ • ⟨S.U, S.deg⟩ : Deg S.H)) → 0 ≤ a → 0 ≤ c → {U, W, G, G'} ⊆ (S.base : Set (P → ℝ)) → 0 ≤ U → f ≤ W →
    (∃ x > (0 : ℝ), (convex P).Dominates (x • A) G⁺) → S.fits.family.HasDeepNormOnLayer (S.fits.family.times U t) D (G' ⊓ W) a →
    (∀ ε > 0, ∀ ⦃κ⦄ (m : κ ∈ Ioc 0 (1 / 2)), letI F := (s.fits m).family; ∃ R ∈ S.base, (∃ k : ℝ, G⁺ ≤ k • ((R - U)⁺ + W)) ∧ F.HasDeepNormOnLayer (F.times U t) D (R - U) c ∧
      ∃ x > 0, F.Dom x (U ⊓ R⁺) ∧ F.HasDeepNormOnLayer t D (R ⊓ W) (ε / x)) → S.fits.family.HasDeepNormOnLayer (S.fits.family.times U t) D (G ⊓ G') (C * a) := by
  obtain ⟨δ, δ0, fibre⟩ := Scale.exists_fibre d
  obtain ⟨C, C0, times⟩ := exists_on_times d
  have := price_one_le_frameConstant d; have := cost_twist_constant_pos d 1; have s0 := slight_pos d
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e ≤ δ ∧ e ≤ slight d / 2 := ⟨_, lt_min δ0 (half_pos s0), min_le_left .., min_le_right ..⟩
  refine ⟨4 * price d ^ 6, by positivity, e, e0, fun P _ X spare S A f s t D U W G G' a c small a0 c0 mem U0 fW ⟨x, x0, slow⟩ torsion each => ?_⟩
  obtain ⟨mU, mW, mG, mG'⟩ : U ∈ S.base ∧ W ∈ S.base ∧ G ∈ S.base ∧ G' ∈ S.base := by simpa [insert_subset_iff] using mem
  have W0 : 0 ≤ W := let ⟨_, _, G, _⟩ := s.grid; G.first.1.trans fW
  have inf {u v} := inf_mem (F := S.fits.family) (u := u) (v := v)
  have less {b y} (k : S.Fits b) (l : e ≤ y) (i) : AreSmall X.self (D i) (y • k.family.h i) :=
    (small i).more S.U.2 (show S.U.1 + _ - S.U.1 ∈ (convex P).Convex by rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem (S.pos i).le k.convex) (e0.le.trans l) l
  have sm {b} (k : S.Fits b) : k.family.Small D := less k (by linarith)
  have dom {b} (k : S.Fits b) (l : b - A ∈ (convex P).Convex) : k.family.Dom e ((e / x) • G⁺) := fun i => by
    have rest := (convex P).Convex.smul_mem e0.le (add_mem S.U.2 ((convex P).Convex.smul_mem (S.pos i).le l))
    have p := (mul_pos (S.pos i) (div_pos e0 x0)).le
    constructor
    · convert add_mem rest ((convex P).Convex.smul_mem p slow.1) using 1; match_scalars <;> field_simp; simp
    · convert add_mem rest ((convex P).Convex.smul_mem p slow.2) using 1; match_scalars <;> field_simp; simp
  obtain ⟨y, ⟨y0, thin⟩, -, le⟩ := ((eventually_dom (F := S.fits.family) (S.posPart (inf mG mG')) (half_pos s0)).and (Ioc_mem_nhdsGT (div_pos e0 x0))).exists
  have p := smul_nonneg y0.le (posPart_nonneg (G ⊓ G'))
  have q := smul_nonneg (div_pos e0 x0).le (posPart_nonneg G)
  refine ⟨y, y0, fibre spare s (D := S.fits.family.add ((e / x) • G⁺) D) (c := 2 * price d ^ 3 * (2 * price d ^ 3 * (c + 1))) (by positivity) (fun i Y E f => ?_)
    (fun κ m i => ?_) fun ε ε0 κ m => ?_⟩
  · exact (f.fewer (subset_insert ..)).on (Z := thin.deg i) (smul_nonneg (S.pos i).le p) ((sm S.fits).killedByEquation_of_isFine p (thin.mono (half_le_self s0.le)) f)
      (smul_le_smul_of_nonneg_left (smul_le_smul le (posPart_mono inf_le_left) y0.le (posPart_nonneg G)) (S.pos i).le)
  · have k := (dom (s.fits m) (by rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem m.1.le S.B.2)).mono e1
    exact Layers.small_insert (Z := k.deg i) (less _ e1 i) (smul_nonneg (S.pos i).le q) (k.dom i)
  obtain ⟨η, η0, ⟨η1, η2⟩, η3⟩ := (eventually_mem_nhdsWithin.and (((eventually_mul C one_pos).and (eventually_mul C ε0)).and
    (eventually_mul (4 * price d ^ 6 * cost d 1 * C) ε0))).exists
  replace η0 : 0 < η := η0
  obtain ⟨R, mR, ⟨k, cover⟩, bound, z, z0, size, tors⟩ := each η η0 m
  have mD := inf mU (S.posPart mR); have mQ := sub_mem mU mD; have mL := sub_mem mR mU
  have split {b} (k : S.Fits b) {i} {Y : X.Over} (E : Y.Cx S.H) :
      value (k.family.times (U - U ⊓ R⁺) t i) E = value (k.family.times U t i) E - value (k.family.times (U ⊓ R⁺) t i) E := by
    simpa [neg_add_eq_sub] using value_times (F := k.family) (t := t) (i := i) (k.family.scaled mD).choose_spec.2 (k.family.scaled mU).choose_spec.2 (-1) E
  have zero {b} (k : S.Fits b) : k.family.HasDeepNormOnLayer (k.family.times U t - k.family.times (U ⊓ R⁺) t) D (R - U) 0 := by
    obtain ⟨w, p, l⟩ := k.family.scaled mQ
    obtain ⟨v, v0, deep⟩ := times (F := k.family) (t := t) (sm k) mL mQ (sub_nonneg.2 inf_le_left) p l le_rfl
      (on_empty (F := k.family) (sm k) fun p => by dsimp [PosPart.posPart]; clear * -; grind)
    exact ⟨v, v0, imp deep (by rw [mul_zero, mul_zero]) fun _ _ E f => ⟨f, (split k E).symm⟩⟩
  have sub {b U a a'} (k : S.Fits b) {t t' : k.family.Tests} (p : k.family.HasDeepNormOnLayer t D U a) (q : k.family.HasDeepNormOnLayer t' D U a') (m : U ∈ S.base) : k.family.HasDeepNormOnLayer (t - t') D U (a + a') :=
    sub_eq_add_neg t t' ▸ p.add (q.imp fun _ => .imp_right fun q => neg_one_smul ℝ t' ▸ mono (smul q (-1)) (by simp)) (sm k) m
  have lower {b U V a} (k : S.Fits b) {t : k.family.Tests} (p : k.family.HasDeepNormOnLayer t D U a) (m : V ∈ S.base) (l : ∀ p, V p ≤ max (U p) 0) : k.family.HasDeepNormOnLayer t D V a :=
    (sm k).on p m 1 ((sup_le l le_sup_right).trans (one_smul ..).ge)
  have slim := s.fits m
  replace tors := times (F := slim.family) (t := t) (a := η / z) (sm slim) mW mD (le_inf U0 (posPart_nonneg R)) z0 size (by positivity)
    (lower slim tors (inf mW mD) fun p => by dsimp [PosPart.posPart]; clear * -; grind)
  rw [mul_div_cancel₀ _ z0.ne'] at tors
  replace cover : G⁺ ≤ max k 1 • ((R - U)⁺ + W) := cover.trans (by gcongr; simp)
  refine ⟨(s.fits m).family.times (U ⊓ R⁺) t, ?_, (lower slim tors s.mem fun p => le_max_of_le_left (fW p)).mono η2.le fun _ => subset_insert .., ?_⟩
  · have first := sub slim bound (zero slim) mL
    rw [sub_sub_cancel] at first
    exact Small.deep (F := (s.fits m).family.ray (posPart_nonneg G) (S.posPart mG)) (sm slim) (c := e / x)
      ((sm slim).on ((sm slim).union (first.mono (by simp)) (tors.mono (by linarith only [η1, c0])) (by positivity) mL mW) mG _
        (cover.trans_eq (by rw [posPart_of_nonneg W0, posPart_of_nonneg (add_nonneg (posPart_nonneg _) W0)]))) (by positivity) ⟨_, rfl⟩ q le_rfl
      ((dom (s.fits m) (by rw [add_sub_cancel_left]; exact (convex P).Convex.smul_mem m.1.le S.B.2)).mono e2)
  have more : S.fits.family.HasDeepNormOnLayer (S.fits.family.times (U ⊓ R⁺) t) D W (cost d 1 * (C * η)) := tors.imp fun _ => .imp_right fun k =>
    deep_more (H := fun _ => S.H) (h := slim.family.h) (h' := S.fits.family.h) k (by positivity) <| .of_forall fun i => ⟨(slim.family.ample i).nef,
      show S.U.1 + S.N i • S.B.1 - (S.U.1 + S.N i • _) ∈ (convex P).Convex by
        rw [add_sub_add_left_eq_sub, ← smul_sub]; exact (convex P).Convex.smul_mem (S.pos i).le slim.1⟩
  have both := (sm S.fits).union ((zero S.fits).mono (by positivity)) 
    (sub S.fits torsion (lower S.fits more (inf mG' mW) fun _ => le_max_of_le_left inf_le_right) (inf mG' mW))
    (by positivity) mL (inf mG' mW)
  refine mono (F := S.fits.family) (Small.deep (F := S.fits.family.ray (posPart_nonneg _) (S.posPart (inf mG mG'))) (sm S.fits) (c := y)
    ((sm S.fits).on both (inf mG mG') (max k 1) fun p => ?_) (by positivity) ⟨_, rfl⟩ p le_rfl thin) (by linarith only [η3])
  have h := cover p; have w := W0 p; have one := le_max_right k 1; have r := posPart_nonneg (R - U) p
  generalize max k 1 = K at h one; generalize (R - U)⁺ = T at h r
  dsimp [PosPart.posPart] at h w r ⊢
  rw [max_eq_left (add_nonneg r (le_max_right ..))]
  obtain l | l := le_total (W p) (G' p)
  · rw [min_eq_right l, max_eq_left w]; exact (max_le_max_right _ (min_le_left ..)).trans h
  grw [min_eq_left l, ← one, ← r, min_le_right]; simp

end FormsAsCovers.Summit.Boundary
