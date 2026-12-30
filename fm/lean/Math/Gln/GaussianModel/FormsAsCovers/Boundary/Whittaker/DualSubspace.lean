import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Weights
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Main

namespace FormsAsCovers.Boundary.Whittaker
open Grand Grand.Limit Grand.𝔸 Filter Topology Set
open Matrix hiding vec
open Grand.Chain (box)
open GaussianFoundations.Ideles (Adele)
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {𝓕 : Filter (P × ℝ)} {x y : AdelicVector n}
  {g g' : Test (Fin n) ℝ} {Λ : Frame n j}

structure Beyond (S : Support P n) (𝓕 : Filter (P × ℝ)) : Prop where
  lt (R : ℝ) {Z} : Small S.chain Z → ∀ᶠ q in 𝓕, R * S.band q.1 + Z q.1 < q.2
  le {a} : a ∈ S.cells → ∀ᶠ q in 𝓕, q.2 ≤ a q.1

def IsPersistentVector (late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ) (𝓕 : Filter (P × ℝ)) (x : AdelicVector n) : Prop := ∀ g, IsBump g x → ∀ᶠ q in 𝓕, q.2 ≤ late g q.1

theorem isPersistentVector_zero : IsPersistentVector late 𝓕 0 := fun _ b => by simpa [b.zero] using b.pos

theorem bump_smul (b : IsBump g x) {r : ℝ} (p : 0 < r) : IsBump (r • g) x := ⟨fun v => mul_nonneg p.le (b.1 v), by simp [b.zero], mul_pos p b.pos⟩

theorem bump_ne (b : IsBump g x) : x ≠ 0 := fun z => by simpa [z, b.zero] using b.pos

theorem IsPersistentVector.mul_le (a : IsPersistentVector late 𝓕 x) (b : IsBump g x) {K : ℝ} (p : 0 < K) : ∀ᶠ q in 𝓕, K * q.2 ≤ late g q.1 := by
  simpa [le_inv_mul_iff₀ p] using a _ (bump_smul b (inv_pos.2 p))

theorem exists_bump (z : x ≠ 0) {O} (o : O ∈ 𝓝 (adelicCoordinates n x)) : ∃ g, IsBump g x ∧ (∀ v, g v ≤ 1) ∧ tsupport g ⊆ O \ {0} :=
  have ⟨φ, one, b, _, s⟩ := Test.exists_plateau (isCompact_singleton (x := adelicCoordinates n x)) ((isOpen_interior (s := O)).sdiff (isClosed_singleton (x := 0)))
    (singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 o, EmbeddingLike.map_ne_zero_iff.2 z⟩)
  ⟨φ, ⟨fun y => (b y).1, image_eq_zero_of_notMem_tsupport fun m => (s m).2 rfl, by simp [one]⟩, fun v => (b v).2, s.trans (sdiff_subset_sdiff_left interior_subset)⟩

theorem exists_lower (b : IsBump g x) (b' : IsBump g' x) {O} (o : O ∈ 𝓝 (adelicCoordinates n x)) :
    ∃ φ, IsBump φ x ∧ (∀ v, φ v ≠ 0 → v ∈ O) ∧ ∀ v, φ v ≤ g v ∧ φ v ≤ g' v := by
  obtain ⟨r, p, l⟩ := exists_between (lt_min b.pos b'.pos)
  obtain ⟨φ, i, one, s⟩ := exists_bump (bump_ne b) (inter_mem o (((g.continuous.min g'.continuous).tendsto _).eventually (lt_mem_nhds l)))
  refine ⟨_, bump_smul i p, fun v h => (s (subset_tsupport _ (right_ne_zero_of_mul h))).1.1, fun v => le_min_iff.1 ?_⟩
  by_cases z : φ v = 0
  · simp [z, b.1 v, b'.1 v]
  · exact (mul_le_of_le_one_right p.le (one v)).trans (s (subset_tsupport _ z)).1.2.out.le

theorem Beyond.not_near [𝓕.NeBot] (b : Beyond S 𝓕) (a : ∀ i, IsPersistentVector late 𝓕 (Λ i)) : ¬Near late S.Vertical 0 Λ := by
  rintro ⟨g, i, c, m, R, Z, s, h⟩
  obtain ⟨q, x, y, z⟩ := ((b.lt R s).and ((b.le m).and (eventually_all.2 fun k => a k _ (i k)))).exists
  obtain l | ⟨u, m, l⟩ := h q.1
  · exact x.not_ge (y.trans l)
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 (Multiset.zero_add _ ▸ m)
    exact x.not_ge ((z k).trans ((le_abs_self _).trans l))

variable [Divisors P]

theorem second_half_mono (h : Halves S early late) (b : IsBump g x) (b' : IsBump g' x) (l : ∀ v, g v ≤ g' v) : late g ≤ late g' := by
  simpa using (h.nonneg (φ := g' - g) (fun v => sub_nonneg.2 (l v)) (by simp [b.zero, b'.zero])).2

theorem exists_beyond (h : Halves S early late) (z : ∀ i, Λ i ≠ 0) (far : ¬Near late S.Vertical 0 Λ) : ∃ 𝓕 : Filter _, 𝓕.NeBot ∧ Beyond S 𝓕 ∧ ∀ i, IsPersistentVector late 𝓕 (Λ i) := by
  choose g₀ b₀ using fun i => exists_isBump (z i)
  obtain ⟨a₀, m₀⟩ := S.nonempty
  let T : Set (Set (P × ℝ)) := {s | ∃ g : Fin j → _, (∀ i, IsBump (g i) (Λ i)) ∧ ∃ a ∈ S.cells, ∃ R Z, Small S.chain Z ∧
    ∀ q : P × ℝ, R * S.band q.1 + Z q.1 < q.2 → q.2 ≤ a q.1 → (∀ i, q.2 ≤ late (g i) q.1) → q ∈ s}
  refine ⟨⟨T, ⟨g₀, b₀, a₀, m₀, 0, 0, .zero, by simp⟩, fun ⟨g, b, a, m, R, Z, s, k⟩ l => ⟨g, b, a, m, R, Z, s, fun q x y z => l (k q x y z)⟩, ?_⟩,
    ⟨mt empty_mem_iff_bot.2 ?_⟩, ⟨fun R Z s => ⟨g₀, b₀, a₀, m₀, R, Z, s, fun _ x _ _ => x⟩, fun m => ⟨g₀, b₀, _, m, 0, 0, .zero, fun _ _ x _ => x⟩⟩,
    fun i g b => ⟨Function.update g₀ i g, by grind, a₀, m₀, 0, 0, .zero, fun _ _ _ x => by simpa using x i⟩⟩
  · rintro _ _ ⟨g, b, a, m, R, Z, s, k⟩ ⟨g', b', a', m', R', Z', s', k'⟩
    choose φ i _ l using fun i => exists_lower (b i) (b' i) univ_mem
    obtain ⟨c, m, u, u'⟩ := S.directed a m a' m'
    refine ⟨φ, i, c, m, max R R', _, s.abs.add s'.abs, fun q x y z => ?_⟩
    have := S.band_nonneg q.1
    exact ⟨k q (x.trans_le' (by gcongr <;> simp; grind)) (y.trans (u _)) fun k => (z k).trans (second_half_mono h (i k) (b k) (fun v => (l k v).1) _),
      k' q (x.trans_le' (by gcongr <;> simp; grind)) (y.trans (u' _)) fun k => (z k).trans (second_half_mono h (i k) (b' k) (fun v => (l k v).2) _)⟩
  · refine fun ⟨g, b, a, m, R, Z, s, k⟩ => far ⟨g, b, a, m, R, Z, s, fun p => by_contra fun o => ?_⟩
    simp only [not_or, not_le, not_exists, not_and, zero_add, Multiset.forall_mem_map_iff, Finset.mem_val, Finset.mem_univ, true_implies] at o
    obtain ⟨ρ, x, y, z⟩ := ((eventually_le_nhds o.1).and (eventually_all.2 fun i => eventually_le_nhds (o.2 i))).exists_gt
    exact k (p, ρ) x y fun i => (z i).trans_eq (abs_of_nonneg ((h.nonneg (b i).1 (b i).2).2 p))

variable (S late) in
structure Spans : Prop where
  sub {𝓕 : Filter _} {x y : AdelicVector n} : Beyond S 𝓕 → IsPersistentVector late 𝓕 x → IsPersistentVector late 𝓕 y → IsPersistentVector late 𝓕 (x - y)
  smul {𝓕 : Filter _} {x : AdelicVector n} (a : Fld n) : Beyond S 𝓕 → IsPersistentVector late 𝓕 x → IsPersistentVector late 𝓕 (algebraMap _ (Adele (Fld n)) a • x)
  narrow : ∃ U ∈ 𝓝 (0 : AdelicVector n), ∀ 𝓕, 𝓕.NeBot → Beyond S 𝓕 → ∀ x ∈ U, IsPersistentVector late 𝓕 x → x = 0

theorem Spans.sum (s : Spans S late) (b : Beyond S 𝓕) (a : ∀ i, IsPersistentVector late 𝓕 (Λ i)) (ξ : Fin j → Fld n) :
    IsPersistentVector late 𝓕 (∑ i, algebraMap _ (Adele (Fld n)) (ξ i) • Λ i) :=
  Finset.sum_induction _ _ (fun _ _ x y => by simpa using s.sub b x (s.sub b isPersistentVector_zero y)) isPersistentVector_zero fun i _ => s.smul _ b (a i)

variable {c : P → Chain n} {w r : ℝ} {D M : ℕ}

omit [HasField n] in
theorem tiny_local (C : Half.AtomFamily c w r D M) {X : Euc (Fin n)} (l : g.level ∣ M) (z : g 0 = 0)
    (s : ∀ v, g v ≠ 0 → ‖real v - X‖ ≤ r / 2 ∧ finite v ∈ lattice (Fin n) (D : ℚ)⁻¹) : Tiny c fun p => half (c p) w g - g (C.label X p) * C.life X p := by
  simpa [z, fun p => (C.hasSum_local (fun v h => (s v h).1) p).tsum_eq] using C.sum (fun v h => (s v h).2) fun u v m =>
    (g.hasLevel.mono (l.trans C.dvd) C.mod_ne_zero).periodic (by simpa [sub_eq_zero] using m.1) (by simpa using m.2)

theorem survives_sub (U : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) (e : ∀ g p, late g p = half (c p) w g) (deep : ∀ {Z}, Tiny c Z → ∀ᶠ q in 𝓕, |Z q.1| < q.2)
    (ax : IsPersistentVector late 𝓕 x) (ay : IsPersistentVector late 𝓕 y) (zx : x ≠ 0) (zy : y ≠ 0) : IsPersistentVector late 𝓕 (x - y) := fun g₀ b₀ => by
  obtain ⟨ρ, cloud⟩ := Half.exists_atomFamily U f hw
  obtain ⟨D, ⟨ne, -⟩, mx, my, mz⟩ := (g₀.hasLevel.eventually.and ((eventually_mem_lattice (finite (adelicCoordinates n x))).and
    ((eventually_mem_lattice (finite (adelicCoordinates n y))).and (eventually_mem_lattice (finite (adelicCoordinates n (x - y))))))).exists
  have : NeZero D := ⟨ne⟩
  have pos := half_pos (cloud D 1).some.radius_pos
  have nb {X} (m : finite X ∈ lattice (Fin n) (D : ℚ)⁻¹) : ∀ᶠ v in 𝓝 X, ‖real v - real X‖ ≤ ρ / D / 2 ∧ finite v ∈ lattice (Fin n) (D : ℚ)⁻¹ :=
    (((continuous_sub_right X).tendsto' X 0 (sub_self X)).eventually_mem (Chain.box_mem_nhds pos (q := (D : ℚ)⁻¹) (by simpa))).mono
      fun v h => ⟨by simpa using h.1, by simpa using add_mem h.2 m⟩
  obtain ⟨g, b, s, le⟩ := exists_lower b₀ b₀ (nb mz)
  obtain ⟨κ, p, lt⟩ := exists_between b.pos
  obtain ⟨O, o, V, v, big⟩ := mem_nhds_prod_iff.1 <| ((g.continuous.comp' (f := fun v : (_ × _) × _ => v.1.1 - v.1.2 + v.2) (by fun_prop)).tendsto'
    ((adelicCoordinates n x, adelicCoordinates n y), 0) _ (by simp)).eventually (lt_mem_nhds lt)
  obtain ⟨O₁, o₁, O₂, o₂, sub⟩ := mem_nhds_prod_iff.1 o
  obtain ⟨R, pR, N, nz, small⟩ := Chain.exists_box_subset v
  obtain ⟨g₁, b₁, one₁, s₁⟩ := exists_bump zx (inter_mem o₁ (nb mx))
  obtain ⟨g₂, b₂, one₂, s₂⟩ := exists_bump zy (inter_mem o₂ (nb my))
  have : NeZero N := ⟨nz⟩
  obtain ⟨C⟩ := cloud D (N * g.level * (g₁.level * g₂.level))
  filter_upwards [ax.mul_le b₁ (K := 2 / κ + 2) (by positivity), ay.mul_le b₂ (K := 2 / κ + 2) (by positivity), deep C.tiny,
    deep (tiny_local C (.mul_right (dvd_mul_left ..) _) b.zero s),
    deep (tiny_local C (.mul_left (dvd_mul_right ..) _) b₁.zero fun v h => (s₁ (subset_tsupport _ h)).1.2),
    deep (tiny_local C (.mul_left (dvd_mul_left ..) _) b₂.zero fun v h => (s₂ (subset_tsupport _ h)).1.2)] with ⟨q, t⟩ l₁ l₂ z err e₁ e₂
  simp only [e, abs_lt] at l₁ l₂ z err e₁ e₂ ⊢
  have pt : 0 < 2 / κ * t := mul_pos (by positivity) (by linarith)
  have atom (g : Test (Fin n) ℝ) (X) (one : ∀ v, g v ≤ 1) (l : 2 / κ * t + t < g (C.label X q) * C.life X q) :
      ∃ a : C.Atom q, C.pos a ∈ tsupport g ∧ 2 / κ * t + t < C.age a := by
    obtain h | ⟨a, -, h, k⟩ := C.duration_eq_zero_or_exists_atom X q
    · rw [h] at l; linarith
    rw [h, k] at l
    exact ⟨a, subset_tsupport _ fun h => by rw [h] at l; linarith, l.trans_le (mul_le_of_le_one_left (C.age_pos a).le (one _))⟩
  obtain ⟨a₁, m₁, old₁⟩ := atom g₁ (real (adelicCoordinates n x)) one₁ (by linarith)
  obtain ⟨a₂, m₂, old₂⟩ := atom g₂ (real (adelicCoordinates n y)) one₂ (by linarith)
  replace big (v) (m : v ∈ V) : κ < g (C.pos a₁ - C.pos a₂ + v) := @big ((C.pos a₁, C.pos a₂), v) ⟨sub ⟨(s₁ m₁).1.1, (s₂ m₂).1.1⟩, m⟩
  have old := lt_min old₁ old₂
  obtain ⟨d, m, age⟩ := C.sub (a := a₁) (b := a₂) (fun h => p.not_gt (by simpa [h, b.zero] using big 0 (mem_of_mem_nhds v))) (by linarith)
  replace big := big _ (small ⟨m.1.trans pR.le, lattice_le_of_dvd (.mul_right (dvd_mul_right ..) _) m.2⟩)
  rw [add_sub_cancel] at big
  obtain ⟨h, k⟩ := C.label_eq (s _ (p.trans big).ne').1
  have mono := half_nonneg (c q) (w := w) (φ := g₀ - g) (fun v => sub_nonneg.2 (le v).1) (by simp [b.zero, b₀.zero])
  have := mul_le_mul big.le (show 2 / κ * t ≤ C.age d by linarith) pt.le (b.1 _)
  rw [h, k] at err
  rw [← mul_assoc, mul_div_cancel₀ _ p.ne'] at this
  rw [map_sub] at mono
  linarith

theorem spans_half (U : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) (e : ∀ g p, late g p = half (c p) w g) (s : ∀ {Z}, Tiny c Z → Small S.chain Z) :
    Spans S late := by
  have deep {𝓕} (b : Beyond S 𝓕) {Z} (t : Tiny c Z) : ∀ᶠ q in 𝓕, |Z q.1| < q.2 := by simpa using b.lt 0 (s t.abs)
  have smul {𝓕 x} (a : Fld n) (b : Beyond S 𝓕) (h : IsPersistentVector late 𝓕 x) : IsPersistentVector late 𝓕 (algebraMap _ (Adele (Fld n)) a • x) := fun g i => by
    lift a to (Fld n)ˣ using Ne.isUnit fun z => bump_ne i (by simp [z])
    filter_upwards [h.mul_le (g := multGL n a⁻¹ • g) ⟨fun _ => i.1 _, by simp [i.zero], by
      rw [Test.act_apply, map_inv, inv_inv, val_multGL, multIn_adelicCoordinates]; exact i.pos⟩ two_pos, deep b (tiny_half_mult U f hw a⁻¹ g)] with q l z
    rw [e] at l ⊢; linarith [abs_lt.1 z]
  refine ⟨fun {𝓕 x y} b ax ay => ?_, smul, ?_⟩
  · obtain rfl | zx := eq_or_ne x 0
    · simpa using smul (-1) b ay
    obtain rfl | zy := eq_or_ne y 0
    · simpa
    exact survives_sub U f hw e (deep b) ax ay zx zy
  obtain ⟨O, o, t⟩ := tiny_half_of_subset U f hw
  refine ⟨_, (continuous_adelicCoordinates₃ n).tendsto' 0 0 (map_zero _) (eventually_mem_nhds_iff.2 o), fun 𝓕 _ b x m a => by_contra fun z => ?_⟩
  obtain ⟨g, i, -, s⟩ := exists_bump z m
  obtain ⟨q, l, z⟩ := ((a g i).and (deep b (t g s))).exists
  rw [e] at l; linarith [abs_lt.1 z]

end FormsAsCovers.Boundary.Whittaker
