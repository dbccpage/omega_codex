import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsOfBoxSums
import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsOfFlatSets

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone Hadamard HeightLimitLattices HadamardCones
universe u v w
variable {X : Type u} {Y : Type v} {Y' : Type w} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]
  [MetricSpace Y'] [Hadamard Y'] [HCone Y'] {K D C A B : Set X} {x y z c p h F : X} {σ ρ : X → X} {r : X → Y} {lo : X → Y'}
  {E : IsometryFamily X} {E' : IsometryFamily Y} {τ : Y}

def ShOn (D : Set X) (f : X → Y) : Prop := ∀ x ∈ D, nrm (f x) = nrm x ∧ ∀ y ∈ D, dist (f x) (f y) ≤ dist x y
structure See (K : Set X) (r : X → Y) : Prop where
  cl : IsClosed K
  cn : IsClosedUnderAddSmul K
  nrm : ∀ x ∈ K, nrm (r x) = nrm x
  iso : ∀ x ∈ K, ∀ y ∈ K, dist (r x) (r y) = dist x y
def Lower (E : IsometryFamily X) (K : Set X) (r : X → Y) (τ : Y) : Prop := ∀ σ ∈ E.S, ∀ y ∈ K, σ y ∈ K ∧ ip (r y) τ ≤ ip (r (σ y)) τ

theorem ShOn.ip (s : ShOn D lo) (a : x ∈ D) (b : y ∈ D) : ip x y ≤ ip (lo x) (lo y) := by
  have := pow_le_pow_left₀ dist_nonneg ((s x a).2 y b) 2
  rw [dist_sq_eq, dist_sq_eq, (s x a).1, (s y b).1] at this; linarith
theorem ShOn.of (s : Sh r) : ShOn D r := fun x _ => ⟨s.2 x, fun y _ => by simpa using s.1.dist_le_mul x y⟩
theorem See.sh (s : See K r) : ShOn K r := fun x a => ⟨s.nrm x a, fun y b => (s.iso x a y b).le⟩
theorem See.ip (s : See K r) (a : x ∈ K) (b : y ∈ K) : ip (r x) (r y) = ip x y := by
  have := dist_sq_eq (r x) (r y)
  rw [s.iso x a y b, dist_sq_eq, s.nrm x a, s.nrm y b] at this; linarith
theorem See.inj (s : See K r) (a : x ∈ K) (b : y ∈ K) (e : r x = r y) : x = y := dist_eq_zero.1 (by rw [← s.iso x a y b, e, dist_self])
theorem See.isoOn (s : See K r) : IsoOn K r := ⟨fun t x a => eq_of_sq (by
    rw [coneInner_smul_right, s.ip (s.cn.smul t a) a, s.nrm _ (s.cn.smul t a), nrm_smul, nrm_smul, s.nrm x a, coneInner_smul_left, coneInner_self]
    exact le_of_eq (by ring)), fun x a y b => ⟨s.iso x a y b, eq_of_sq (by
  have := coneInner_box_superadditive (r (x ⊞₂ y)) (r x) (r y)
  have m := s.cn.box a b
  rw [s.ip m a, s.ip m b, coneInner_comm _ x, coneInner_comm _ y, inner_box_self₄, box_comm x y, inner_box_self₄, box_comm y x, coneInner_comm y x] at this
  rw [s.nrm _ m, nrm_box_sq, nrm_box_sq, s.nrm x a, s.nrm y b, s.ip a b]; linarith)⟩⟩
theorem See.of (c : IsClosed K) (k : IsClosedUnderAddSmul K) (i : IsoOn K r) : See K r := ⟨c, k, fun x a => by
  have := (i.2 x a 0 k.zero).1
  rwa [i.zero k] at this, fun x a y b => (i.2 x a y b).1⟩
theorem See.cconv (s : See K r) : IsClosedConvexNonempty K := ⟨s.cl, s.cn.geodesically_convex, 0, s.cn.zero⟩
theorem See.lip (s : See K r) : LipschitzWith 1 fun x => r (proj K x) := .of_dist_le_mul fun x y => by
  rw [s.iso _ (proj_mem s.cconv x) _ (proj_mem s.cconv y)]; exact (proj_lip s.cconv).dist_le_mul x y
theorem See.pre (s : See K r) {T : Set Y} (t : IsClosedConvex T) : IsClosedConvex {x | x ∈ K ∧ r x ∈ T} := by
  have := t.pre (.of s.cl s.cn) s.lip fun x a y b => by rw [proj_eq_self s.cconv a, proj_eq_self s.cconv b, s.iso x a y b]
  convert this using 3 with x
  exact and_congr_right fun a => by rw [proj_eq_self s.cconv a]
theorem See.mono (s : See K r) (c : IsClosed D) (k : IsClosedUnderAddSmul D) (l : D ⊆ K) : See D r := ⟨c, k, fun x a => s.nrm x (l a), fun x a y b => s.iso x (l a) y (l b)⟩
theorem See.comp (s : See K r) {f : Y → Y'} (i : Iso f) : See K fun x => f (r x) :=
  ⟨s.cl, s.cn, fun x a => (i.nrm_eq _).trans (s.nrm x a), fun x a y b => (i.dist_eq _ _).trans (s.iso x a y b)⟩
theorem See.lim (s : See K r) {u : ℕ → X} (m : ∀ J, u J ∈ K) (t : Tendsto (fun J => dist (r (u J)) τ) atTop (𝓝 0)) :
    ∃ x ∈ K, Tendsto u atTop (𝓝 x) ∧ r x = τ := by
  have e := fun J => proj_eq_self s.cconv (m J)
  obtain ⟨x, a, b, c⟩ := exists_lim (k := τ) s.cl m s.lip (fun J J' => by rw [e, e, s.iso _ (m J) _ (m J')]) (by simpa only [e] using t)
  exact ⟨x, a, b, by rwa [proj_eq_self s.cconv a] at c⟩
theorem See.image (s : See K r) : IsClosed (r '' K) ∧ IsClosedUnderAddSmul (r '' K) := ⟨isSeqClosed_iff_isClosed.1 fun u t m k => by
  choose x a b using m
  obtain ⟨y, c, -, d⟩ := s.lim a (by simpa only [b] using tendsto_iff_dist_tendsto_zero.1 k)
  exact ⟨y, c, d⟩, cone_image_of_isoOn s.isoOn s.cn s.cn le_rfl⟩
theorem Lower.of (a : ∀ σ ∈ E.S, ∃ σ', Iso σ' ∧ σ' τ = τ ∧ ∀ y ∈ K, σ y ∈ K ∧ r (σ y) = σ' (r y)) : Lower E K r τ := fun σ m y b => by
  obtain ⟨σ', i, f, e⟩ := a σ m
  exact ⟨(e y b).1, by rw [(e y b).2, ← i.cone_inner_map_map, f]⟩

theorem P1 (c : IsClosed C) (k : IsClosedUnderAddSmul C) (z : X) : proj C z ∈ C ∧ ip z (proj C z) = nrm (proj C z) ^ 2 ∧ nrm (proj C z) ≤ nrm z ∧
    ∀ y ∈ C, ip z y ≤ ip (proj C z) y ∧ dist z (proj C z) ^ 2 + dist (proj C z) y ^ 2 ≤ dist z y ^ 2 := by
  have v : IsClosedConvexNonempty C := ⟨c, k.geodesically_convex, 0, k.zero⟩
  have a := ip_proj_variance₂ v k.2.1 z
  refine ⟨proj_mem v z, a.1, by simpa [nrm, proj_eq_self v k.zero] using (proj_lip v).dist_le_mul z 0, fun y b => ⟨a.2 y b, ?_⟩⟩
  rw [dist_sq_eq, dist_sq_eq, dist_sq_eq]; linarith [a.1, a.2 y b]
theorem P2c (v : IsClosedConvexNonempty C) (i : LipschitzWith 1 σ) (m : MapsTo σ C C) (f : σ z = z) : σ (proj C z) = proj C z :=
  proj_unique v (m (proj_mem v z)) (by simpa [f] using i.dist_le_mul z (proj C z))
theorem P3 (c : IsClosedConvex D) (m : F ∈ D) (s : ∀ σ ∈ E.S, ∀ y ∈ D, σ y ∈ D) : E.av F ∈ D := IsometryFamily.average_mem_of_closedConvex c (IsometryFamily.orb_le m s)
theorem S0 (e : x ⊞₂ F = y ⊞₂ F) (z : X) : ip x z + ip F z ≤ ip (y ⊞₂ F) z := by
  rw [← e, coneInner_comm x, coneInner_comm F, coneInner_comm _ z]; exact coneInner_box_superadditive _ _ _
theorem nrm_le (a : nrm x ^ 2 ≤ ip y x) : nrm x ≤ nrm y := by
  have := sq_nonneg (dist y x)
  rw [dist_sq_eq] at this
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by linarith)
theorem least_uniq (v : IsClosedConvex C) {m : ℝ} (l : ∀ z ∈ C, m ≤ nrm z ^ 2) (a : x ∈ C) (b : y ∈ C) (a' : nrm x ^ 2 ≤ m) (b' : nrm y ^ 2 ≤ m) : x = y := by
  have k : IsClosedConvexNonempty C := ⟨v.1, v.2, x, a⟩
  have q : ∀ z ∈ C, nrm z ^ 2 ≤ m → z = proj C 0 := fun z c d => proj_unique k c (by
    rw [dist_comm 0, dist_comm 0]
    exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (d.trans (l _ (proj_mem k 0))))
  rw [q x a a', ← q y b b']

theorem fix_conj {a b g : X → X} (i : Function.Injective g) (e : a (g z) = g (b z)) (f : g z = z) (k : a z = z) : b z = z :=
  i (by rw [← e, f, k])
theorem drop_fix (k : E.Comm ρ) (i : Iso ρ) (f : ρ (c ⊞₂ x) = c ⊞₂ x) (fr : E.Free x) (o : E.Pos x) (m : c ∈ E.Fix) (q : 0 ≤ ip x c) : ρ c = c := by
  have := k.fix i f
  rwa [fr.drop o m q] at this
theorem See.av (s : See K r) (m : x ∈ K) (e : ∀ σ ∈ E.S, ∀ y ∈ K, σ y ∈ K ∧ ∃ σ' ∈ E'.S, r (σ y) = σ' (r y))
    (e' : ∀ σ' ∈ E'.S, ∀ y ∈ K, ∃ σ ∈ E.S, r (σ y) = σ' (r y)) : E.av x ∈ K ∧ r (E.av x) = E'.av (r x) ∧
      ∀ τ, dist (r (E.av x)) (E'.av τ) ≤ dist (r x) τ := by
  have a := P3 (.of s.cl s.cn) m fun σ b y c => (e σ b y c).1
  have q : E'.av (r x) = r (E.av x) := IsometryFamily.mean_eq_of_inner_fixed_le (fun σ' b => let ⟨σ, c, d⟩ := e' σ' b _ a; by rw [← d, E.average_mem_fix x σ c])
    (by rw [s.ip m a, s.nrm _ a, (E.norm_mean_le_and_inner_mean_eq_sq x).2]) fun n c => (P3 (s.pre (closedConvex_setOf_le_inner₂ n _)) ⟨m, le_refl (HCone.ip (r x) n)⟩ fun σ b y d =>
      ⟨(e σ b y d.1).1, by
        obtain ⟨σ', a', e⟩ := (e σ b y d.1).2
        rw [mem_setOf_eq, e, (IsometryFamily.norm_eq_and_inner_fixed_eq_of_mem_orbit (IsometryFamily.Orb.step a' IsometryFamily.Orb.refl)).2 n c]; exact d.2⟩).2
  exact ⟨a, q.symm, fun τ => q ▸ by simpa using E'.lipschitzWith_one_mean.dist_le_mul (r x) τ⟩
theorem See.free (s : See K r) (m : x ∈ K) (e : ∀ σ ∈ E.S, ∀ y ∈ K, σ y ∈ K ∧ ∃ σ' ∈ E'.S, r (σ y) = σ' (r y))
    (e' : ∀ σ' ∈ E'.S, ∀ y ∈ K, ∃ σ ∈ E.S, r (σ y) = σ' (r y)) (f : E'.Free (r x)) : E.Free x := by
  obtain ⟨a, b, -⟩ := s.av m e e'
  exact IsometryFamily.free_iff.2 (nrm_eq_zero.1 (by rw [← s.nrm _ a, b, IsometryFamily.free_iff.1 f, nrm_zero]))
theorem ort (f : ∀ x ∈ co A, E.Free x) (m : B ⊆ E.Fix) (q : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ ip x y) : Perp A B :=
  .of_le (cone_convexHull A) E.cone_fixedSet (sub_co A) m q f

theorem up_lower (s : See K r) (m : F ∈ K) (l : Lower E K r τ) : E.av F ∈ K ∧ ip (r F) τ ≤ ip (r (E.av F)) τ :=
  P3 (s.pre (closedConvex_setOf_le_inner₂ τ _)) ⟨m, le_refl (ip (r F) τ)⟩ fun σ a y b => ⟨(l σ a y b.1).1, le_trans b.2 (l σ a y b.1).2⟩
theorem up_upper (s : ShOn D lo) (m : F ∈ D) (m' : E.av F ∈ D) {g : ℕ → Y' → Y'} {J : ℕ}
    (f : ∀ i < J, Iso (g i) ∧ g i (lo (E.av F)) = lo (E.av F)) : J * nrm (E.av F) ≤ nrm (boxSum (fun i => g i (lo F)) J) := by
  have a := (Finset.sum_le_sum fun i k => show nrm (E.av F) ^ 2 ≤ ip (lo (E.av F)) (g i (lo F)) by
    obtain ⟨b, c⟩ := f i (Finset.mem_range.1 k)
    rw [← c, b.cone_inner_map_map, ← (E.norm_mean_le_and_inner_mean_eq_sq F).2, coneInner_comm F]; exact s.ip m' m).trans (sum_ip_le_ip_boxSum₂ _ _ J)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  have c := nrm_le (x := (J : ℝ≥0) • lo (E.av F)) (y := boxSum (fun i => g i (lo F)) J) (by
    rw [nrm_smul, coneInner_smul_right, NNReal.coe_natCast, (s _ m').1, coneInner_comm]; nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) J)])
  rwa [nrm_smul, (s _ m').1] at c
theorem up_count (s : See K r) (m : F ∈ K) (l : Lower E K r τ) (a : nrm τ ^ 2 ≤ ip (r F) τ) (s' : ShOn D lo) (i : K ⊆ D) {g : ℕ → Y' → Y'} {J : ℕ}
    (J0 : 0 < J) (f : ∀ i < J, Iso (g i) ∧ ∀ z ∈ D ∩ E.Fix, g i (lo z) = lo z) {ε : ℝ}
    (n : nrm (boxSum (fun i => g i (lo F)) J) ^ 2 ≤ J ^ 2 * (nrm τ ^ 2 + ε)) : E.av F ∈ K ∧ dist (r (E.av F)) τ ^ 2 ≤ ε := by
  obtain ⟨b, c⟩ := up_lower s m l
  have d := (pow_le_pow_left₀ (mul_nonneg J.cast_nonneg (nrm_nonneg _)) (up_upper s' (i m) (i b) fun k q =>
    ⟨(f k q).1, (f k q).2 _ ⟨i b, E.average_mem_fix F⟩⟩) 2).trans n
  rw [mul_pow] at d
  have e := le_of_mul_le_mul_left d (by positivity)
  exact ⟨b, by rw [dist_sq_eq, s.nrm _ b]; linarith⟩

def FixedPointsOver (E : IsometryFamily X) (D : Set X) (c : X) : Set X := D ∩ E.Fix ∩ {z | nrm c ^ 2 ≤ ip z c}
structure LowerBoundData (E : IsometryFamily X) (D : Set X) (c : X) (lo : X → Y') (s : Y' → Y') : Prop where
  cl : IsClosed D
  cn : IsClosedUnderAddSmul D
  mem : c ∈ D
  sh : ShOn D lo
  iso : Iso s
  fix : ∀ z ∈ D ∩ E.Fix, s (lo z) = lo z
  perp : ip (lo c) (s (lo c)) ≤ 0
variable {s : Y' → Y'}
theorem LowerBoundData.cc (d : LowerBoundData E D c lo s) : IsClosedConvex (FixedPointsOver E D c) := ((IsClosedConvex.of d.cl d.cn).inter (.of E.fix_closed E.cone_fixedSet)).inter (closedConvex_setOf_le_inner₂ _ _)
theorem LowerBoundData.two (d : LowerBoundData E D c lo s) (m : z ∈ FixedPointsOver E D c) : 2 * nrm c ^ 2 ≤ ip (lo z) (lo c ⊞₂ s (lo c)) ∧ nrm (lo c ⊞₂ s (lo c)) ^ 2 ≤ 2 * nrm c ^ 2 := by
  have a := coneInner_box_superadditive (lo z) (lo c) (s (lo c))
  have b := d.iso.cone_inner_map_map (lo z) (lo c)
  rw [d.fix z m.1] at b
  have := (le_trans m.2 (d.sh.ip m.1.1 d.mem))
  exact ⟨by linarith, by rw [nrm_box_sq, d.iso.nrm_eq, (d.sh c d.mem).1]; linarith [d.perp]⟩
theorem sq_le {x y : X} {m : ℝ} (a : m ≤ ip x y) (b : nrm y ^ 2 ≤ m) : m ≤ nrm x ^ 2 := by
  have := sq_nonneg (dist x y)
  rw [dist_sq_eq] at this; linarith
theorem LowerBoundData.low (d : LowerBoundData E D c lo s) (m : z ∈ FixedPointsOver E D c) : 2 * nrm c ^ 2 ≤ nrm z ^ 2 := (d.sh z m.1.1).1 ▸ sq_le (d.two m).1 (d.two m).2
theorem LowerBoundData.uniq (d : LowerBoundData E D c lo s) (a : x ∈ FixedPointsOver E D c) (b : y ∈ FixedPointsOver E D c) (a' : nrm x ^ 2 ≤ 2 * nrm c ^ 2) (b' : nrm y ^ 2 ≤ 2 * nrm c ^ 2) : x = y :=
  least_uniq d.cc (fun _ => d.low) a b a' b'
theorem LowerBoundData.down (d : LowerBoundData E D c lo s) (k : See K r) (i : K ⊆ D) (m : c ∈ K) (l : Lower E K r τ) (a : nrm c ^ 2 ≤ ip (r c) τ)
    (n : nrm τ ^ 2 ≤ 2 * nrm c ^ 2) : proj (FixedPointsOver E D c) 0 ∈ K ∩ FixedPointsOver E D c ∧ r (proj (FixedPointsOver E D c) 0) = τ ∧ nrm τ ^ 2 = 2 * nrm c ^ 2 := by
  obtain ⟨⟨y, b, e⟩, q, t, u⟩ := P1 k.image.1 k.image.2 τ
  rw [← e] at q t u
  have o : y ∈ FixedPointsOver E D c := ⟨⟨i b, fun σ g => k.inj (l σ g y b).1 b (eq_of_sq (by
    have := (u _ ⟨_, (l σ g y b).1, rfl⟩).1
    have w := (l σ g y b).2
    rw [k.nrm _ (l σ g y b).1, (E.iso σ g).nrm_eq, ← k.nrm y b, coneInner_comm]
    rw [coneInner_comm, coneInner_comm _ τ] at w; linarith))⟩, by
      rw [mem_setOf_eq, ← k.ip b m]; exact (a.trans_eq (coneInner_comm _ _)).trans (u _ ⟨c, m, rfl⟩).1⟩
  have w := d.low o
  rw [← k.nrm y b] at w
  have f : r y = τ := eq_of_sq (by rw [coneInner_comm, q]; linarith)
  have v : IsClosedConvexNonempty (FixedPointsOver E D c) := ⟨d.cc.1, d.cc.2, y, o⟩
  have g : y = proj (FixedPointsOver E D c) 0 := proj_unique v o (by
    rw [dist_comm 0, dist_comm 0]
    exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by
      have := d.low (proj_mem v 0); rw [← k.nrm y b, f]; exact n.trans this))
  exact g ▸ ⟨⟨b, o⟩, f, n.antisymm (f ▸ w)⟩
theorem LowerBoundData.nest (d : LowerBoundData E D c lo s) (m : p ∈ FixedPointsOver E D c) (n : nrm p ^ 2 ≤ 2 * nrm c ^ 2) (mh : h ∈ D ∩ E.Fix) (o : ip p h = 0) (oc : 0 ≤ ip h c)
    (ol : ip (lo c ⊞₂ s (lo c)) (lo h) ≤ 0) (i : Iso σ) (fc : σ c = c) (fh : σ h = h) (f : σ (p ⊞₂ h) ∈ D ∩ E.Fix) : Arr σ p h := by
  have a : nrm c ^ 2 ≤ ip (p ⊞₂ h) c := by
    have := coneInner_box_superadditive c p h
    have b : nrm c ^ 2 ≤ ip p c := m.2
    rw [coneInner_comm c, coneInner_comm c, coneInner_comm c] at this; linarith
  have b : nrm h ^ 2 ≤ ip (p ⊞₂ h) h := by rw [coneInner_comm, box_comm, inner_box_self₄, coneInner_comm, o, add_zero]
  have e : nrm (p ⊞₂ h) ^ 2 ≤ 2 * nrm c ^ 2 + nrm h ^ 2 := by rw [nrm_box_sq, o]; linarith
  refine ⟨i, o, fh, least_uniq (d.cc.inter (closedConvex_setOf_le_inner₂ h (nrm h ^ 2))) (fun z q => ?_) ⟨⟨f, ?_⟩, ?_⟩
    ⟨⟨⟨d.cn.box m.1.1 mh.1, E.cone_fixedSet.box m.1.2 mh.2⟩, a⟩, b⟩ (by rwa [i.nrm_eq]) e⟩
  · have t := d.two q.1
    have u := le_trans q.2 (d.sh.ip q.1.1.1 mh.1)
    refine (d.sh z q.1.1.1).1 ▸ sq_le (y := (lo c ⊞₂ s (lo c)) ⊞₂ lo h) (le_trans (by linarith [t.1]) (coneInner_box_superadditive _ _ _)) ?_
    rw [nrm_box_sq _ (lo h), (d.sh h mh.1).1]; linarith [t.2]
  · rwa [mem_setOf_eq, ← congrArg (ip _) fc, i.cone_inner_map_map]
  · rwa [mem_setOf_eq, ← congrArg (ip _) fh, i.cone_inner_map_map]

end TranscendenceDegreeOne.E
