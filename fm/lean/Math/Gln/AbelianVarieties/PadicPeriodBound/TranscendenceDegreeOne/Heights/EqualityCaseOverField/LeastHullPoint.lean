import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace TranscendenceDegreeOne.E.Co
open AbcFoundations HCone Hadamard HeightLimitLattices HadamardCones
universe u w
variable {X : Type u} [MetricSpace X] [Hadamard X] [HCone X] {x y F a b h d d₁ R : X} {η : ℝ}

theorem assoc' (p : 0 ≤ ip x F) (q : 0 ≤ ip y F) (r : ip (x ⊞₂ y) F ≤ 0) : (x ⊞₂ y) ⊞₂ F = (x ⊞₂ F) ⊞₂ y := eq_of_sq (by
  have a := coneInner_box_superadditive F x y
  have b := coneInner_box_superadditive ((x ⊞₂ F) ⊞₂ y) (x ⊞₂ y) F
  have c := coneInner_box_superadditive ((x ⊞₂ F) ⊞₂ y) x y
  have d := coneInner_box_superadditive x (x ⊞₂ F) y
  have e := coneInner_box_superadditive F (x ⊞₂ F) y
  have f := inner_box_self₄ y (x ⊞₂ F)
  have g := inner_box_self₄ F x
  rw [inner_box_self₄] at d
  rw [box_comm y] at f
  rw [box_comm F] at g
  rw [nrm_box_sq, nrm_box_sq, nrm_box_sq, nrm_box_sq, coneInner_comm (_ ⊞₂ F) (_ ⊞₂ y)]
  linarith [coneInner_comm F x, coneInner_comm F y, coneInner_comm F (x ⊞₂ y), coneInner_comm x ((x ⊞₂ F) ⊞₂ y), coneInner_comm y ((x ⊞₂ F) ⊞₂ y), coneInner_comm F ((x ⊞₂ F) ⊞₂ y), coneInner_comm y (x ⊞₂ F)])
theorem inner_add_le_inner_add_norm_mul_norm (x h F : X) : ip x (h ⊞₂ F) ≤ ip x F + nrm x * nrm h := by
  have b := product_sub_product_le x (F ⊞₂ h) F
  rw [dist_comm, dist_box_self, box_comm] at b; linarith
theorem key (s : ℕ → X → X) (i : ∀ n, Iso (s n)) (m : ∀ n n' z, s n (s n' z) = s (n + n') z) (s0 : ∀ z, s 0 z = z) {L Y : X} (fF : ∀ n, s n F = F) (fh : ∀ n, s n h = h)
    (o : ∀ z ∈ co (range (s · (d ⊞₂ R)) ∪ range (s · L)), ip z F ≤ 0) (pd : 0 ≤ ip d F) (pR : 0 ≤ ip R F) (pL : 0 ≤ ip L F) (bx : ip d F ≤ 0 → d ⊞₂ F = d₁ ⊞₂ F)
    (eY : d₁ ⊞₂ R = Y) (fl : Flat (range (s · Y))) (z : ∀ n n', n ≠ n' → ip (s n Y) (s n' Y) = 0) (eL : L ⊞₂ Y = h ⊞₂ Y) (pY : 0 ≤ ip Y h) (hF : ip h F = 0) :
    ∃ w, (∀ B, IsClosedConvex B → (∀ n, s n (d ⊞₂ R) ⊞₂ s n L ∈ B) → w ∈ B) ∧ nrm w ≤ nrm h ∧ nrm h ^ 2 ≤ ip w (h ⊞₂ F) := by
  let E := IsometryFamily.of s i
  have O : ∀ x, E.orb x ⊆ range (s · x) := fun x => IsometryFamily.orb_le ⟨0, s0 x⟩ (by rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩; exact ⟨_, (m _ _ _).symm⟩)
  have fF' : F ∈ E.Fix := IsometryFamily.fix_of.2 fF
  have fh' : h ∈ E.Fix := IsometryFamily.fix_of.2 fh
  have fr : E.Free Y := IsometryFamily.free_of_flat (s := (s · Y)) (fun n => IsometryFamily.Orb.step (E := E) (mem_range_self n) IsometryFamily.Orb.refl) fl fun n n' e => (z n n' e).le
  have ps : E.Pos Y := fun y k => by
    obtain ⟨n, rfl⟩ := O _ k
    by_cases e : 0 = n
    · subst e; simp only [s0, coneInner_self]; positivity
    · simpa only [s0] using (z 0 n e).ge
  have mV := fun n => sub_co _ (mem_union_left (range (s · L)) (mem_range_self (f := (s · (d ⊞₂ R))) n))
  have mL := fun n => sub_co _ (mem_union_right (range (s · (d ⊞₂ R))) (mem_range_self (f := (s · L)) n))
  have oV := o _ (mV 0)
  have oT := o _ ((cone_convexHull _).box (mV 0) (mL 0))
  simp only [s0] at oV oT
  have pV : ip d F + ip R F ≤ ip (d ⊞₂ R) F := by simpa only [coneInner_comm F] using coneInner_box_superadditive F d R
  have b := bx (by linarith)
  have p₁ : 0 ≤ ip d₁ F := by
    have := congrArg (ip F) b
    rw [box_comm d, box_comm d₁, inner_box_self₄, inner_box_self₄, coneInner_comm, coneInner_comm F] at this; linarith
  have pYF : 0 ≤ ip Y F := by
    have := coneInner_box_superadditive F d₁ R
    rw [eY] at this; simp only [coneInner_comm F] at this; linarith
  have P := (fr.perp (B := {h, F}) (by rintro _ (rfl | rfl) <;> assumption) (by rintro _ (rfl | rfl) <;> assumption)).assoc
  have e₁ : (d ⊞₂ R) ⊞₂ F = Y ⊞₂ F := by rw [assoc' pd pR oV, b, ← assoc' p₁ pR (eY ▸ fr _ fF'), eY]
  have e₂ : ((d ⊞₂ R) ⊞₂ L) ⊞₂ F = (h ⊞₂ F) ⊞₂ Y := by
    rw [assoc' (by linarith) pL oT, e₁, ← assoc' pYF pL (by rw [box_comm, eL, box_comm, P.2.2.1, hF]), box_comm Y, eL, box_comm h, ← P.1, box_comm]
  have mT : E.orb ((d ⊞₂ R) ⊞₂ L) ⊆ range fun n => s n (d ⊞₂ R) ⊞₂ s n L := fun y k => let ⟨n, e⟩ := O _ k; ⟨n, ((i n).box _ _).symm.trans e⟩
  have pp : Perp {F} (E.orb ((d ⊞₂ R) ⊞₂ L)) := .of_le (isCone_ray₂ F) (cone_convexHull _) (singleton_subset_iff.2 ⟨1, one_smul _ _⟩)
    (fun y k => by obtain ⟨n, rfl⟩ := mT k; exact (cone_convexHull _).box (mV n) (mL n))
    (by
      intro x e y k
      rw [mem_singleton_iff.1 e, coneInner_comm, (IsometryFamily.norm_eq_and_inner_fixed_eq_of_mem_orbit k).2 _ fF']
      have := coneInner_box_superadditive F (d ⊞₂ R) L
      simp only [coneInner_comm F] at this
      linarith)
    (by rintro _ ⟨r, rfl⟩ y k; rw [coneInner_smul_left, coneInner_comm]; exact mul_nonpos_of_nonneg_of_nonpos r.2 (o y k))
  have e₃ := IsometryFamily.mean_boxAdd_of_perp_orbit fF' pp
  rw [box_comm, e₂, fr.drop ps (E.cone_fixedSet.box fh' fF') P.2.1.ge] at e₃
  have q : ip F (E.av ((d ⊞₂ R) ⊞₂ L)) = 0 := pp _ (sub_co _ rfl) _ (E.average_mem_hull_orbit _)
  have n := congrArg (nrm · ^ 2) e₃
  simp only [nrm_box_sq, q, hF] at n
  refine ⟨E.av ((d ⊞₂ R) ⊞₂ L), fun B c k => IsometryFamily.average_mem_of_closedConvex c fun y a => by obtain ⟨n, rfl⟩ := mT a; exact k n,
    (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by linarith), ?_⟩
  rw [e₃, box_comm F, inner_box_self₄, coneInner_comm, q]; linarith
theorem closedConvex_sublevel_displacement {D : Set X} {f : X → X} (k : IsClosedUnderAddSmul D) (c : IsClosed D) (i : IsoOn D f) (η : ℝ) : IsClosedConvex {z | z ∈ D ∧ dist (f z) z ≤ η} := by
  have s := See.of c k i
  have e : ∀ z ∈ D, f (proj D z) = f z := fun z m => by rw [proj_eq_self s.cconv m]
  have : {z | z ∈ D ∧ dist (f z) z ≤ η} = D ∩ {z | dist (f (proj D z)) z ≤ η} := ext fun z => and_congr_right fun m => by rw [mem_setOf_eq, e z m]
  rw [this]
  refine ⟨c.inter (isClosed_le (s.lip.continuous.dist continuous_id) continuous_const), fun x a y b t ht => ⟨k.geodesically_convex x a.1 y b.1 t ht, ?_⟩⟩
  have q := map_geo s.lip (x := x) (y := y) (by rw [e x a.1, e y b.1, s.iso x a.1 y b.1]) ht
  have := dist_geo_geo (f (proj D x)) (f (proj D y)) x y ht
  have a' : _ ≤ η := a.2
  have b' : _ ≤ η := b.2
  rw [mem_setOf_eq, q]
  nlinarith [mul_le_mul_of_nonneg_left a' (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left b' ht.1]
theorem cc_dir {B : ℕ → Set X} (m : Monotone B) (c : ∀ n, GConvex (B n)) : IsClosedConvex (closure (⋃ n, B n)) := ⟨isClosed_closure, fun x a y b t ht =>
  map_mem_closure₂ (f := fun x y => geo x y t) (LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun p q => by
    have := dist_geo_geo p.1 p.2 q.1 q.2 ht
    have a : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have b : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    simp only [Function.uncurry, NNReal.coe_one]
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left b ht.1])) a b fun x a y b =>
    let ⟨n, a⟩ := mem_iUnion.1 a; let ⟨n', b⟩ := mem_iUnion.1 b
    mem_iUnion.2 ⟨max n n', c _ x (m (le_max_left _ _) a) y (m (le_max_right _ _) b) t ht⟩⟩
def Fol (V L : ℕ → X) (a b : X) (η : ℝ) : Prop := ∀ I : ℕ, ∃ (D : Set X) (f : X → X), IsClosedUnderAddSmul D ∧ IsClosed D ∧ IsoOn D f ∧ (∀ i, V i ∈ D ∧ L i ∈ D) ∧
  (∀ i < I, dist (f (V i)) (V i) ≤ η) ∧ (∀ i < I, f (L i) = L i) ∧ ∀ z ∈ D, dist a (f z) ≤ dist b z
variable {V L : ℕ → X}
theorem Fol.lim (h : Fol V L a b η) {B : ℕ → Set X} (s : ∀ I D f, IsClosedUnderAddSmul D → IsClosed D → IsoOn D f → (∀ i, V i ∈ D ∧ L i ∈ D) →
    (∀ i < I, dist (f (V i)) (V i) ≤ η) → (∀ i < I, f (L i) = L i) → B I ⊆ {z | z ∈ D ∧ dist (f z) z ≤ η}) : ∀ z ∈ closure (⋃ n, B n), dist a z ≤ dist b z + η :=
  closure_minimal (t := {z | dist a z ≤ dist b z + η}) (iUnion_subset fun I z m => by
    obtain ⟨D, f, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h I
    have := s I D f h₁ h₂ h₃ h₄ h₅ h₆ m
    exact (dist_triangle a (f z) z).trans (add_le_add (h₇ z this.1) this.2)) (isClosed_le (by fun_prop) (by fun_prop))
theorem Fol.mean (h : Fol V L a b η) (w : ∀ B, IsClosedConvex B → (∀ i, V i ⊞₂ L i ∈ B) → x ∈ B) : dist a x ≤ dist b x + η :=
  h.lim (B := fun I => {z | ∀ B, IsClosedConvex B → (∀ i < I, V i ⊞₂ L i ∈ B) → z ∈ B}) (fun I D f k c i m p q z r => r _ (closedConvex_sublevel_displacement k c i η) fun n l =>
    ⟨k.box (m n).1 (m n).2, by rw [i.box (m n).1 (m n).2, q n l]; exact (dist_box_left _ _ _).trans (p n l)⟩) x
    (w _ (cc_dir (fun _ _ l _ r B c p => r B c fun i a => p i (a.trans_le l)) fun _ x a y b t ht B c p => c.2 x (a B c p) y (b B c p) t ht)
      fun i => subset_closure (mem_iUnion.2 ⟨i + 1, fun _ _ p => p i i.lt_succ_self⟩))
theorem Fol.cone (h : Fol V L a b 0) (m : x ∈ co (range V ∪ range L)) : dist a x ≤ dist b x := by
  have M : Monotone fun I => co (V '' Iio I ∪ L '' Iio I) := fun _ _ l => co_mono ((union_subset_union (image_mono (Iio_subset_Iio l)) (image_mono (Iio_subset_Iio l))).trans (sub_co _))
  simpa using h.lim (B := fun I => co (V '' Iio I ∪ L '' Iio I)) (fun I D f k c i m p q => co_le (closedConvex_sublevel_displacement k c i 0).1
    ⟨⟨k.zero, by simp [i.zero k]⟩, fun r z a => ⟨k.smul r a.1, by rw [i.smul r a.1, dist_le_zero.1 a.2, dist_self]⟩,
      fun z a z' b => ⟨k.box a.1 b.1, by rw [i.box a.1 b.1, dist_le_zero.1 a.2, dist_le_zero.1 b.2, dist_self]⟩⟩
    (by rintro _ (⟨n, l, rfl⟩ | ⟨n, l, rfl⟩); exacts [⟨(m n).1, p n l⟩, ⟨(m n).2, by rw [q n l, dist_self]⟩])) x
    (co_cl (K := ⋃ I, co (V '' Iio I ∪ L '' Iio I)) ⟨mem_iUnion.2 ⟨0, (cone_convexHull _).zero⟩, fun r z a => let ⟨n, a⟩ := mem_iUnion.1 a; mem_iUnion.2 ⟨n, (cone_convexHull _).smul r a⟩,
      fun z a z' b => let ⟨n, a⟩ := mem_iUnion.1 a; let ⟨n', b⟩ := mem_iUnion.1 b
        mem_iUnion.2 ⟨max n n', (cone_convexHull _).box (M (le_max_left _ _) a) (M (le_max_right _ _) b)⟩⟩
      (by rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩); exacts [mem_iUnion.2 ⟨n + 1, sub_co _ (.inl ⟨n, n.lt_succ_self, rfl⟩)⟩, mem_iUnion.2 ⟨n + 1, sub_co _ (.inr ⟨n, n.lt_succ_self, rfl⟩)⟩]) m)
theorem fix_sh {ι : Sort*} {f : ι → X → X} (s : ∀ i, Sh (f i)) : IsClosed {z | ∀ i, f i z = z} ∧ IsClosedUnderAddSmul {z | ∀ i, f i z = z} :=
  ⟨by rw [setOf_forall]; exact isClosed_iInter fun i => isClosed_eq (s i).1.continuous continuous_id, fun i => (s i).zero, fun r z a i => by rw [(s i).smul, a i],
    fun z a z' b i => by rw [(s i).box (by rw [a i, b i]), a i, b i]⟩
variable {Ω : Type*} {l : Filter Ω} [CountableInterFilter l] [l.NeBot] {Z : Ω → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)]
  {q : ∀ v, X → Z v} {K : Set X} {ι : Type*} {φ : ι → X → X} {D : ι → Set X} {C : ∀ v, Set (Z v)}
theorem least_hull_point_read_as_mean (r : Rdg l K q) (n : ∀ i x, nrm (φ i x) = nrm x) (m : ∀ i, MapsTo (φ i) K K)
    (t : ∀ i, ∀ y ∈ K, y ∈ D i → ∀ᶠ v in l, ∀ z ∈ C v, dist (q v (φ i y)) z ≤ dist (q v y) z) (mF : F ∈ K) (mh : h ∈ K)
    (f : ∀ u, (∀ i, u ∈ D i → φ i u = u) → ip u F ≤ 0) {p : ∀ v, Z v → Prop}
    (k : ∀ᶠ v in l, (∀ z ∈ C v, ip z (q v F) ≤ 0) → ∃ w ∈ C v, p v w ∧ nrm w ≤ nrm h ∧ nrm h ^ 2 ≤ ip w (q v h ⊞₂ q v F)) :
    ∃ u ∈ K, (∀ i, u ∈ D i → φ i u = u) ∧ (nrm u = nrm h ∧ ip u F = 0 ∧ u ⊞₂ F = h ⊞₂ F) ∧ ∀ᶠ v in l, q v u ∈ C v ∧ p v (q v u) := by
  have T : ∀ P ∈ K, ∃ u ∈ K, (∀ i, u ∈ D i → φ i u = u) ∧ nrm u ^ 2 ≤ ip u P ∧ ∀ᶠ v in l, ∀ z ∈ C v, ip (q v P) z ≤ ip (q v u) z := fun P a => by
    obtain ⟨u, b, c, d⟩ := least φ D P fun i x => (n i x).le
    have := d _ (r.track (T := fun v => {w | ∀ z ∈ C v, ip (q v P) z ≤ ip w z}) (.of_forall fun v => IsClosedConvex.all fun z => IsClosedConvex.all fun _ => closedConvex_setOf_le_inner₂ z _))
      ⟨a, .of_forall fun _ _ _ => le_rfl⟩ fun i x e g => ⟨m i e.1, by
        filter_upwards [e.2, t i x e.1 g, r.sh] with v e g s z o
        have := pow_le_pow_left₀ dist_nonneg (g z o) 2
        rw [dist_sq_eq, dist_sq_eq, s.2, s.2, n] at this
        linarith [e z o]⟩
    exact ⟨u, this.1, b, c, this.2⟩
  obtain ⟨u₀, -, b, c, d⟩ := T F mF
  obtain rfl : u₀ = 0 := nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (c.trans (f _ b)) (sq_nonneg _)))
  obtain ⟨u, a, b, c, e⟩ := T _ (r.cn.box mh mF)
  have g := inner_add_le_inner_add_norm_mul_norm u h F
  have o := f u b
  have N : nrm u ≤ nrm h := by simpa using le_add_sqrt (ε := 0) (nrm_nonneg h) (by linarith)
  have W : ∀ᶠ v in l, nrm h ≤ nrm u ∧ q v u ∈ C v ∧ p v (q v u) := by
    filter_upwards [d, e, k, r.sh, r.box mh mF] with v d e k s x
    obtain ⟨w, k₁, k₂, k₃, k₄⟩ := k fun z a => by simpa [s.zero, coneInner_comm z] using d z a
    have y := e w k₁
    rw [x.1, coneInner_comm] at y
    have N' := pow_le_pow_left₀ (nrm_nonneg _) N 2
    obtain rfl : q v u = w := eq_of_sq (by rw [s.2]; linarith [pow_le_pow_left₀ (nrm_nonneg _) k₃ 2])
    rw [coneInner_self, s.2] at y
    exact ⟨(pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by linarith), k₁, k₂⟩
  have E := N.antisymm W.exists.choose_spec.1
  have z : ip u F = 0 := o.antisymm (by rw [E] at c g; linarith)
  refine ⟨u, a, b, ⟨E, z, eq_of_sq ?_⟩, W.mono fun _ w => w.2⟩
  have y := coneInner_box_superadditive (h ⊞₂ F) u F
  have y' := inner_box_self₄ F h
  rw [box_comm] at y'
  rw [nrm_box_sq, nrm_box_sq, z, coneInner_comm (u ⊞₂ F)]
  rw [E] at c ⊢
  linarith [coneInner_comm u (h ⊞₂ F), coneInner_comm F (h ⊞₂ F), coneInner_comm F h]

end TranscendenceDegreeOne.E.Co
