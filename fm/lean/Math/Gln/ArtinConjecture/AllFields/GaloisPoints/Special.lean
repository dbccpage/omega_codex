import Gln.ArtinConjecture.AllFields.GaloisPoints.SpecialLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.WildCollision
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.RepresentationLemmas
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}
open BaseChange₃ GenericPointOpenness
variable {V : Finset F.Prime} {i k : Fin (n + 1)}

theorem GenericPointOpenness.mkSeed (h0 : I0 n b S ≤ z.ker) (P : ∀ a c, Pos z a c) (A : ∀ v ∈ S.primes, z.pt.Apart v) (R : z.Rigid) : z.IsSeed :=
  ⟨h0, (seed_iff.2 P).1, (seed_iff.2 P).2, A, fun I h u v =>
    let ⟨_, H⟩ := R I h; (A u u.2 _ _ (H u).1 (H u).2).trans (A v v.2 _ _ (H v).1 (H v).2).symm⟩

theorem Point.IsSeed.at (ok : Ok n b S) (h : z.IsSeed) (l : S ≤ T) (s : z.IsApartAtNewDeepPrimes T) : (z.at l).IsSeed := by
  obtain ⟨u, w, -⟩ := exists_wild (F := F) (J := ∅) (by simp)
  exact mkSeed ((I0_le_at l).2 h.le) (fun a c => (seed_iff.1 ⟨h.seed, h.chain⟩ a c).at h.le l s) (fun v x => s.apart l x (h.apart v))
    (.at h.le (fun I c => ⟨I ⟨u, w.mem S⟩, fun v => by simp [h.regular I c v ⟨u, w.mem S⟩]⟩) ok l (s.isDeep ok.deep))

theorem Point.IsSeed.of_le (ok : Ok n b S) (h : z.IsSeed) {y : Point (Y n b S)} (h0 : I0 n b S ≤ y.ker) (l : y.ker ≤ z.ker) : y.IsSeed :=
  have := seed_iff.2 fun a c => (seed_iff.1 ⟨h.seed, h.chain⟩ a c).of_le ok h0 l
  ⟨h0, this.1, this.2, fun v x => apart_of_le l (h.apart v x), fun I c => h.regular I (contributes_mono l c)⟩

theorem Point.IsSeed.seeded (h : z.IsSeed) (c : Clean n b S) : Seeded n b S := ⟨c, fun _ e => h.of_le c.toOk e.ge (e.trans_le h.le)⟩

theorem backports_seeded_of_isDeep (h : F.IsBase (n + 1) b.A) (hS : S.IsDeep) : HoldsAtLargerLevel S fun T _ => Seeded n b T := by
  obtain ⟨u, w, -⟩ := exists_wild (F := F) (J := ∅) (by simp)
  refine (later_of_eventually hS (eventually_clean h)).bind Filter.univ_mem fun S _ _ c => ?_
  replace c := c.2 S le_rfl c.1
  obtain ⟨z, hz⟩ := exists_point c.isPrime_I0
  obtain ⟨_, q, s⟩ := exists_spared hz.ge (apart_of_indep hz.ge ((c.general (hz.ge p_mem_I0) (by simp [c.dim_generic hz])).2.2 u w).1)
  refine (later_of_eventually c.deep ((eventually_codim_free h S).and (eventually_dim_add_le_expectedDimension h (r := 1) (by simp)))).bind q fun T l x H => ?_
  obtain ⟨f, acc⟩ := H.2 T le_rfl H.1
  replace c := c.mono l H.1
  obtain ⟨y, hy⟩ := exists_point c.isPrime_I0
  have d := c.dim_generic hy
  have A : ∀ v ∈ T.primes, y.pt.Apart v := fun v m => by
    by_cases a : v ∈ S.primes
    · exact apart_of_indep hy.ge ((((f l y (hy.ge p_mem_I0)).resolve_right (by omega)).deep c.toOk hy.ge (by omega)).resolve_right (by simp [d]) v a)
    · exact apart_of_le (hy.trans_le ((I0_le_at l).2 hz.ge)) ((s T x).apart l m (a · |>.elim))
  refine backports_of_eventually_apart hy.ge (A u (w.mem T)) ?_
  filter_upwards [y.play_le c.deep (eventually_rigid hy.ge c.toOk), Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k =>
    play_pos (a := a) (c := k) c.toOk hy.ge (corank_eq c.toOk hy.ge (by have := acc y hy.ge; omega))
      fun lt v m e => lt.ne (Finset.singleton_inj.1 (A v m _ _ rfl e))] with U R P l s
  exact (mkSeed ((I0_le_at l).2 hy.ge) (P · · l) (fun v m => s.apart l m (A v)) (R l)).seeded (c.mono l (s.isDeep c.deep))

theorem Seeded.lasts (h : Seeded n b S) : ∃ 𝒬 ∈ fresh F, ∀ T (l : S ≤ T), (∀ w ∈ T, w ∉ S → w ∈ 𝒬) →
    Seeded n b T ∧ ∀ z : Point (Y n b S), z.ker = I0 n b S → z.IsApartAtNewDeepPrimes T ∧ (z.at l).IsSeed := by
  obtain ⟨u, w, -⟩ := exists_wild (F := F) (J := ∅) (by simp)
  obtain ⟨z, hz⟩ := exists_point h.isPrime_I0
  obtain ⟨_, q, s⟩ := exists_spared hz.ge ((h.seed z hz).apart u (w.mem S))
  refine ⟨_, q, fun T l x => ⟨((h.seed z hz).at h.toOk l (s T x)).seeded (h.toClean.mono l ((s T x).isDeep h.deep)), fun y hy => ?_⟩⟩
  have : y.IsApartAtNewDeepPrimes T := fun v m => (s T x v m).imp_right (apart_of_le (hy.trans hz.symm).le)
  exact ⟨this, (h.seed y hy).at h.toOk l this⟩

theorem eventually_mild (h : F.IsBase (n + 1) b.A) (hn : 0 < n) (S : F.Lev) : ∀ᶠ T in big F, ∀ (l : S ≤ T) (z : Point (Y n b S)), z.IsApartAtNewDeepPrimes T →
    ∀ y : Point (Y n b T), I0 n b T ≤ y.ker → y.ker ≤ (z.at l).ker → expectedDimension n T ≤ y.dim + 1 →
      ∃ i k, y.Mild ∅ i k ∨ ∃ v, Deep v ∧ y.Mild {v} i k ∧ y.coranks = n ∧ y.pt.Jordan v i := by
  filter_upwards [eventually_clean h, eventually_codim_free h S, eventually_dim_add_le_expectedDimension h (r := 2) (by simp),
    Filter.eventually_all.2 fun x : {x : S.primes × Fin (n + 1) × Fin (n + 1) // Deep x.1.1 ∧ x.2.1 ≠ x.2.2} =>
      collision_eventually_dim_add_two_le_of_frobenius_eq h x.2.1 x.2.2] with T c f acc col l z s y h0 le d
  replace f := (f l y (h0 p_mem_I0)).resolve_right (by omega)
  have W v w := ((c.general (h0 p_mem_I0) (by omega)).2.2 v w).1
  have A v (m : v ∈ T.primes) (H : v ∈ S.primes → y.pt.Indep v) : y.pt.Apart v :=
    (em _).elim (fun a => apart_of_indep h0 (H a)) fun a => apart_of_le le (s.apart l m (a · |>.elim))
  obtain H | ⟨-, v, m, dv, H, i, k, lt, R, Jo⟩ := f.deep c.toOk h0 d
  · obtain ⟨i, k, lt, e, e'⟩ := exists_accident c.toOk h0 hn (by have := acc y h0; omega)
    exact ⟨i, k, .inl ⟨h0, lt, f.spans, by simp, by simp, fun v m _ => A v m (H v), fun v w _ => W v w, e, e'⟩⟩
  have := col ⟨(⟨v, m⟩, i, k), dv, lt.ne⟩ (f.subset m) y h0 (by
    simpa [δ_eq_χ h0] using (agree_iff_of_onlyRel h0 R (I := {i}) (I' := {k})).2 (by simp) _ (frob_mem v) (dv.2 ⟨frob_mem v, (frob v).2⟩))
  have e : y.coranks ≤ n := by omega
  exact ⟨i, k, .inr ⟨v, dv, ⟨h0, lt, f.spans, by simp, by simpa using ⟨f.subset m, R⟩, fun w m ne => A w m (H w · (by simpa using ne)),
    fun v w _ => W v w, fun _ _ lt _ => corank_eq c.toOk h0 e lt, by rw [corank_eq c.toOk h0 e lt]; split_ifs <;> simp⟩,
    e.antisymm (by simpa using sum_le c.toOk h0 ∅), Jo⟩⟩

theorem Point.Mild.subset (h : z.Mild V i k) : V ⊆ S.primes := fun v m => (h.collides v m).1
theorem Point.Mild.exists_apart (h : z.Mild V i k) : ∃ v, z.pt.Apart v := (exists_wild h.card).imp fun v a => h.apart v (a.1.mem S) a.2

theorem Point.Mild.at (ok : Ok n b S) (h : z.Mild V i k) (l : S ≤ T) (s : z.IsApartAtNewDeepPrimes T) : (z.at l).Mild V i k := by
  refine ⟨(I0_le_at l).2 h.le, h.lt, ?_, h.card, fun v m => ⟨primes_subset.2 l (h.subset m), ?_⟩,
    fun v m a => s.apart l m (h.apart v · a), ?_, ?_, ?_⟩ <;> simp only [Point.pt_at, corank_at h.le l (s.isDeep ok.deep)]
  exacts [h.spans, (h.collides v m).2, h.indep, h.corank, h.corank_le]

theorem GenericPointOpenness.mkSpecial (h : z.Mild V i k) (P : ∀ a c, (a, c) ≠ (i, k) → Pos z a c) (R : z.Rigid) (L : HomsTrivialOffAreMultiples S V) (f : IsFree V z)
    (u : ∀ j, z.HasUnit V j) : z.Special V i k :=
  ⟨h, fun a c e x => (P a c x).1 e, fun a c e x => (P a c x).2 e, fun I c => (R I c).imp fun _ H v => (em (v.1 ∈ V)).elim
    (fun m => ((agree_iff_of_onlyRel h.le (h.collides v m).2).1 (H v).2).imp_right (⟨m, ·⟩))
    fun m => .inl (h.apart v v.2 m _ _ (H v).1 (H v).2), L, f, u⟩

theorem Point.Special.pos (h : z.Special V i k) (a c) (x : (a, c) ≠ (i, k)) : Pos z a c := ⟨(h.link a c · x), (h.zeta a c · x)⟩

theorem Point.Special.at (ok : Ok n b S) (h : z.Special V i k) (l : S ≤ T) (s : z.IsApartAtNewDeepPrimes T) : (z.at l).Special V i k := by
  have d := s.isDeep ok.deep
  refine mkSpecial (h.toMild.at ok l s) (fun a c x => (h.pos a c x).at h.le l s) (.at h.le (fun I c => (h.families I c).imp fun J H v => ?_) ok l d)
    (.mono h.l1 h.subset l d) (h.free.at l d) fun j => .at ok h.le h.subset h.apart (h.unit j) l s
  obtain e | ⟨m, e⟩ := H v
  · simp [e]
  · exact ⟨e ▸ J.card_image_of_injective (Equiv.injective _), (agree_iff_of_onlyRel h.le (h.collides v m).2).2 (.inr e)⟩

theorem Point.Special.of_le (ok : Ok n b S) (h : z.Special V i k) {y : Point (Y n b S)} (m : y.Mild V i k) (l : y.ker ≤ z.ker) : y.Special V i k :=
  have P a c x := (h.pos a c x).of_le ok m.le l
  ⟨m, fun a c e x => (P a c x).1 e, fun a c e x => (P a c x).2 e, fun I c => h.families I (contributes_mono l c), h.l1,
    (openOn_free V).of_le ((Ideal.span_singleton_le_iff_mem _).2 (m.le p_mem_I0)) l h.free,
    fun j => HasUnit.of_le ok h.le h.subset h.apart (h.unit j) m.le l⟩

theorem Point.Mild.play_special (ok : Ok n b S) (h : z.Mild V i k) : ∀ᶠ T in z.play, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → (z.at l).Special V i k := by
  have P : ∀ᶠ T in z.play, ∀ a c, (a, c) ≠ (i, k) → ∀ l : S ≤ T, Pos (z.at l) a c := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun x =>
      play_pos ok h.le (h.corank a c · x) fun lt v m e => ?_
    by_cases u : v ∈ V
    · have e := (agree_iff_of_onlyRel h.le (h.collides v u).2).1 e
      have := h.lt
      simp only [Finset.image_singleton, Finset.singleton_inj, Equiv.swap_apply_def, ne_eq, Prod.mk.injEq] at e x
      split_ifs at e <;> omega
    · exact lt.ne (Finset.singleton_inj.1 (h.apart v m u _ _ rfl e))
  refine P.mp (z.play_le ok.deep ?_)
  filter_upwards [eventually_rigid h.le ok, eventually_homsTrivialOffAreMultiples h.subset, eventually_free ok h.le h.spans,
    Filter.eventually_all.2 (eventually_hasUnit ok h.le h.subset h.apart h.spans)] with T R L f u P l s
  exact mkSpecial (h.at ok l s) (P · · · l) (R l) L ((f l).anti (s.isDeep ok.deep) h.subset) (u · l s)

theorem Point.Mild.backports_special_of_mild (ok : Ok n b S) (h : z.Mild V i k) : HoldsAtLargerLevel S fun T l => z.IsApartAtNewDeepPrimes T ∧ (z.at l).Special V i k :=
  backports_of_eventually_apart h.le h.exists_apart.choose_spec ((h.play_special ok).mono fun _ H l s => ⟨s, H l s⟩)

variable (b S) in
structure RootClean (α : Root F n) : Prop where
  clean : Clean n b S
  special : ∀ z : Point (Y n b S), z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S → GeneralRoot α z ∧ z.Special {α.v} α.j.castSucc α.j.succ
  above : ∀ T, S ≤ T → T.IsDeep → ∀ z : Point (Y n b T), z.ker = (upt n b T).rootIdeal α ⊔ I0 n b T → GeneralRoot α z

theorem GenericPointOpenness.exists_root (c : Clean n b S) (α : Root F n) : ∃ z : Point (Y n b S), z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S :=
  exists_point (by simpa using (c.nice_root α).isPrime .univ)

theorem GenericPointOpenness.root_facts (c : Clean n b S) {α : Root F n} (hz : z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S) :
    I0 n b S ≤ z.ker ∧ expectedDimension n S ≤ z.dim + (α.v.place.locDeg F.G + 1) ∧ z.pt.Spans ∧ z.pt.OnlyRel α.v α.j.castSucc α.j.succ ∧
      ∀ v, Wild v → v ∉ ({α.v} : Finset _) → z.pt.Indep v := by
  have d := (c.nice_root α).dim_eq .univ (z := z) (by simpa using hz)
  rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin] at d
  have h0 := le_sup_right.trans hz.ge
  have := c.base.deg_le _ α.wild
  have f := (c.free z (h0 p_mem_I0)).resolve_right (by omega)
  obtain ⟨-, R, I, -⟩ := f.root c.toOk α (le_sup_left.trans hz.ge) (by omega)
  refine ⟨h0, by omega, f.spans, ?_, by simpa using I⟩
  unfold Root.i Root.k at R
  split_ifs at R
  exacts [R, fun a => (R a).trans ((Equiv.neg ℤ).exists_congr fun m => by rw [Equiv.neg_apply, neg_smul, ← smul_neg, rootVec, rootVec, neg_sub])]

theorem GenericPointOpenness.mild_root (c : Clean n b S) {α : Root F n} (hz : z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S) (g : GeneralRoot α z)
    (A : ∀ v ∈ S.primes, v ∉ ({α.v} : Finset _) → z.pt.Apart v) : z.Mild {α.v} α.j.castSucc α.j.succ := by
  obtain ⟨h0, -, s, R, I⟩ := root_facts c hz
  refine ⟨h0, by simp, s, by simp, by simpa using ⟨α.wild.mem S, R⟩, A, I, fun a c lt x => ?_, by rw [g.corank _ _ (by simp)]; simp⟩
  rw [g.corank a c lt]
  simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at x
  split_ifs <;> omega

theorem GenericPointOpenness.mkRootClean (c : Clean n b S) {α : Root F n} (hz : (upt n b S).rootIdeal α ⊔ I0 n b S ≤ z.ker) (s : z.Special {α.v} α.j.castSucc α.j.succ)
    (g : ∀ T, S ≤ T → T.IsDeep → ∀ z : Point (Y n b T), z.ker = (upt n b T).rootIdeal α ⊔ I0 n b T → GeneralRoot α z) : RootClean b S α :=
  ⟨c, fun y e => have := g S le_rfl c.deep y e
    ⟨this, s.of_le c.toOk (mild_root c e this fun v m x => apart_of_le (e.trans_le hz) (s.apart v m x)) (e.trans_le hz)⟩, g⟩

theorem backports_rootClean_of_isDeep (h : F.IsBase (n + 1) b.A) (hS : S.IsDeep) (α : Root F n) : HoldsAtLargerLevel S fun T _ => RootClean b T α := by
  obtain ⟨u, w, ne⟩ := exists_wild (J := {α.v}) (by simp)
  refine (later_of_eventually hS (eventually_clean h)).bind Filter.univ_mem fun S _ _ c => ?_
  replace c := c.2 S le_rfl c.1
  obtain ⟨z, hz⟩ := GenericPointOpenness.exists_root c α
  obtain ⟨h0, -, -, -, I⟩ := root_facts c hz
  obtain ⟨_, q, s⟩ := exists_spared h0 (apart_of_indep h0 (I u w ne))
  refine (later_of_eventually c.deep ((eventually_codim_free h S).and (eventually_generalRoot h α))).bind q fun T l x H => ?_
  obtain ⟨f, g⟩ := H.2 T le_rfl H.1
  replace c := c.mono l H.1
  obtain ⟨y, hy⟩ := GenericPointOpenness.exists_root c α
  obtain ⟨y0, d, -⟩ := root_facts c hy
  have := c.base.deg_le _ α.wild
  refine ((mild_root c hy (g y hy) fun v m ne => ?_).backports_special_of_mild c.toOk).mono Filter.univ_mem fun U l _ a =>
    mkRootClean (c.mono l (a.1.isDeep c.deep)) (root_le_at l hy.ge) a.2 fun W l' d => (H.2 W (l.trans l') d).2
  by_cases a : v ∈ S.primes
  · exact apart_of_indep y0 (((f l y (y0 p_mem_I0)).resolve_right (by omega)).deep_root c.toOk y0 α (le_sup_left.trans hy.ge) d v a (by simpa using ne))
  · exact apart_of_le (hy.trans_le (root_le_at l hz.ge)) ((s T x).apart l m (a · |>.elim))

theorem RootClean.lasts {α : Root F n} (h : RootClean b S α) :
    ∃ 𝒬 ∈ fresh F, ∀ T, S ≤ T → (∀ w ∈ T, w ∉ S → w ∈ 𝒬) → RootClean b T α := by
  obtain ⟨z, hz⟩ := GenericPointOpenness.exists_root h.1 α
  have a := (h.2 z hz).2
  obtain ⟨_, q, s⟩ := exists_spared a.le a.exists_apart.choose_spec
  exact ⟨_, q, fun T l x => mkRootClean (h.1.mono l ((s T x).isDeep h.1.deep)) (root_le_at l hz.ge) (a.at h.1.toOk l (s T x))
    fun W l' => h.3 W (l.trans l')⟩

end ArtinAllFields.Gal
