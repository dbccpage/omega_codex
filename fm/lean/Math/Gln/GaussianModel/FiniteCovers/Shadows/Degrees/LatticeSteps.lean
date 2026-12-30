import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Lattice
import Gln.GaussianModel.LanglandsGroup.Lattice.SheafApproximation
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Defs

namespace FiniteCoverTheory.Shadows.Raise
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf Lin.Sub Filter Topology
variable {L : Lin} [World L] [Core L] {ι κ : Type} [Finite ι] [Finite κ] {Ω : SubField L} {E F I : L.Sheaf ι} {X Y : L.Sub ι} {V : ι → L.Div} {δ : ℝ}

theorem height_submodular (F : L.Sheaf ι) (full : sat F = ⊤) (x : Bdl X) (y : Bdl Y) :
    height (sheaf (X ⊔ Y) ⊓ F) + height (sheaf (X ⊓ Y) ⊓ F) ≤ height (sheaf X ⊓ F) + height (sheaf Y ⊓ F) := by
  rw [← height_sup_add_inf (sheaf X ⊓ F), ← inf_inf_distrib_right, ← sheaf_inf x y, add_le_add_iff_right]
  exact height_anti (sup_le (inf_le_inf_right _ (sheaf_mono (Bdl.sup x y) le_sup_left)) (inf_le_inf_right _ (sheaf_mono (Bdl.sup x y) le_sup_right)))
    (by simp [sat_sheaf, x, y, sat_sheaf_le, full])

theorem isClosed_height (p : ∀ i, 0 ≤ V i) (c : ℝ) : IsClosed {X : L.Sub ι | Bdl X ∧ height (sheaf X ⊓ ideals V) ≤ c} := by
  refine isClosed_iff_frequently.2 fun X h => ?_
  have key (ε : ℝ) (e : 0 < ε) : Bdl X ∧ ht X ≤ c + vol (fun i => -V i) X + ε :=
    isClosed_iff_frequently.1 (Degrees.closed _) X ((h.and_eventually (((Degrees.continuous_vol fun i => -V i).tendsto X).eventually_lt_const
      (lt_add_of_pos_right _ e))).mono fun _ ⟨⟨b, l⟩, k⟩ => ⟨b, by rw [height_inf_ideals p b, deg] at l; linarith⟩)
  exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε e => by rw [height_inf_ideals p (key ε e).1, deg]; linarith [(key ε e).2]⟩

theorem exists_near (p : ∀ i, 0 ≤ V i) (o : ∀ i, LanglandsGroupTheory.DivOver Ω (V i)) (pos : 0 < δ) :
    ∃ E : L.Sheaf ι, images Ω.toClass E ∧ Nat.card ι - δ ≤ rk (sat E) ∧ len E (ideals V) ≤ δ ∧ height E ≤ height (ideals V) + δ := by
  cases nonempty_fintype ι
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt pos (Nat.card ι)
  choose I m k using fun i => (LanglandsGroupTheory.divOver_iff (p i)).1 (o i) ε e
  simp only [LanglandsGroupTheory.Lattices.near_unit] at k
  have sum {f g : ι → ℝ} (h : ∀ i, f i ≤ g i + ε) : ∑ i, f i ≤ ∑ i, g i + δ :=
    (Finset.sum_le_sum fun i _ => h i).trans (by simpa [Finset.sum_add_distrib] using l.le)
  refine ⟨box I, Class.inter _ fun i => Class.comap _ (m i), ?_, ?_, ?_⟩
  · rw [Hom.map_box, box_eq_pi, rk_reindex, rk_pi]; simpa using sum fun i => sub_le_iff_le_add.1 (k i).1
  · rw [ideals, box_eq_pi, box_eq_pi, len_reindex, len_pi]; simpa using sum fun i => (k i).2.1.trans_eq (zero_add ε).symm
  · rw [ideals, height_box, height_box]; exact sum fun i => by rw [height_ideal (p i)]; exact (k i).2.2

theorem height_near {U : L.Div} (p : 0 ≤ U) (u : (ideal U).pow ι ≤ ideals V) (r : Nat.card ι - δ ≤ rk (sat E)) (l : len E (ideals V) ≤ δ)
    (h : height E ≤ height (ideals V) + δ) (X : L.Sub ι) : height (sheaf X ⊓ E) ≤ height (sheaf X ⊓ ideals V) + δ * (2 + ddeg U) := by
  have a := height_sup_add_inf (sheaf X ⊓ ideals V) (E ⊓ ideals V)
  rw [← inf_inf_distrib_right] at a
  have b : height (ideals V) ≤ height (sheaf X ⊓ ideals V ⊔ E ⊓ ideals V ⊔ (ideal U).pow ι) :=
    height_anti (sup_le (sup_le inf_le_right inf_le_right) u) (by simp [sat_ideal])
  have c : height (sheaf X ⊓ E) ≤ height (sheaf X ⊓ E ⊓ ideals V) := height_anti inf_le_left (by simp)
  have d : rk (sat E) ≤ rk (sat (sheaf X ⊓ ideals V ⊔ E ⊓ ideals V)) := rk_mono (by simp)
  have e := height_sup_add_inf (sheaf X ⊓ ideals V ⊔ E ⊓ ideals V) ((ideal U).pow ι)
  rw [height_pow, height_ideal p] at e
  rw [len_eq] at l
  linarith [LanglandsGroupTheory.Lattices.le_height_inf p (sheaf X ⊓ ideals V ⊔ E ⊓ ideals V), mul_le_mul_of_nonneg_right (r.trans d) (divisor_degree_nonneg p)]

theorem hasSteps_ideals (st : LanglandsGroupTheory.StepsIn Ω Ω) (p : ∀ i, 0 ≤ V i) (o : ∀ i, LanglandsGroupTheory.DivOver Ω (V i)) :
    HasSteps (Ω ·) (Bdl ·) fun X : L.Sub ι => -height (sheaf X ⊓ ideals V) := by
  intro X Y w m ox oy x y h Z z xz zy
  cases nonempty_fintype ι
  obtain ⟨U, u0, u⟩ : ∃ U : L.Div, 0 ≤ U ∧ (ideal U).pow ι ≤ ideals V :=
    ⟨∑ i, V i, Finset.sum_nonneg fun i _ => p i, (ideals_const _).ge.trans (ideals_anti fun i => Finset.single_le_sum (fun i _ => p i) (Finset.mem_univ i))⟩
  refine le_of_forall_pos_le_add fun ε' e' => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e' (4 + ddeg U + 2 * |w|)
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isClosed_height p (height (sheaf X ⊓ ideals V) - ε)).compl_mem_nhds (x := X) fun k => by linarith [k.2])
  obtain ⟨E, me, r, l, k⟩ := exists_near p o (lt_min d e)
  have cut (Z : L.Sub ι) : rk Z - rk (Z ⊓ sat E) ≤ min δ ε := by linarith [rk_sup_add_inf Z (sat E), rk_le_card (Z ⊔ sat E)]
  have l₁ := inf_le_inf_right E (sheaf_mono z xz)
  have l₂ := inf_le_inf_right E (sheaf_mono y zy)
  have i₁ := le_H0 l₁ l₂ w
  have i₂ := H0_Step (l₁.trans l₂) (-w)
  have lo := sat.toLax.mono (le_Step (l₁.trans l₂) (-w))
  have hi := Step_le (l₁.trans l₂) (-w)
  have og := sat_of_images (images_Step (P := Ω.toClass) (a := -w) (fun q a b => st a b q _) (l₁.trans l₂)
    (sat_of_images (Class.inf _ (images_sheaf ox) me)) (Class.inf _ (images_sheaf oy) me))
  generalize Step (sheaf X ⊓ E) (sheaf Y ⊓ E) (-w) = G at i₂ lo hi og
  simp only [Hom.map_inf, sat_sheaf x, sat_sheaf z, neg_neg] at i₁ i₂ lo
  have i₃ : height (sheaf (sat G) ⊓ ideals V) ≤ height (G ⊓ ideals V) := height_anti (inf_le_inf_right _ (le_sheaf_sat G)) (by simp [sat_sheaf_le])
  have i₄ : len G (ideals V) ≤ len E (ideals V) := len_mono_left (hi.trans inf_le_right) (by simp)
  have r₁ : rk X - rk (sat G ⊓ X) ≤ min δ ε := by linarith [cut X, rk_mono (le_inf lo inf_le_left)]
  have i₅ := not_le.1 fun k => near (a := sat G ⊓ X) (by rw [Metric.mem_closedBall, dist_of_le inf_le_right]; exact r₁.trans inf_le_left)
    ⟨Bdl.inf (isBundle_sat G) x, k⟩
  have i₆ := h (sat G ⊔ X) (Ω.toClass.sup og ox) (Bdl.sup (isBundle_sat G) x) le_sup_right (sup_le ((le_sheaf_iff y).1 (hi.trans inf_le_left)) (xz.trans zy))
  have bound {a : ℝ} (p : 0 ≤ a) (q : a ≤ min δ ε) := abs_le.1 (show |w * a| ≤ |w| * ε by
    rw [abs_mul, abs_of_nonneg p]; exact mul_le_mul_of_nonneg_left (q.trans inf_le_right) (abs_nonneg w))
  rw [len_eq] at i₄
  beta_reduce at i₆ ⊢
  linarith [height_near u0 u r l k Z, height_submodular _ (sat_ideals V) (isBundle_sat G) x, (bound (sub_nonneg.2 (rk_mono inf_le_left)) (cut Z)).2,
    (bound (sub_nonneg.2 (rk_mono inf_le_right)) r₁).1, congrArg (w * ·) (rk_sup_add_inf (sat G) X), min_le_right δ ε,
    mul_le_mul_of_nonneg_right (min_le_right δ ε) (divisor_degree_nonneg u0)]

theorem height_inf_map {Z : L.Sub κ} (x : Bdl X) (z : Bdl Z) (I : L.Sheaf ι) (f : Mat ι κ) :
    height (sheaf Z ⊓ (sheaf X ⊓ I).map f) = height (sheaf (X ⊓ Z.comap f) ⊓ I) - height (sheaf X ⊓ I ⊓ Lin.Sub.ker f) := by
  have h := Core.height_exact f (sheaf X ⊓ I ⊓ (sheaf Z).comap f)
  rw [Lin.Sub.map_inf_comap, inf_assoc _ _ (Lin.Sub.ker f), inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at h
  rw [sheaf_inf x (Bdl.comap z), sheaf_comap f z, inf_right_comm, inf_comm (sheaf Z)]; linarith

theorem HasSteps.map {f : Mat ι κ} (h : HasSteps (Ω ·) (Bdl ·) fun Z : L.Sub ι => -height (sheaf Z ⊓ I)) (o : Ω X) (x : Bdl X) (full : X.map f = ⊤) :
    HasSteps (Ω ·) (Bdl ·) fun Z : L.Sub κ => -height (sheaf Z ⊓ (sheaf X ⊓ I).map f) := by
  intro A B w m oa ob a b k Z z az zb
  have back (Z : L.Sub κ) : (X ⊓ Z.comap f).map f = Z := by rw [Lin.Sub.map_inf_comap, full, top_inf_eq]
  have r (Z : L.Sub κ) : rk (X ⊓ Z.comap f) = rk (X ⊓ Lin.Sub.ker f) + rk Z := by
    rw [← rk_exact f (X ⊓ Z.comap f), back, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)]
  have := h (X := X ⊓ A.comap f) (Y := X ⊓ B.comap f) w (m + w * rk (X ⊓ Lin.Sub.ker f) - height (sheaf X ⊓ I ⊓ Lin.Sub.ker f))
    (Ω.toClass.inf o (Ω.toClass.comap oa)) (Ω.toClass.inf o (Ω.toClass.comap ob)) (Bdl.inf x (Bdl.comap a)) (Bdl.inf x (Bdl.comap b)) (fun Y oy y l u => by
      have e : X ⊓ (Y.map f).comap f = Y := by
        rw [Lin.Sub.comap_map, inf_comm, sup_inf_assoc_of_le _ (u.trans inf_le_left), sup_eq_left, inf_comm]
        exact (inf_le_inf_left _ (Lin.Sub.comap_mono f bot_le)).trans l
      have i := k (Y.map f) (Ω.toClass.map oy) (Bdl.map y) ((back A).ge.trans (Lin.Sub.map_mono f l)) ((Lin.Sub.map_mono f u).trans (back B).le)
      have j := r (Y.map f)
      simp only [height_inf_map x (Bdl.map y), e] at i j
      beta_reduce; rw [j]; linarith)
    (X ⊓ Z.comap f) (Bdl.inf x (Bdl.comap z)) (by gcongr) (by gcongr)
  simp only [height_inf_map x z, r Z] at this ⊢; linarith

end FiniteCoverTheory.Shadows.Raise
