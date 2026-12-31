import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.LocalDataDerivative
noncomputable section
namespace ArtinAllFields.Gal.Count
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Finset
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v : F.Prime}
  {s s' : Set (Y n b S)} {r r' : ℤ} {i l : Fin (n + 1)} {a : Fin (n + 1) → ℤ}

variable (z v) in
def lie : Submodule z.k (Mat n z.k) := if Wild v then tri n z.k (up v) else ⊤
variable (n v) in
def full : ℤ := if Wild v then (v.place.locDeg F.G + 1) * β n else (n + 1) * (n + 2)
variable (z v) in
def Kills (x : (Y n b S → z.k) × Mat n z.k) : Prop := dev z v x = 0 ∧ (¬ Wild v → ∀ i, x.1 ((upt n b S).η v i) = 0)
variable (z v s) in
def Loss (r : ℤ) : Prop := Cut z.k (fun x => x.1 ∈ Der z.f (s ∪ ts n b S) ∧ x.2 ∈ lie z v) (Kills z v) (full n v - r)

theorem Loss.mono (h : Loss z v s r) (i : s ⊆ s') (l : r' ≤ r) : Loss z v s' r' :=
  Cut.imp h (by omega) fun _ H m => H ⟨d_anti m.1 (Set.union_subset_union_left _ i), m.2⟩
theorem Loss.of_union {A : Finset (Y n b S)} (h : Loss z v (s ∪ A) (r + A.card)) : Loss z v s r :=
  (Cut.trans (cut_of A (fun a => LinearMap.proj a ∘ₗ LinearMap.fst z.k (Y n b S → z.k) (Mat n z.k)) le_rfl fun _ _ e => e)
    (Cut.imp h le_rfl fun x H m => H ⟨⟨m.1.1.1, m.1.1.2.1, by
      rintro a ((q | q) | q); exacts [m.1.1.2.2 a (.inl q), m.2 a q, m.1.1.2.2 a (.inr q)]⟩, m.1.2⟩)).mono (by omega)

variable (z v s) in
def Im (h : Dec v → Mat n z.k) : Prop := ∃ d ∈ Der z.f s, ∃ m ∈ tri n z.k (up v), dev z v (d, m) = h

theorem prod_rootVec {k : Type} [Field k] {x : Fin (n + 1) → k} (h : ∀ j, x j ≠ 0) (i l) : ∏ j, x j ^ rootVec i l j = x i / x l := by
  simp [rootVec, zpow_sub₀ (h _), Pi.single_apply]

theorem rel_root (hv : Wild v) (h : ∀ g ∈ Dec v, F.ε g = 1 → z.pt.δ v i g = z.pt.δ v l g) : z.pt.Rel v (rootVec i l) := fun g m e => by
  rw [prod_rootVec fun j => δ_ne z hv j ⟨g, m⟩, h g m e, div_self (δ_ne z hv l ⟨g, m⟩)]
theorem rel_smul (h : z.pt.Rel v a) (c : ℤ) : z.pt.Rel v (c • a) := fun g m e => by
  simp only [Pi.smul_apply, smul_eq_mul, zpow_mul', prod_zpow, h g m e, one_zpow]
theorem rel_sub (hv : Wild v) {c} (h : z.pt.Rel v a) (h' : z.pt.Rel v c) : z.pt.Rel v (a - c) := fun g m e => by
  simp [zpow_sub₀ (δ_ne z hv _ ⟨g, m⟩), h g m e, h' g m e]
theorem indep_ne (hv : Wild v) (h : z.pt.Indep v) (e : i ≠ l) : ∃ g ∈ Dec v, F.ε g = 1 ∧ z.pt.δ v i g ≠ z.pt.δ v l g := by
  by_contra! c
  simpa [rootVec, e] using congrFun (h _ (rel_root hv c)) i
theorem indep_distinct (hv : Wild v) (h : z.pt.Indep v) : z.pt.Distinct v := fun _ _ e =>
  (indep_ne hv h e).imp fun _ a => ⟨a.1, a.2.2⟩

theorem spansAt (hv : Wild v) (h : z.pt.Indep v) (H : ∀ i l, pos (up v) l = pos (up v) i + 1 → ∃ g g' : Dec v, F.ε g = 1 ∧ F.ε g' = 1 ∧
    (z.pt.δ v i g - z.pt.δ v l g) * (z.pt.loc v g').y i l ≠ (z.pt.loc v g).y i l * (z.pt.δ v i g' - z.pt.δ v l g')) : z.pt.SpansAt v := by
  have t := (fl z).tri v hv
  refine eq_tri _ (Submodule.span_le.2 ?_) (Submodule.mul_le.1 ?_) (fun c => ?_) fun i l e => ?_
  · rintro _ ⟨g, m, rfl⟩; exact t g m.1
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨g, m, rfl⟩, _, ⟨g', m', rfl⟩, rfl⟩
    exact ⟨g * g', ⟨mul_mem m.1 m'.1, by simp [m.2, m'.2]⟩, (loc_mul (fl z) ..).trans (triangularAlgebraMul_eq_mul_of_triangular _ (t g m.1) (t g' m'.1))⟩
  · let K := (F.ε.comp (Dec v).subtype).ker
    have li := (linearIndependent_monoidHom K z.k).comp (fun i => (Units.coeHom _).comp ((ch (fl z) hv i).comp K.subtype))
      fun i l e => by_contra fun ne => let ⟨g, a, c, q⟩ := indep_ne hv h ne; q (by
        simpa using DFunLike.congr_fun e ⟨⟨g, a⟩, by simpa [K] using c⟩)
    change c ∈ Submodule.map (Matrix.diagLinearMap _ z.k z.k) (Submodule.span _ _)
    refine Submodule.span_le.2 ?_ ((span_flip_eq_top_iff_linearIndependent.2 li).ge trivial)
    rintro _ ⟨g, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨g.1, ⟨g.1.2, g.2⟩, rfl⟩, rfl⟩
  · obtain ⟨g, g', a, a', q⟩ := H i l e
    refine ⟨_, Submodule.subset_span ⟨g, ⟨g.2, a⟩, rfl⟩, _, Submodule.subset_span ⟨g', ⟨g'.2, a'⟩, rfl⟩, ?_⟩
    rw [comm_next (t g g.2) (t g' g'.2) e]; exact sub_ne_zero.2 q

theorem pos_root (α : Root F n) : pos (up α.v) α.k = pos (up α.v) α.i + 1 := by
  unfold Root.i Root.k; cases up α.v <;> simp [pos]; omega
theorem root_ne (α : Root F n) : α.i ≠ α.k := fun e => by simpa [e] using pos_root α
theorem root_δ {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker) (g) (m : g ∈ Dec α.v) : z.pt.δ α.v α.i g = z.pt.δ α.v α.k g := by
  simpa [f_δ, sub_eq_zero] using hα (Ideal.subset_span (.inl ⟨g, m, rfl⟩))

variable (z v s) in
def Drop (D : Finset (Fin (n + 1))) : Prop := ∀ h, Im z v s h → ∀ g, (∀ i ∉ D, h g i i = 0) → ∀ i, h g i i = 0

theorem drop_one (hv : Wild v) (e : i ≠ l)
    (H : ∀ d ∈ Der z.f s, ∀ g : Dec v, d ((upt n b S).δ v l g) = 0 → d ((upt n b S).δ v i g) = 0) : Drop z v s {i} := by
  rintro _ ⟨d, hd, m, hm, rfl⟩ g q j
  simp only [dev_apply_diag hv hm, mem_singleton] at q ⊢
  rcases eq_or_ne j i with rfl | c
  exacts [H d hd g (q l e.symm), q j c]
theorem drop_root (α : Root F n) (h : ↑((upt n b S).rootIdeal α) ⊆ s) : Drop z α.v s {α.i} :=
  drop_one α.wild (root_ne α) fun d hd g e => by
    simpa [d_sub hd, e] using hd.2.2 _ (h (Ideal.subset_span (.inl ⟨g, g.2, rfl⟩)))

variable (hp : (p : Y n b S) ∈ z.ker)
include hp

theorem rel_prim (h : z.pt.Rel v a) (ne : a ≠ 0) : ∃ c j, z.pt.Rel v c ∧ (c j : z.k) ≠ 0 ∧ ∀ i, a i = 0 → c i = 0 := by
  have pp : p.Prime := Fact.out
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero pp).2 (by simpa using hp)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  clear ne
  induction e : (a j).natAbs using Nat.strong_induction_on generalizing a with | _ N ih
  by_cases! q : ∃ j, (a j : z.k) ≠ 0
  · exact ⟨a, q.imp fun _ q => ⟨h, q, fun _ => id⟩⟩
  choose c hc using fun j => (CharP.intCast_eq_zero_iff z.k p _).1 (q j)
  have c0 : c j ≠ 0 := fun e => hj (by simp [hc, e])
  obtain ⟨c', j', x, y, w⟩ := ih _ (by
    rw [← e, hc, Int.natAbs_mul]; exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 c0) pp.one_lt) (a := c) (fun g m e =>
    frobenius_inj z.k p (by simpa only [frobenius_def, one_pow, hc, zpow_mul', zpow_natCast, prod_pow] using h g m e)) c0 rfl
  exact ⟨c', j', x, y, fun i e => w i (by simpa [hc, pp.ne_zero] using e)⟩

section
variable (hv : Wild v)
include hv
theorem TotalDimensionDrop.loss (h : TotalDimensionDrop (Im z v s) r) : Loss z v s r := by
  refine (Cut.comap h (dev z v)).imp (by simp [full, hv]) fun ⟨d, m⟩ H ⟨hd, hm⟩ => ?_
  rw [lie, if_pos hv] at hm
  exact ⟨H ⟨⟨d, d_anti hd Set.subset_union_left, m, hm, rfl⟩, isLocTan_dev_of_mem_der hv hm hp (d_anti hd Set.subset_union_right)⟩, absurd hv⟩

variable (B : LocBasis v)
include B
theorem loss_zero (hd : z.pt.Distinct v) : Loss z v s 0 := (totalDimensionDrop_zero hp hv B hd).loss hp hv

theorem Drop.one (h : Drop z v s {i}) : DiagonalDimensionDrop (Im z v s) (v.place.locDeg F.G + 1) :=
  dLoss_of_le_sum_card hp hv B (fun _ => {i}) (by simp) fun x m _ => h x m _

theorem Drop.rel {D} (h : Drop z v z.ker D) (ha : z.pt.Rel v a) (ne : a ≠ 0) (h0 : ∀ i ∈ D, a i = 0) :
    Loss z v z.ker ((v.place.locDeg F.G + 1) * D.card + (v.place.locDeg F.G - β n)) := by
  obtain ⟨c, k, hc, ck, c0⟩ := rel_prim hp ha ne
  have kD : k ∉ D := fun m => ck (by simp [c0 k (h0 k m)])
  refine ((dLoss_of_le_sum_card hp hv B (fun j => if j = 0 then D else insert k D) le_rfl fun x m j q => h x m _ fun i iD => ?_).any hp hv B ?_).loss hp hv
  swap
  · simp [Fin.sum_univ_succ, kD]; linarith
  split_ifs at q with j0
  · exact q i iD
  rcases ne_or_eq i k with e | rfl
  · exact q i (by simp [e, iD])
  obtain ⟨d, hd, m, hm, rfl⟩ := m
  simp only [dev_apply_diag hv hm] at q ⊢
  have e := d_rel hd (fun _ => id) (fun i => ch (ufl n b S) hv i (B.g j)) c (by simpa [f_δ] using hc _ (B.g j).2 (B.eps j j0))
  rw [Fintype.sum_eq_single i fun l e => by
    by_cases lD : l ∈ D
    · simp [c0 l (h0 l lD)]
    · simp [q l (by simp [e, lD])]] at e
  simpa [ck, f_δ, δ_ne z hv] using e

theorem loss_dep (h : ¬ z.pt.Indep v) : Loss z v z.ker (v.place.locDeg F.G - β n) := by
  simp only [GPt.Indep, not_forall] at h
  obtain ⟨a, h, ne⟩ := h
  simpa using Drop.rel hp hv B (D := ∅) (by simp [Drop]) h ne (by simp)

theorem loss_span (h : ¬ z.pt.SpansAt v) : Loss z v z.ker (v.place.locDeg F.G - β n) := by
  by_cases ind : z.pt.Indep v
  swap; · exact loss_dep hp hv B ind
  have := mt (spansAt hv ind) h
  push Not at this
  obtain ⟨i, l, e, H⟩ := this
  obtain ⟨g, mg, eg, ne⟩ := indep_ne hv ind (show i ≠ l by rintro rfl; omega)
  lift g to Dec v using mg
  refine ((diagonalDimensionDrop_zero hp hv B).one hp hv B (i := i) (l := l) (r' := v.place.locDeg F.G) (by omega) ?_ (by omega)).loss hp hv
  refine cut_lin (ev z v g i l) (by simp) ?_
  rintro x ⟨im, dg, lo⟩ (x0 : x g i l = 0) a
  have q (a : Dec v) (ea : F.ε a = 1) : x a i l = 0 := by
    obtain ⟨d, hd, m, hm, rfl⟩ := im
    simp only [dev_apply_diag hv hm] at dg
    rw [dev_apply_adjacent hv hm e] at x0 ⊢
    have c := d_congr hd (fun _ => id) (a := ((upt n b S).δ v i g - (upt n b S).δ v l g) * ((upt n b S).loc v a).y i l)
      (c := ((upt n b S).loc v g).y i l * ((upt n b S).δ v i a - (upt n b S).δ v l a)) (by simpa [f_δ, f_loc] using H g a eg ea)
    simp only [hd.2.1, d_sub hd, dg, map_sub, f_δ] at c
    apply mul_left_cancel₀ (sub_ne_zero.2 ne)
    linear_combination c + (z.pt.δ v i a - z.pt.δ v l a) * x0 - (m i i - m l l) * H g a eg ea
  have c := lo.2 a (a⁻¹ * (g * a))
  rw [mul_inv_cancel_left] at c
  replace c := (lo.2 g a).symm.trans c
  simp only [x0, q (a⁻¹ * (g * a)) (by simp [eg]), zero_div, mul_zero, add_zero, zero_add] at c
  by_contra w
  exact ne (eq_of_div_eq_one (mul_right_cancel₀ (div_ne_zero w (δ_ne z hv l a)) (by rw [c, one_mul])))

theorem loss_thin (J : Finset (Fin (v.place.locDeg F.G + 1))) (H : ∀ j ∈ J, (z.pt.x (B.g j)).y = 1)
    (big : J.card * β n + J.card + β n ≤ v.place.locDeg F.G) : Loss z v z.ker (J.card * β n) := by
  by_cases sm : ∃ (i : _) (A : Finset (Y n b S)), A.card ≤ J.card ∧ Drop z v (z.ker ∪ A) {i}
  · obtain ⟨i, A, le, dr⟩ := sm
    exact .of_union (((dr.one hp hv B).any hp hv B (by zify at le big; linarith)).loss hp hv)
  have die (h) (m : Im z v z.ker h) (j) (hj : j ∈ J) : h (B.g j) = 0 := by
    obtain ⟨d, hd, m, hm, rfl⟩ := m
    have e : ((upt n b S).loc v (B.g j)).y.map z.f = (1 : Mat n (Y n b S)).map z.f := by simp [map_loc, loc_y_eq_one_of_x_y_eq_one (fl z) v (H j hj)]
    rw [dev_eq_matrixDerivative, ← matrixDerivative_one (upt n b S).t m hd, dv, dv, e]
    congr 1; ext i l
    exact d_congr hd (fun _ => id) (congrFun₂ e i l)
  refine ((dLoss_of_le_sum_card hp hv B (fun j => if j ∈ J then univ else ∅) le_rfl fun h m j q i => ?_).total hv (fun _ => J.card) ?_ ?_).loss hp hv
  · by_cases hj : j ∈ J
    · simp [die h m j hj]
    · exact q i (by simp [hj])
  swap
  · simp [apply_ite Finset.card, ← card_roots n (up v)]; linarith
  rintro ⟨i, l⟩ m
  have ne : i ≠ l := fun e => by simp [e] at m
  refine rootDimensionDrop_card hp hv ?_ J B.g ?_ die
  · by_contra! c
    exact sm ⟨i, ∅, by simp, drop_one hv ne fun d hd g e => (d_congr hd (fun _ => .inl) (by simpa [f_δ] using c g g.2)).trans e⟩
  let α := (Units.coeHom _).comp (ch (ufl n b S) hv i / ch (ufl n b S) hv l)
  have eα (g) : α g * (upt n b S).δ v l g = (upt n b S).δ v i g :=
    by simp only [α, ← localCharacter_apply₃ (ufl n b S) hv, MonoidHom.comp_apply, Units.coeHom_apply, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
  have fα (y : Point (Y n b S)) (g) : y.f (α g) = y.pt.δ v i g / y.pt.δ v l g :=
    eq_div_of_mul_eq (δ_ne y hv l g) (by simp only [← f_δ, ← map_mul, eα])
  have res (g) : α g - 1 ∈ maximalIdeal _ := by
    obtain ⟨y, hy⟩ : ∃ y : Point (Y n b S), y.ker = maximalIdeal _ := ⟨_, Point.ker_ofPrime _⟩
    have : (y.pt.x g).y = 1 := by
      rw [← Matrix.map_one y.f (map_zero _) (map_one _)]
      ext i l
      exact sub_eq_zero.1 ((map_sub y.f _ _).symm.trans (hy.ge ((isLocPt_universalPoint n b S).mem (.y g i l))))
    simp [← hy, fα, GPt.δ, loc_y_eq_one_of_x_y_eq_one (fl y) v this]
  rcases B.free_or_small hv J z hp α (root_cont (ufl n b S) hv i l) res
    (by simpa [((ufl n b S).tors v hv _ B.s_mem).1] using eα B.s) with fr | ⟨A, le, hA⟩
  · exact fun c => (fr c).imp fun u q => ⟨⟨q.1, by simpa only [fα] using q.2.1⟩, q.2.2⟩
  · exact (sm ⟨i, A, le, drop_one hv ne fun d hd g e => by simp [← eα, hd.2.1, e, (hA hd).2.2 _ ⟨g, rfl⟩]⟩).elim
end

variable {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker) (B : LocBasis α.v)
include hα B

theorem root_eq_zero (le : ↑((upt n b S).rootIdeal α) ⊆ s) {h} (im : Im z α.v s h) (lo : Low h α.i α.k)
    (H : ∀ j, h (B.g j) α.i α.k = 0) : ∀ g, h g α.i α.k = 0 := by
  refine lo.eq_zero hp α.wild B (root_δ hα) ?_ H
  obtain ⟨d, hd, m, hm, rfl⟩ := im
  have q : ((upt n b S).loc α.v B.s).y α.i α.k ∈ (upt n b S).rootIdeal α := Ideal.subset_span (.inr ⟨_, B.s_mem, rfl⟩)
  simp [dev_apply_adjacent α.wild hm (pos_root α), root_δ hα, hd.2.2 _ (le q), ← f_loc, z.mem_ker.1 (hα q)]

theorem loss_root (h : z.pt.OnlyRel α.v α.i α.k) : Loss z α.v ((upt n b S).rootIdeal α) (α.v.place.locDeg F.G + 1) := by
  refine (((drop_root α le_rfl).one hp α.wild B).total α.wild 0 ?_ (by simp)).loss hp α.wild
  rintro ⟨i, l⟩ m
  by_cases! e : ∃ g ∈ Dec α.v, z.pt.δ α.v i g ≠ z.pt.δ α.v l g
  · exact rootDimensionDrop_zero_of_ne hp α.wild e
  obtain ⟨c, hc⟩ := (h _).1 (rel_root α.wild fun g m _ => e g m)
  obtain ⟨rfl, rfl⟩ : i = α.i ∧ l = α.k := by
    have x := congrFun hc i
    have y := congrFun hc l
    have := pos_root α
    simp only [mem_roots] at m
    simp only [rootVec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ← pos_inj (up α.v), m.ne, m.ne', if_true, if_false] at x y ⊢
    split_ifs at x y <;> omega
  exact cut_of univ (fun j => ev z α.v (B.g j) α.i α.k) (by simp) fun h m q =>
    root_eq_zero hp hα B le_rfl m.1 m.2.2 fun j => q j (mem_univ _)

theorem loss_root_dep (h : ¬ z.pt.OnlyRel α.v α.i α.k) : Loss z α.v z.ker (α.v.place.locDeg F.G + 1 + (α.v.place.locDeg F.G - β n)) := by
  have r := rel_smul (rel_root α.wild fun g m _ => root_δ hα g m)
  contrapose! h
  refine fun a => ⟨fun ha => ⟨a α.i, by_contra fun ne => h ?_⟩, fun ⟨c, e⟩ => e ▸ r c⟩
  simpa using (drop_root α hα).rel hp α.wild B (rel_sub α.wild ha (r _)) (sub_ne_zero.2 ne) (by simp [rootVec, root_ne α])

theorem loss_root_entry (h : ∀ g ∈ Dec α.v, F.ε g = 1 → (z.pt.loc α.v g).y α.i α.k = 0) :
    Loss z α.v z.ker (α.v.place.locDeg F.G + 1 + (α.v.place.locDeg F.G - β n)) := by
  refine (((drop_root α hα).one hp α.wild B).one hp α.wild B (i := α.i) (l := α.k) (r' := α.v.place.locDeg F.G)
    (by simp [pos_root]) ?_ (by omega)).loss hp α.wild
  refine cut_lin (ev z α.v (B.g 0) α.i α.k) (by simp) fun x m q => root_eq_zero hp hα B hα m.1 m.2.2 fun j => ?_
  rcases eq_or_ne j 0 with rfl | j0; · exact q
  obtain ⟨d, hd, m, hm, rfl⟩ := m.1
  have e := h _ (B.g j).2 (B.eps j j0)
  simp [dev_apply_adjacent α.wild hm (pos_root α), root_δ hα, hd.2.2 _ ((f_loc ..).trans e), e]

end ArtinAllFields.Gal.Count
