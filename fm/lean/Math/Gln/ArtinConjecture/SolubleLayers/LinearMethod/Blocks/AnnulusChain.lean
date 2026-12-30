import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FundamentalAnnulus
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.BlockSummands
open FrobeniusEquationRadii
variable {p : ℕ} [Fact p.Prime] {K : PField p} {R n m T : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [TopologicalSpace T] {J J' : Ivl} {ρ : ContinuousWeilRep K R n} {s : ℝ}

abbrev ann (s : ℝ) (j : ℤ) : Ivl := about (s + j)
abbrev halfIntegerCircle (s : ℝ) (j : ℤ) : Ivl := .pure (s + j + 1 / 2)
scoped macro "ivl" : tactic => `(tactic| (refine And.intro ?_ ?_ <;> simp -failIfUnchanged [about, -Int.cast_le] <;> linarith))
theorem le_of (h : J.fst ≤ J'.fst ∧ J'.snd ≤ J.snd) : J' ≤ J := h
theorem lo (s : ℝ) (j : ℤ) : halfIntegerCircle s j ≤ ann s j := le_of (by ivl)
theorem hi (s : ℝ) (j : ℤ) : halfIntegerCircle s j ≤ ann s (j + 1) := le_of (by ivl)
theorem fits_ann {w : weil K} {j k : ℤ} (e : k = j + deg w.1) : Fits w (ann s k) (ann s j) := by subst e; ivl

theorem co_add (x y : n → Ann p R J) : co (x + y) = co x + co y := by ext; simp [co]
theorem co_neg (x : n → Ann p R J) : co (-x) = -co x := by ext; simp [co]
theorem co_sub (x y : n → Ann p R J) : co (x - y) = co x - co y := by ext; simp [co]
theorem op_eq_iff (h) {x : n → Ann p R J} {y} : op ρ 1 J J' h x = y ↔ co x = co y :=
  ⟨fun e => by rw [← e, co_op], fun e => co_inj (by rwa [co_op])⟩
variable (ρ) in
theorem op_inj (h : J' ≤ J) : Function.Injective (op ρ 1 J J' (fits_one h)) := fun _ _ e => co_inj (by rwa [op_eq_iff, co_op] at e)
theorem periodRestrict_denseRange : DenseRange (rs (p := p) (R := R) (n := n) J) := DenseRange.piMap fun _ => Ann.dense_res

variable (J) in
def Lives (c : T → n → Tilt.basis p → R) : Prop := ∃ x : T → n → Ann p R J, Continuous x ∧ ∀ t, co (x t) = c t
theorem Lives.mono {c : T → n → Tilt.basis p → R} (h : Lives J c) (le : J' ≤ J) : Lives J' c :=
  h.elim fun _ h => ⟨_, (op (1 : ContinuousWeilRep (⊥ : PField p) R n) 1 J J' (fits_one le)).continuous.comp h.1, fun t => (co_op _ _).trans (h.2 t)⟩
theorem Lives.sup {c : T → n → Tilt.basis p → R} (h : Lives J c) (k : Lives J' c) : Lives (J ⊔ J') c := by
  obtain ⟨⟨x, cx, hx⟩, y, cy, hy⟩ := And.intro h k
  choose z a b using fun t i => AnnulusFontaineMap.exists_sup (x := x t i) (y := y t i) (congrFun₂ ((hx t).trans (hy t).symm) i)
  refine ⟨z, continuous_pi fun i => ?_, fun t => by rw [← hx]; ext; simp [co, ← a]⟩
  exact (AddMonoidHomClass.isometry_of_norm ((Ann.res le_sup_left).prod (Ann.res le_sup_right)) AnnulusFontaineMap.norm_sup).comp_continuous_iff.1
    ((((continuous_apply i).comp cx).prodMk ((continuous_apply i).comp cy)).congr fun t => (Prod.ext (a t i) (b t i)).symm)

theorem le_window {j k : ℤ} (h : s + j - 1 / 2 ≤ J.fst) (h' : J.snd ≤ s + k + 1 / 2) : J ≤ ann s j ⊔ ann s k :=
  le_of ⟨min_le_of_left_le h, le_max_of_le_right h'⟩

variable (ρ) in
theorem glue (x : ∀ j, T → n → Ann p R (ann s j)) (c : ∀ j, Continuous (x j))
    (h : ∀ j t, op ρ 1 _ _ (fits_one (hi s j)) (x (j + 1) t) = op ρ 1 _ _ (fits_one (lo s j)) (x j t)) :
    ∃ y : T → n → Per p R, Continuous y ∧ ∀ j t, rs _ (y t) = x j t := by
  simp only [op_eq_iff, co_op] at h
  have e (j t) : co (x j t) = co (x 0 t) := by
    have := Function.Periodic.int_mul_eq (f := fun j => co (x j t)) (c := 1) (h · t) j
    rwa [Int.cast_id, mul_one] at this
  have l (J : Ivl) : Lives J fun t => co (x 0 t) := (Lives.sup ⟨_, c ⌊J.fst - s⌋, e _⟩ ⟨_, c ⌈J.snd - s⌉, e _⟩).mono
    (le_window (by linarith [Int.floor_le (J.fst - s)]) (by linarith [Int.le_ceil (J.snd - s)]))
  choose z cz hz using l
  choose y hy using fun t i => Per.exists_of_compatible (z · t i) fun J J' k =>
    congrFun ((op_one (ρ := ρ) (fits_one k) _).symm.trans ((op_eq_iff _).2 ((hz J t).trans (hz J' t).symm))) i
  exact ⟨y, continuous_pi fun i => Per.isUniformEmbedding.isEmbedding.continuous_iff.2 (continuous_pi fun J =>
    ((continuous_apply i).comp (cz J)).congr fun t => (hy t i J).symm), fun j t => (funext (hy t · _)).trans (co_inj ((hz _ t).trans (e j t).symm))⟩

variable (ρ) in
theorem cousin (x : ∀ j, n → Ann p R (halfIntegerCircle s j)) : ∃ a : ∀ j, n → Ann p R (ann s j),
    ∀ j, op ρ 1 _ _ (fits_one (hi s j)) (a (j + 1)) - op ρ 1 _ _ (fits_one (lo s j)) (a j) = x j := by
  obtain ⟨D, hD⟩ : ∃ D : ∀ j, (∀ j, n → Ann p R (ann s j)) →L[R] n → Ann p R (halfIntegerCircle s j),
      ∀ j a, D j a = op ρ 1 _ _ (fits_one (hi s j)) (a (j + 1)) - op ρ 1 _ _ (fits_one (lo s j)) (a j) :=
    ⟨fun j => (op ρ 1 _ _ (fits_one (hi s j))).comp (.proj (j + 1)) - (op ρ 1 _ _ (fits_one (lo s j))).comp (.proj j), fun _ _ => rfl⟩
  simp only [← hD]
  have cD (j a) : co (D j a) = co (a (j + 1)) - co (a j) := by rw [hD, co_sub, co_op, co_op]
  have one (N : ℕ) (k : ℤ) : ∃ a, ∀ j, k - N < j → j < k + N → D j a = if j = k then x j else 0 := by
    choose l r h using fun i : n => Ann.exists_split (p := p) (R := R) (I := halfIntegerCircle s k) (J := ⟨(s + k + 1 / 2 - N, s + k + 1 / 2), by simp⟩)
      (J' := ⟨(s + k + 1 / 2, s + k + 1 / 2 + N), by simp⟩) (le_of (by ivl)) (le_of (by ivl)) rfl rfl
    replace h : co (fun i => l i (x k i)) + co (fun i => r i (x k i)) = co (x k) := by
      ext i b; simpa [co] using congrArg (Ann.coef b) (h i (x k i)).1
    generalize (fun i => l i (x k i)) = l, (fun i => r i (x k i)) = r at h
    have (j : ℤ) (a : k - N + 1 ≤ j) (b : j ≤ k + N) : ∃ y : n → Ann p R (ann s j), co y = if j ≤ k then co (-l) else co r := by
      split_ifs with c
      · rify at a c; exact ⟨op ρ 1 _ _ (by ivl) (-l), co_op _ _⟩
      · rw [not_le, ← Int.add_one_le_iff] at c; rify at b c; exact ⟨op ρ 1 _ _ (by ivl) r, co_op _ _⟩
    choose! a ha using this
    refine ⟨a, fun j _ _ => co_inj ?_⟩
    rw [cD, ha _ (by omega) (by omega), ha _ (by omega) (by omega)]
    obtain rfl | e := eq_or_ne j k
    · rw [if_neg (by omega), if_pos le_rfl, if_pos rfl, ← h, co_neg]; abel
    · simp only [show j + 1 ≤ k ↔ j ≤ k by omega, sub_self, e]; ext; simp [co]
  have fin (N : ℕ) : ∃ a, ∀ j ∈ Finset.Icc (-N : ℤ) N, D j a = x j := by
    choose a ha using one (2 * N + 1)
    refine ⟨∑ k ∈ Finset.Icc (-N : ℤ) N, a k, fun j hj => ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun k hk => ha k j (by simp at hj hk; omega) (by simp at hj hk; omega), Finset.sum_ite_eq, if_pos hj]
  choose a ha using fin
  have small (N : ℕ) (d) (h : ∀ j ∈ Finset.Icc (-N : ℤ) N, D j d = 0) :
      ∃ b, (∀ j, D j b = D j d) ∧ ∀ j ∈ Finset.Icc (-N : ℤ) N, ‖b j‖ ≤ (1 / 2) ^ N := by
    have e (j : ℤ) (a : -N ≤ j) : j ≤ N → co (d j) = co (d (-N)) := by
      induction j, a using Int.le_induction with
      | base => simp
      | succ j a ih => intro b; rw [← ih (by omega), ← sub_eq_zero, ← cD, h j (by simp; omega)]; ext; simp [co]
    obtain ⟨z, -, hz⟩ := Lives.sup (c := fun _ : Unit => co (d (-N))) ⟨fun _ => d (-N), continuous_const, fun _ => rfl⟩
      ⟨fun _ => d N, continuous_const, fun _ => e N (by omega) le_rfl⟩
    obtain ⟨u, hu⟩ := periodRestrict_denseRange.exists_dist_lt (z ()) (pow_pos one_half_pos N)
    refine ⟨d - fun _ => rs _ u, fun j => by rw [map_sub, hD j fun _ => rs _ u]; simp, fun j hj => le_trans ?_ hu.le⟩
    obtain ⟨a, b⟩ := Finset.mem_Icc.1 hj
    have f := fits_one (K := K) (le_window (J := ann s j) (s := s) (j := -N) (k := N) 
      (show _ ≤ s + j - 1 / 2 by gcongr) (show s + j + 1 / 2 ≤ _ by gcongr))
    rw [show (d - fun j => rs (ann s j) u) j = op ρ 1 _ _ f (z () - rs _ u) by simp [(op_eq_iff f).2 ((hz ()).trans (e j a b).symm)], op_one, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (Ann.norm_mor_le _ _ _).trans (norm_le_pi_norm _ i)
  choose b hb nb using fun N => small N (a (N + 1) - a N) fun j hj => by rw [map_sub, ha N j hj, ha _ j (by simp at hj ⊢; omega), sub_self]
  have ev (j : ℤ) : ∀ᶠ N : ℕ in atTop, j ∈ Finset.Icc (-N : ℤ) N := (eventually_ge_atTop j.natAbs).mono fun N _ => by simp; omega
  obtain ⟨c, hc⟩ : Summable b := Pi.summable.2 fun j => .of_norm_bounded_eventually_nat summable_geometric_two ((ev j).mono (nb · j))
  refine ⟨c + a 0, fun j => ?_⟩
  rw [map_add]
  refine tendsto_nhds_unique_of_eventuallyEq (((D j).hasSum hc).tendsto_sum_nat.add_const _) tendsto_const_nhds ((ev j).mono fun N h => ?_)
  simp only [hb, map_sub]
  rw [Finset.sum_range_sub fun N => D j (a N), sub_add_cancel, ha N j h]

theorem continuous_op (a : ∀ j, n → Ann p R (ann s j)) (j : ℤ) :
    Continuous fun w : weil K => op ρ w _ (ann s j) (fits_ann rfl) (a (j + deg w.1)) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun k _ => (ρ.continuous.matrix_elem i k).smul
    (continuous_of_locally_uniform_approx_of_continuousAt fun w u hu => ?_)
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨x, hx⟩ := Ann.dense_res.exists_dist_lt (a (j + deg w.1) k) hε
  refine ⟨{v | deg v.1 = deg w.1}, ((isOpen_discrete {degHom w.1}).preimage (degHom.continuous.comp continuous_subtype_val)).mem_nhds rfl,
    fun v => Per.res _ (v.1 • x), by fun_prop, fun v (e : deg v.1 = deg w.1) => h ?_⟩
  rw [← e, dist_eq_norm] at hx
  simpa [dist_eq_norm] using (Ann.norm_mor_le v.1 (Fits.mem (fits_ann rfl)) _).trans_lt hx

variable (ρ) in
def Prim (z : weil K → n → Per p R) (y : n → Ann p R J) : Prop := inertiaCoboundary₃ J ρ y = inertiaRestrict₂ J z
variable {z : weil K → n → Per p R} {y : n → Ann p R J} {w Φ : weil K} {x : Coh ρ} {t : Bool}

theorem prim_iff : Prim ρ z y ↔ ∀ g, op ρ (ofI g) J J (by ivl) y = rs J (z (ofI g)) + y :=
  funext_iff.trans (forall_congr' fun _ => sub_eq_iff_eq_add)
theorem prim_cob (x) : Prim ρ (cob ρ x) (rs J x) := prim_iff.2 fun g => by simp [cob_apply]
theorem inertiaRestrict_mem_inertiaCocycles (hz : z ∈ Z1 ρ) : inertiaRestrict₂ J z ∈ InertiaCocycles J ρ :=
  ⟨continuous_periodRestrict.comp (hz.1.comp ofI.continuous), fun v w => by simp [inertiaRestrict_eq, hz.2, inertiaTwist_eq_op]⟩
theorem cls_mem_dies_iff_exists_primitive (hz : z ∈ Z1 ρ) : cls ρ z ∈ inertiaTrivialClasses J ρ ↔ ∃ y : n → Ann p R J, Prim ρ z y := by
  refine ⟨fun ⟨c, ⟨y, hy⟩, e⟩ => ?_, fun h => ⟨⟨z, hz⟩, h, (cls_eq hz).symm⟩⟩
  obtain ⟨x, hx⟩ := (cls_eq_iff hz c.2).1 (e.symm.trans (cls_eq c.2).symm)
  exact ⟨rs J x + y, by rw [Prim, map_add, prim_cob x, hx, hy]; simp⟩
theorem Prim.op (h : Prim ρ z y) (hz : z ∈ Z1 ρ) (f : Fits w J J') : Prim ρ z (op ρ w J J' f y - rs J' (z w)) := prim_iff.2 fun g => by
  have e : w * ofI (cj w⁻¹ g) = ofI g * w := by simp [ofInertia_conj, ← mul_assoc]
  have a := congrArg (FrobeniusEquationRadii.op ρ w J J' f) (prim_iff.1 h (cj w⁻¹ g))
  have b := congrArg (fun v => rs J' (z v)) e
  simp only [hz.2, map_add] at b
  simp only [op_op, e, map_add, map_sub, op_periodRestrict] at a ⊢
  linear_combination a + b
theorem z_one (hz : z ∈ Z1 ρ) : z 1 = 0 := by simpa using hz.2 1 1
theorem inertiaTrivialClasses_le (f : Fits w J J') : inertiaTrivialClasses J ρ ≤ inertiaTrivialClasses J' ρ := fun x h => by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  obtain ⟨y, hy⟩ := (cls_mem_dies_iff_exists_primitive hz).1 h
  exact (cls_mem_dies_iff_exists_primitive hz).2 ⟨_, hy.op hz f⟩
theorem mem_pos : x ∈ pos ρ s t ↔ ∀ j : ℤ, j.bodd = t → x ∈ inertiaTrivialClasses (ann s j) ρ := by simp only [pos, Submodule.mem_iInf]
theorem exists_rep (hΦ : IsFrob Φ) (j : ℤ) : ∃ w : weil K, j + deg w.1 ∈ Set.Ico 0 (deg Φ.1) :=
  (existsUnique_add_zsmul_mem_Ico hΦ.1 j 0).exists.elim fun k h => ⟨Φ ^ k, by simpa using h⟩

variable (ρ) in
def rZ (h : J' ≤ J) : (inertia K → n → Ann p R J) →ₗ[R] inertia K → n → Ann p R J' := (op ρ 1 J J' (fits_one h)).toLinearMap.compLeft _
theorem rZ_apply_eq_op_one (h : J' ≤ J) (c g) : rZ ρ h c g = op ρ 1 J J' (fits_one h) (c g) := rfl
theorem rZ_coboundary_eq (h : J' ≤ J) : rZ ρ h (inertiaCoboundary₃ J ρ y) = inertiaCoboundary₃ J' ρ (op ρ 1 J J' (fits_one h) y) := funext fun g => by simp [rZ_apply_eq_op_one, inertiaCoboundary_apply, inertiaTwist_eq_op]
theorem rZ_mem_cocycles (h : J' ≤ J) {c} (hc : c ∈ InertiaCocycles J ρ) : rZ ρ h c ∈ InertiaCocycles J' ρ :=
  ⟨(op ρ 1 J J' (fits_one h)).continuous.comp hc.1, fun v w => by simp [rZ_apply_eq_op_one, hc.2, inertiaTwist_eq_op]⟩

theorem inertiaCoboundary_injective (h : Cut ρ s) {k : ℤ} (le : halfIntegerCircle s k ≤ J) : Function.Injective (inertiaCoboundary₃ J ρ) := fun _ _ e =>
  op_inj ρ le ((h k).1 (by rw [← rZ_coboundary_eq le, e, rZ_coboundary_eq]))
theorem Prim.op_eq (a : Prim ρ z y) {y' : n → Ann p R J'} (b : Prim ρ z y') (hz : z ∈ Z1 ρ) (h : Cut ρ s) {k : ℤ} (le : halfIntegerCircle s k ≤ J') (f : Fits w J J') :
    FrobeniusEquationRadii.op ρ w J J' f y = y' + rs J' (z w) := eq_add_of_sub_eq (inertiaCoboundary_injective h le (Eq.trans (a.op hz f) (Eq.symm b)))
theorem cob_inj (h : Cut ρ s) : Function.Injective (cob ρ) := fun x y e =>
  periodRestrict_injective (halfIntegerCircle s 0) ((h 0).1 (by rw [prim_cob x, prim_cob y, e]))

theorem eq_zero (h : Cut ρ s) (k : ∀ j, x ∈ inertiaTrivialClasses (ann s j) ρ) : x = 0 := by
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  choose y hy using fun j => (cls_mem_dies_iff_exists_primitive hz).1 (k j)
  obtain ⟨u, -, hu⟩ := glue ρ (fun j (_ : Unit) => y j) (fun _ => continuous_const) fun j _ => by
    obtain ⟨b, hb⟩ := (h j).2 (inertiaRestrict_mem_inertiaCocycles hz)
    rw [(hy _).op_eq hb hz h le_rfl, (hy _).op_eq hb hz h le_rfl]
  refine (cls_eq_zero hz).2 ⟨u (), funext fun w => periodRestrict_injective (ann s 0) ?_⟩
  rw [cob_apply, map_sub, ← op_periodRestrict (fits_ann rfl), hu, hu, (hy _).op_eq (hy 0) hz h (lo s 0), add_sub_cancel_left]

variable [FiniteDimensional ℚ_[p] K]
theorem exists_sup {I : Ivl} (a : Acyclic I ρ) (h : I ≤ J) (h' : I ≤ J') (e : I.snd = J.snd) (e' : I.fst = J'.fst) {c c'} (hc : c ∈ InertiaCocycles J ρ) (hc' : c' ∈ InertiaCocycles J' ρ) :
    ∃ z ∈ InertiaCocycles (J ⊔ J') ρ, ∃ y y', rZ ρ le_sup_left z = c + inertiaCoboundary₃ J ρ y ∧ rZ ρ le_sup_right z = c' + inertiaCoboundary₃ J' ρ y' := by
  obtain ⟨b, hb⟩ := a.2 (sub_mem (rZ_mem_cocycles h' hc') (rZ_mem_cocycles h hc))
  obtain ⟨y, y', rfl⟩ : ∃ y y', op ρ 1 _ _ (fits_one h) y - op ρ 1 _ _ (fits_one h') y' = b := by
    obtain ⟨l, r, k⟩ := Ann.exists_split (p := p) (R := R) h h' e e'
    exact ⟨fun i => l (b i), fun i => -r (b i), by ext; simp [op_one, (k _).1]⟩
  have q : rZ ρ h' (c' + inertiaCoboundary₃ J' ρ y') = rZ ρ h (c + inertiaCoboundary₃ J ρ y) := by
    simp only [map_add, map_sub, rZ_coboundary_eq] at hb ⊢; linear_combination -hb
  have m := add_mem hc (inertiaCoboundary_mem_inertiaCocycles y)
  replace q (g) := ((op_eq_iff (fits_one h')).1 (congrFun q g)).trans (co_op (fits_one h) _)
  obtain ⟨z, cz, hz⟩ := Lives.sup ⟨_, m.1, fun _ => rfl⟩ ⟨_, (add_mem hc' (inertiaCoboundary_mem_inertiaCocycles y')).1, q⟩
  have l : rZ ρ le_sup_left z = c + inertiaCoboundary₃ J ρ y := funext fun g => (op_eq_iff (fits_one le_sup_left)).2 (hz g)
  exact ⟨z, ⟨cz, fun v w => op_inj ρ le_sup_left (by rw [← l] at m; simpa [rZ_apply_eq_op_one, inertiaTwist_eq_op] using m.2 v w)⟩, y, y', l,
    funext fun g => (op_eq_iff (fits_one le_sup_right)).2 ((hz g).trans (q g).symm)⟩

theorem exists_pieces (h : Cut ρ s) (hΦ : IsFrob Φ) (c : ∀ j : ℤ, InertiaCocycles (ann s j) ρ) :
    ∃ z ∈ Z1 ρ, ∀ j ∈ Set.Ico 0 (deg Φ.1), inertiaRestrict₂ _ z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
  have keep {J : Ivl} {j z} {le : ann s j ≤ J} (y) (k : rZ ρ le z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ)) :
      rZ ρ le (z + inertiaCoboundary₃ J ρ y) - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
    rw [map_add, add_sub_right_comm, rZ_coboundary_eq]; exact add_mem k ⟨_, rfl⟩
  have (k : ℤ) (hk : 0 ≤ k) : ∃ J : Ivl, J.fst = s - 1 / 2 ∧ J.snd = s + k - 1 / 2 ∧ ∃ z ∈ InertiaCocycles J ρ,
      ∀ j ∈ Set.Ico 0 k, ∃ le : ann s j ≤ J, rZ ρ le z - (c j).1 ∈ LinearMap.range (inertiaCoboundary₃ _ ρ) := by
    induction k, hk using Int.le_induction with
    | base => exact ⟨.pure _, rfl, by simp, 0, zero_mem _, by simp⟩
    | succ k hk ih =>
      obtain ⟨J, a, b, z, hz, ih⟩ := ih
      have := J.2
      obtain ⟨u, hu, y, y', l, r⟩ := exists_sup (h (k - 1)) (le_of (by ivl)) (le_of (by ivl)) (by simp; linarith) (by simp [about]; linarith) hz (c k).2
      refine ⟨_, Eq.trans ?_ a, Eq.trans (b := s + k + 1 / 2) ?_ (by push_cast; ring), u, hu, fun j hj => ?_⟩
      iterate 2 simp [about]; linarith
      obtain rfl | lt := (Int.lt_add_one_iff.1 hj.2).eq_or_lt
      · exact ⟨le_sup_right, y', by rw [r, add_sub_cancel_left]⟩
      obtain ⟨le, q⟩ := ih j ⟨hj.1, lt⟩
      refine ⟨le.trans le_sup_left, ?_⟩
      convert keep y q using 2
      rw [← l]; funext g; simp [rZ_apply_eq_op_one]
  obtain ⟨J, a, b, z, hz, k⟩ := this _ hΦ.1.le
  have := J.2
  have F : Fund Φ (halfIntegerCircle s (-1)) J := ⟨hΦ, by simp; linarith, by simp; linarith⟩
  obtain ⟨y₀, h₀⟩ := (h _).2 (rZ_mem_cocycles F.le hz)
  obtain ⟨y₁, h₁⟩ := (h (deg Φ.1 - 1)).2 (rZ_mem_cocycles (le_of (by ivl)) hz)
  have f : Fits Φ (halfIntegerCircle s (deg Φ.1 - 1)) (halfIntegerCircle s (-1)) := by ivl
  obtain ⟨u, hu, y, l, -⟩ := F.exists_cocycle (b := op ρ Φ _ _ f y₁ - y₀) ⟨hz, fun g g' e => by
    rw [map_sub, h₀, Pi.sub_apply, rZ_apply_eq_op_one, op_one, sub_left_inj, show twA ρ Φ F.mem = op ρ Φ _ _ F.fits from rfl]
    simpa only [rZ_apply_eq_op_one, inertiaCoboundary_apply, inertiaTwist_eq_op, map_sub, op_op, mul_one, show ofI g * Φ = Φ * ofI g' from Subtype.ext e]
      using congrArg (op ρ Φ _ _ f) (congrFun h₁ g')⟩
  refine ⟨u, hu, fun j hj => ?_⟩
  convert keep y (k j hj).2 using 2
  rw [← l]; funext g; simp [rZ_apply_eq_op_one, inertiaRestrict_eq]

def pair {B : Type} [CommRing B] [Algebra R B] (Q : Matrix n m R) : (n → B) →+ (m → B) →+ Unit → B :=
  .mk' (fun x => .mk' (fun y _ => ∑ i, ∑ j, Q i j • (x i * y j)) fun _ _ => by ext; simp [mul_add, Finset.sum_add_distrib])
    fun _ _ => AddMonoidHom.ext fun _ => by ext; simp [add_mul, Finset.sum_add_distrib]
theorem pair_apply {B : Type} [CommRing B] [Algebra R B] (Q : Matrix n m R) (x : n → B) (y u) : pair Q x y u = ∑ i, ∑ j, Q i j • (x i * y j) := rfl

variable [HasQuad K]
theorem bodd_deg (j : ℤ) (w : weil K) : (j + deg w.1).bodd = j.bodd := (even_deg w).elim fun _ h => by simp [h]

theorem cup {ρ' : ContinuousWeilRep K R m} (h : Cut ρ s) (h' : Cut ρ' s) (χ : ContinuousWeilRep K R Unit) {Q : Matrix n m R}
    (hQ : ∀ w, (ρ w)ᵀ * Q * ρ' w = χ w () () • Q) {c c'} (hc : c ∈ Z1 ρ) (hc' : c' ∈ Z1 ρ') (a : cls ρ c ∈ pos ρ s t)
    (a' : cls ρ' c' ∈ pos ρ' s !t) : ∃ b : weil K → Unit → Per p R, Continuous b ∧ ∀ v w, b v + tw χ v (b w) - b (v * w) = pair Q (c v) (tw ρ' v (c' w)) := by
  have opp (w J J' f x y) : op χ w J J' f (pair Q x y) = pair Q (op ρ w J J' f x) (op ρ' w J J' f y) := by
    have e (Q : Matrix n m R) (x : n → Ann p R J') (y u) : pair Q x y u = x ⬝ᵥ Q.map (algebraMap R _) *ᵥ y := by
      simp [pair_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Algebra.smul_def, mul_left_comm]
    have o {n : Type} [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) (x) :
        op ρ w J J' f x = (ρ w).map (algebraMap R _) *ᵥ fun i => Ann.mor w.1 (Fits.mem f) (x i) := by
      ext; simp [op, annulusTwist_apply, dotProduct, Matrix.mulVec, Algebra.smul_def]
    ext u
    rw [e, o ρ, o ρ', ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hQ, ← e _ _ _ u]
    simp [op, annulusTwist_apply, pair_apply, Finset.smul_sum, mul_smul]
  choose! y hy using fun j e => (cls_mem_dies_iff_exists_primitive hc).1 (mem_pos.1 a j e)
  choose! y' hy' using fun j e => (cls_mem_dies_iff_exists_primitive hc').1 (mem_pos.1 a' j (Bool.eq_not.2 e))
  choose u hu using fun j => (h j).2 (inertiaRestrict_mem_inertiaCocycles hc)
  choose u' hu' using fun j => (h' j).2 (inertiaRestrict_mem_inertiaCocycles hc')
  obtain ⟨β, hβ⟩ : ∃ β : ∀ j, weil K → Unit → Ann p R (ann s j), ∀ j w,
    β j w = if j.bodd = t then pair Q (y j) (rs _ (c' w)) else -pair Q (rs _ (c w)) (y' j + rs _ (c' w)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Bool → ∀ k, Unit → Ann p R (halfIntegerCircle s k), ∀ b k, μ b k = if b = t then 0 else pair Q (u k) (u' k) := ⟨_, fun _ _ => rfl⟩
  have fc (k : ℤ) (w : weil K) : Fits w (halfIntegerCircle s (k + deg w.1)) (halfIntegerCircle s k) := by ivl
  have key {j k} (le : halfIntegerCircle s k ≤ ann s j) (w) :
      op χ 1 _ _ (fits_one le) (β j w) = pair Q (u k) (rs _ (c' w)) - op χ w _ _ (fc k w) (μ j.bodd _) + μ j.bodd k := by
    by_cases e : j.bodd = t <;> simp only [hβ, hμ, e, if_true, if_false, map_neg, opp]
    · simp [(hy j e).op_eq (hu k) hc h le_rfl, z_one hc]
    rw [(op ρ' 1 _ _ _).map_add, (hy' j e).op_eq (hu' k) hc' h' le_rfl, Prim.op_eq (hu _) (hu k) hc h le_rfl, Prim.op_eq (hu' _) (hu' k) hc' h' le_rfl]
    simp only [z_one hc', op_periodRestrict, tw_one, map_add, map_zero, AddMonoidHom.add_apply]; abel
  obtain ⟨a, ha⟩ := cousin χ fun k => μ (k + 1).bodd k - μ k.bodd k
  have idx {j k : ℤ} (e : j = k) (w J f) : op χ w _ J f (a j) = op χ w _ J (e ▸ f) (a k) := by subst e; rfl
  obtain ⟨b, cb, hb⟩ := glue χ (fun j w => β j w + op χ w _ (ann s j) (fits_ann rfl) (a (j + deg w.1)) - a j)
    (fun j => (Continuous.add (continuous_pi fun _ => by
      have := hc.1; have := hc'.1
      by_cases e : j.bodd = t <;> simp only [hβ, e, if_true, if_false, Pi.neg_apply, pair_apply, Pi.add_apply, periodRestrict_apply] <;> fun_prop)
      (continuous_op a j)).sub continuous_const) fun j w => by
    have := congrArg (op χ w _ _ (fc j w)) (ha (j + deg w.1))
    simp only [map_add, map_sub, op_op, one_mul, mul_one, key (lo s j), key (hi s j), Int.bodd_add _ 1, bodd_deg,
      idx (add_right_comm j 1 (deg w.1))] at this ha ⊢
    linear_combination this - ha j
  obtain ⟨j, e⟩ : ∃ j : ℤ, j.bodd = t := by cases t; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  refine ⟨b, cb, fun v w => periodRestrict_injective (ann s j) ?_⟩
  rw [map_sub, map_add, ← op_periodRestrict (fits_ann rfl), hb, hb, hb, show ∀ x y, rs (p := p) (R := R) (ann s j) (pair Q x y) = pair Q (rs _ x) (rs _ y) from
    fun _ _ => by ext; simp [periodRestrict_apply, pair_apply]]
  simp only [hβ, bodd_deg, e, if_true, map_add, map_sub, op_op, opp, op_periodRestrict, hc'.2, AddMonoidHom.add_apply,
    (hy _ ((bodd_deg j v).trans e)).op_eq (hy j e) hc h (lo s j), idx (show j + deg (v * w).1 = j + deg v.1 + deg w.1 by simp [add_assoc])]
  abel
end ArtinSoluble.L.Blk.BlockSummands
