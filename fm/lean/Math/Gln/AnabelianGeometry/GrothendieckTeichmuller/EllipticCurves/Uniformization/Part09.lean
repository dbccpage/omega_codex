import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Set
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem discretePathClass_refl_eq_one₂ {Y : Type} [TopologicalSpace Y] (x : Y) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem discretePathClass_symm_eq_inv {Y : Type} [TopologicalSpace Y] {x y : Y} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl_eq_one₂]

theorem discretePathClass_induction_cover {Y ι : Type} [TopologicalSpace Y] (c : ι → Set Y) (ho : ∀ i, IsOpen (c i))
    (hc : ∀ y, ∃ i, y ∈ c i) (R : Y → PathGroupoidUniversalGroup Y → Prop)
    (st : ∀ i z w (p : Path z w) a, (∀ s, p s ∈ c i) → R z a → R w (discretePathClass p * a))
    {x y : Y} (r : Path x y) (h0 : R x 1) : R y (discretePathClass r) := by
  obtain ⟨t, t0, tm, ⟨n, hn⟩, hi⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => r ⁻¹' c i) (fun i => (ho i).preimage r.continuous)
    (fun s _ => mem_iUnion.2 (hc (r s)))
  have k : ∀ m, R (r (t m)) (discretePathClass (r.subpath 0 (t m))) := by
    intro m
    induction m with
    | zero => rw [t0, Path.subpath_self, discretePathClass_refl_eq_one₂, r.source]; exact h0
    | succ m ih =>
      obtain ⟨i, hi⟩ := hi m
      have := st i _ _ (r.subpath (t m) (t (m + 1))) _ (fun s => by
        have : r.subpath (t m) (t (m + 1)) s ∈ r '' Icc (t m) (t (m + 1)) :=
          Path.range_subpath_of_le r _ _ (tm m.le_succ) ▸ mem_range_self s
        obtain ⟨u, hu, e⟩ := this
        exact e ▸ hi hu) ih
      rwa [← ucls_path_trans, ucls_eq_of_homotopic ⟨Path.Homotopy.subpathTransSubpath r _ _ _⟩] at this
  have k1 := k n
  rw [hn n le_rfl, Path.subpath_zero_one] at k1
  have k2 : ∀ x' y' (a : x' = x) (b : y' = y), R y' (discretePathClass (r.cast a b)) → R y (discretePathClass r) := by
    rintro _ _ rfl rfl h; exact h
  exact k2 _ _ _ _ k1

theorem Ok_const_of_not_Lat_one {v : V} (h : ¬ Lat 1 v) : IsAdmissibleTuple (fun _ : Unit => v) :=
  ⟨fun _ => h, fun _ _ e => (e rfl).elim⟩

theorem unitTuple_ext {z w : X Unit} (a : z.1.1 = w.1.1) (b : z.1.2 () = w.1.2 ()) : z = w :=
  Subtype.ext (Prod.ext a (funext fun _ => b))

def IsPathClassWithin (C : Set V) (z w : X Unit) (a : PathGroupoidUniversalGroup (X Unit)) : Prop :=
  ∃ p : Path z w, (∀ s, (p s).1.2 () ∈ C) ∧ discretePathClass p = a

def IsConvexRegion (C : Set V) : Prop := Convex ℝ C ∧ ∀ v ∈ C, ¬ Lat 1 v

theorem exists_interpolation_within {C : Set V} (hC : IsConvexRegion C) {T : Type} [TopologicalSpace T] (A B : T → X Unit)
    (s : T → unitInterval) (hA : Continuous A) (hB : Continuous B) (hs : Continuous s)
    (mA : ∀ t, (A t).1.2 () ∈ C) (mB : ∀ t, (B t).1.2 () ∈ C) :
    ∃ f : C(T, X Unit), ∀ t, (f t).1.2 () ∈ C ∧ (s t = 0 → f t = A t) ∧ (s t = 1 → f t = B t) ∧
      (A t = B t → f t = A t) := by
  have m : ∀ t, (1 - (s t : ℝ)) • (A t).1.2 () + (s t : ℝ) • (B t).1.2 () ∈ C := fun t =>
    hC.1 (mA t) (mB t) (sub_nonneg.2 (s t).2.2) (s t).2.1 (by ring)
  have m' : ∀ t, 0 < ((1 - (s t : ℝ)) • ((A t).1.1 : ℂ) + (s t : ℝ) • ((B t).1.1 : ℂ)).im := fun t =>
    convex_halfSpace_im_gt 0 (A t).1.1.coe_im_pos (B t).1.1.coe_im_pos (sub_nonneg.2 (s t).2.2) (s t).2.1 (by ring)
  refine ⟨⟨fun t => ⟨(⟨_, m' t⟩, fun _ => _), Ok_const_of_not_Lat_one (hC.2 _ (m t))⟩, ?_⟩, fun t => ⟨m t, ?_, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (Continuous.upperHalfPlaneMk ?_ _) ?_) _
    · fun_prop
    · fun_prop
  · intro e; apply unitTuple_ext
    · apply UpperHalfPlane.ext; simp [e]
    · simp [e]
  · intro e; apply unitTuple_ext
    · apply UpperHalfPlane.ext; simp [e]
    · simp [e]
  · intro e; apply unitTuple_ext
    · apply UpperHalfPlane.ext; simp [e]; ring
    · simp [e, ← add_smul]

theorem exists_isPathClassWithin {C : Set V} (hC : IsConvexRegion C) {z w : X Unit} (hz : z.1.2 () ∈ C) (hw : w.1.2 () ∈ C) :
    ∃ a, IsPathClassWithin C z w a := by
  obtain ⟨f, hf⟩ := exists_interpolation_within hC (fun _ => z) (fun _ => w) id continuous_const continuous_const
    continuous_id (fun _ => hz) (fun _ => hw)
  exact ⟨_, ⟨f, (hf 0).2.1 rfl, (hf 1).2.2.1 rfl⟩, fun s => (hf s).1, rfl⟩

theorem isPathClassWithin_unique {C : Set V} (hC : IsConvexRegion C) {z w : X Unit} {a b} (ha : IsPathClassWithin C z w a) (hb : IsPathClassWithin C z w b) :
    a = b := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  obtain ⟨f, hf⟩ := exists_interpolation_within hC (T := unitInterval × unitInterval) (fun t => p t.2) (fun t => q t.2) Prod.fst
    (by fun_prop) (by fun_prop) continuous_fst (fun _ => hp _) (fun _ => hq _)
  refine ucls_eq_of_homotopic ⟨⟨⟨f, fun t => (hf (0, t)).2.1 rfl, fun t => (hf (1, t)).2.2.1 rfl⟩, ?_⟩⟩
  intro t x hx
  refine (hf (t, x)).2.2.2 ?_
  rcases hx with rfl | rfl <;> simp

theorem IsPathClassWithin.mono {C D : Set V} (h : C ⊆ D) {z w a} (ha : IsPathClassWithin C z w a) : IsPathClassWithin D z w a := by
  obtain ⟨p, hp, e⟩ := ha
  exact ⟨p, fun s => h (hp s), e⟩

theorem IsPathClassWithin.symm {C : Set V} {z w a} (ha : IsPathClassWithin C z w a) : IsPathClassWithin C w z a⁻¹ := by
  obtain ⟨p, hp, rfl⟩ := ha
  exact ⟨p.symm, fun s => hp _, discretePathClass_symm_eq_inv p⟩

theorem IsPathClassWithin.trans {C : Set V} {z w u a b} (ha : IsPathClassWithin C z w a) (hb : IsPathClassWithin C w u b) :
    IsPathClassWithin C z u (b * a) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  refine ⟨p.trans q, fun t => ?_, ucls_path_trans p q⟩
  have : (p.trans q) t ∈ range p ∪ range q := Path.trans_range p q ▸ mem_range_self t
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hp s
  · exact hs ▸ hq s

theorem IsPathClassWithin.refl {C : Set V} {z : X Unit} (h : z.1.2 () ∈ C) : IsPathClassWithin C z z 1 :=
  ⟨Path.refl z, fun _ => h, discretePathClass_refl_eq_one₂ z⟩

theorem IsPathClassWithin.left {C : Set V} {z w a} (ha : IsPathClassWithin C z w a) : z.1.2 () ∈ C := by
  obtain ⟨p, hp, _⟩ := ha
  exact p.source ▸ hp 0

theorem IsPathClassWithin.right {C : Set V} {z w a} (ha : IsPathClassWithin C z w a) : w.1.2 () ∈ C := ha.symm.left

theorem IsPathClassWithin.map {C D : Set V} {z w a} (ha : IsPathClassWithin C z w a) (h : C(X Unit, X Unit))
    (hh : ∀ u, u.1.2 () ∈ C → (h u).1.2 () ∈ D) : IsPathClassWithin D (h z) (h w) (umap h a) := by
  obtain ⟨p, hp, rfl⟩ := ha
  refine ⟨p.map h.continuous, fun s => hh _ (hp s), ?_⟩
  unfold umap
  rw [PathGroupoidUniversalGroup.lift_apply_ucls]

def IntegerStrip (k : Fin 2) (m : ℤ) : Set V := {v | v k ∈ Ioo (m : ℝ) (m + 1)}

theorem intCast_notMem_Ioo_succ {m a : ℤ} (h : (a : ℝ) ∈ Ioo (m : ℝ) (m + 1)) : False := by
  have h1 : m < a := by exact_mod_cast h.1
  have h2 : a < m + 1 := by exact_mod_cast h.2
  omega

theorem isConvexRegion_integerStrip (k m) : IsConvexRegion (IntegerStrip k m) := by
  refine ⟨(convex_Ioo (m : ℝ) (m + 1)).linear_preimage (LinearMap.proj k : V →ₗ[ℝ] ℝ), fun v hv hl => ?_⟩
  obtain ⟨a, ha⟩ := hl k
  exact intCast_notMem_Ioo_succ (m := m) (by rw [← ha]; exact hv)

theorem mem_Ioo_floor_of_ne_intCast {x : ℝ} (h : ∀ a : ℤ, x ≠ a) : x ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) :=
  ⟨lt_of_le_of_ne (Int.floor_le x) (h _).symm, Int.lt_floor_add_one x⟩

theorem exists_mem_integerStrip (z : X Unit) : ∃ i : Fin 2 × ℤ, z.1.2 () ∈ IntegerStrip i.1 i.2 := by
  have := z.2.1 ()
  unfold Lat at this
  push Not at this
  obtain ⟨k, hk⟩ := this
  exact ⟨(k, _), mem_Ioo_floor_of_ne_intCast fun a => by simpa using hk a⟩

theorem rowMul_apply_eq (v : V) (g : SL(2, ℤ)) (k) : rm v g k = v 0 * g.1 0 k + v 1 * g.1 1 k := by
  simp [rm, vecMul, dotProduct, Fin.sum_univ_two]

theorem isDeckRelated_unit_iff {z w : X Unit} {g t} : IsDeckRelated z w g 1 t ↔ G2 g ∧ z.1.1 = g • w.1.1 ∧
    ∀ k, w.1.2 () k = z.1.2 () 0 * g.1 0 k + z.1.2 () 1 * g.1 1 k + 2 * t () k := by
  unfold IsDeckRelated
  simp [funext_iff, rowMul_apply_eq, Unique.forall_iff, -Fin.forall_fin_two]

theorem gammaTwo_of_isCongruentDeckData {n g t} (h : IsCongruentDeckData n g t) : G2 g := fun i j => (Dvd.intro _ rfl).trans (h.1 i j)

theorem exists_deckMap_of_isCongruentDeckData {n g t} (h : IsCongruentDeckData n g t) : ∃ f : C(X Unit, X Unit), ∀ z, IsDeckRelated z (f z) g 1 t := by
  have d : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  have d' : (g.1 0 0 : ℝ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast d
  have ok : ∀ z : X Unit, IsAdmissibleTuple (fun _ : Unit => fun k =>
      z.1.2 () 0 * g.1 0 k + z.1.2 () 1 * g.1 1 k + 2 * t () k) := fun z => by
    refine ⟨fun _ hl => z.2.1 () ?_, fun _ _ e => (e rfl).elim⟩
    obtain ⟨a, ha⟩ := hl 0
    obtain ⟨b, hb⟩ := hl 1
    push_cast at ha hb
    refine Fin.forall_fin_two.2 ⟨⟨(a - 2 * t () 0) * g.1 1 1 - (b - 2 * t () 1) * g.1 1 0, ?_⟩,
      ⟨(b - 2 * t () 1) * g.1 0 0 - (a - 2 * t () 0) * g.1 0 1, ?_⟩⟩ <;> push_cast
    · linear_combination g.1 1 1 * ha - g.1 1 0 * hb - z.1.2 () 0 * d'
    · linear_combination g.1 0 0 * hb - g.1 0 1 * ha - z.1.2 () 1 * d'
  have c : Continuous fun τ : ℍ => g⁻¹ • τ :=
    continuous_const_smul (SpecialLinearGroup.mapGL ℝ g⁻¹)
  refine ⟨⟨fun z => ⟨(g⁻¹ • z.1.1, _), ok z⟩, ?_⟩, fun z => isDeckRelated_unit_iff.2 ⟨gammaTwo_of_isCongruentDeckData h, ?_, fun k => rfl⟩⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (c.comp (by fun_prop)) ?_) _
    fun_prop
  · exact (smul_inv_smul g _).symm

theorem isDeckRelated_unit_unique {z w w' : X Unit} {g t} (h : IsDeckRelated z w g 1 t) (h' : IsDeckRelated z w' g 1 t) : w = w' :=
  Subtype.ext (Prod.ext (MulAction.injective g (h.2.1.symm.trans h'.2.1))
    (funext fun i => (h.2.2 i).trans (h'.2.2 i).symm))

def RW_D (n : ℕ) (z w : X Unit) : Prop := ∃ g t, IsCongruentDeckData n g t ∧ IsDeckRelated z w g 1 t

theorem RW_D.refl (n z) : RW_D n z z := by
  have : IsCongruentDeckData n 1 0 := ⟨fun i j => by simp, fun k => by simp⟩
  refine ⟨1, 0, this, isDeckRelated_unit_iff.2 ⟨gammaTwo_of_isCongruentDeckData this, (one_smul _ _).symm, ?_⟩⟩
  simp

theorem RW_D.trans {n z w u} (a : RW_D n z w) (b : RW_D n w u) : RW_D n z u := by
  obtain ⟨g, t, c, d⟩ := a
  obtain ⟨g', t', c', d'⟩ := b
  rw [isDeckRelated_unit_iff] at d d'
  have : IsCongruentDeckData n (g * g') fun _ k => t () 0 * g'.1 0 k + t () 1 * g'.1 1 k + t' () k := by
    refine ⟨fun i j => ?_, fun k => (((c.2 0).mul_right _).add ((c.2 1).mul_right _)).add (c'.2 k)⟩
    have e : (g * g').1 - 1 = (g.1 - 1) * g'.1 + (g'.1 - 1) := by
      rw [sub_mul, one_mul, sub_add_sub_cancel]; rfl
    have e' := congrFun (congrFun e i) j
    rw [Matrix.sub_apply] at e'
    rw [e', Matrix.add_apply, mul_apply, Fin.sum_univ_two]
    exact (((c.1 i 0).mul_right _).add ((c.1 i 1).mul_right _)).add (c'.1 i j)
  refine ⟨_, _, this, isDeckRelated_unit_iff.2 ⟨gammaTwo_of_isCongruentDeckData this, by rw [mul_smul, ← d'.2.1, d.2.1], fun k => ?_⟩⟩
  rw [d'.2.2, d.2.2 0, d.2.2 1]
  rw [show (g * g').1 = g.1 * g'.1 from rfl, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  ring

theorem exists_congruent_shear (n : ℕ) (k l : Fin 2) (hkl : k ≠ l) (c e : ℤ) : ∃ g t, IsCongruentDeckData n g t ∧ ∀ z w : X Unit, IsDeckRelated z w g 1 t →
    w.1.2 () k = z.1.2 () k ∧ w.1.2 () l = z.1.2 () l + 2 * n * (c * z.1.2 () k + e) := by
  fin_cases k <;> fin_cases l
  · exact (hkl rfl).elim
  · refine ⟨⟨!![1, 2 * n * c; 0, 1], by simp [det_fin_two]⟩, fun _ => ![0, n * e], ⟨?_, ?_⟩, fun z w h => ?_⟩
    · simp [Fin.forall_fin_two]
    · simp [Fin.forall_fin_two]
    · have := (isDeckRelated_unit_iff.1 h).2.2
      simp [this]; ring
  · refine ⟨⟨!![1, 0; 2 * n * c, 1], by simp [det_fin_two]⟩, fun _ => ![n * e, 0], ⟨?_, ?_⟩, fun z w h => ?_⟩
    · simp [Fin.forall_fin_two]
    · simp [Fin.forall_fin_two]
    · have := (isDeckRelated_unit_iff.1 h).2.2
      simp [this]; ring
  · exact (hkl rfl).elim

section
variable {H : Type} [Group H] (Φ : PathGroupoidUniversalGroup (X Unit) →* H) (n : ℕ)

def IsAdmissibleIteratedPath (z w : X Unit) (a : PathGroupoidUniversalGroup (X Unit)) : Prop :=
  ∃ y b, RW_D n w y ∧ IsPathClassWithin {z.1.2 ()} z y b ∧ Φ a = Φ b

def RW_Inv : Prop :=
  ∀ (h : C(X Unit, X Unit)) g t, IsCongruentDeckData n g t → (∀ z, IsDeckRelated z (h z) g 1 t) → Φ.comp (umap h) = Φ

variable {Φ n}

theorem IsAdmissibleIteratedPath.trans (hΦ : RW_Inv Φ n) {z w u a b} (ha : IsAdmissibleIteratedPath Φ n z w a) (hb : IsAdmissibleIteratedPath Φ n w u b) :
    IsAdmissibleIteratedPath Φ n z u (b * a) := by
  obtain ⟨y, a', ⟨g, t, c, d⟩, i, e⟩ := ha
  obtain ⟨y', b', d', i', e'⟩ := hb
  obtain ⟨h, hh⟩ := exists_deckMap_of_isCongruentDeckData c
  obtain rfl := isDeckRelated_unit_unique d (hh w)
  refine ⟨h y', _, d'.trans ⟨g, t, c, hh y'⟩, i.trans (i'.map h fun v hv => ?_), ?_⟩
  · have h1 : (h w).1.2 () = z.1.2 () := i.right
    have h2 : v.1.2 () = w.1.2 () := hv
    rw [mem_singleton_iff, ← h1, (hh v).2.2, (hh w).2.2, h2]
  · rw [map_mul, map_mul, e, e']
    exact congrArg (· * Φ a') (DFunLike.congr_fun (hΦ h g t c hh) b').symm

theorem RW_line (hΦ : RW_Inv Φ n) {k l : Fin 2} (hkl : k ≠ l) {m : ℤ} {z w a} (c e : ℤ)
    (ha : IsPathClassWithin (IntegerStrip k m) z w a) (h1 : z.1.2 () k = w.1.2 () k)
    (h2 : z.1.2 () l = w.1.2 () l + Nat.card H * (2 * n * (c * w.1.2 () k + e))) : IsAdmissibleIteratedPath Φ n z w a := by
  obtain ⟨g, t, cg, hs⟩ := exists_congruent_shear n k l hkl c e
  obtain ⟨h, hh⟩ := exists_deckMap_of_isCongruentDeckData cg
  have hS : ∀ u, u.1.2 () ∈ IntegerStrip k m → (h u).1.2 () ∈ IntegerStrip k m := fun u hu => by
    unfold IntegerStrip; rw [mem_ofPred, (hs _ _ (hh u)).1]; exact hu
  obtain ⟨p, hp⟩ := exists_isPathClassWithin (isConvexRegion_integerStrip k m) ha.right (hS _ ha.right)
  have it : ∀ j : ℕ, ∃ y b, RW_D n w y ∧ IsPathClassWithin (IntegerStrip k m) w y b ∧ Φ b = Φ p ^ j ∧ y.1.2 () k = w.1.2 () k ∧
      y.1.2 () l = w.1.2 () l + j * (2 * n * (c * w.1.2 () k + e)) := by
    intro j
    induction j with
    | zero => exact ⟨w, 1, .refl _ _, .refl ha.right, by simp, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, b, d, i, e1, e2, e3⟩ := ih
      refine ⟨h y, _, d.trans ⟨g, t, cg, hh y⟩, hp.trans (i.map h hS), ?_, (hs _ _ (hh y)).1.trans e2, ?_⟩
      · rw [map_mul, pow_succ, ← e1]
        exact congrArg (· * Φ p) (DFunLike.congr_fun (hΦ h g t cg hh) b)
      · rw [(hs _ _ (hh y)).2, e2, e3]; push_cast; ring
  obtain ⟨y, b, d, i, e1, e2, e3⟩ := it (Nat.card H)
  rw [pow_card_eq_one'] at e1
  have hy : y.1.2 () = z.1.2 () := by
    funext j
    have : j = k ∨ j = l := by omega
    rcases this with rfl | rfl
    · rw [e2, h1]
    · rw [e3, h2]
  obtain ⟨b', hb'⟩ := exists_isPathClassWithin (C := {z.1.2 ()})
    ⟨convex_singleton _, fun v hv => (mem_singleton_iff.1 hv).symm ▸ z.2.1 ()⟩ (z := z) (w := y) rfl hy
  refine ⟨y, b', d, hb', ?_⟩
  rw [isPathClassWithin_unique (isConvexRegion_integerStrip k m) (hb'.mono (singleton_subset_iff.2 ha.left)) (ha.trans i), map_mul, e1, one_mul]

def IsGridVertex (N q : ℕ) (A : Fin 2 → ℤ) (v : V) : Prop :=
  ∀ k, (∀ a : ℤ, v k ≠ a) ∧ ∃ j : ℤ, v k = (A k + N * j) / q

theorem RW_line' (hΦ : RW_Inv Φ n) {q : ℕ} (hq : q.Prime) {A} {k l : Fin 2} (hkl : k ≠ l) {m : ℤ} {z w a}
    (ha : IsPathClassWithin (IntegerStrip k m) z w a) (h1 : z.1.2 () k = w.1.2 () k)
    (hz : IsGridVertex (2 * n * Nat.card H) q A (z.1.2 ())) (hw : IsGridVertex (2 * n * Nat.card H) q A (w.1.2 ())) :
    IsAdmissibleIteratedPath Φ n z w a := by
  obtain ⟨ni, j, hj⟩ := hw k
  obtain ⟨-, i, hi⟩ := hz l
  obtain ⟨-, i', hi'⟩ := hw l
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have nd : ¬ (q : ℤ) ∣ A k + (2 * n * Nat.card H : ℕ) * j := by
    rintro ⟨s, hs⟩
    refine ni s ?_
    rw [hj, div_eq_iff q0, mul_comm (s : ℝ)]
    exact_mod_cast hs
  obtain ⟨e, c, hc⟩ := ((Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd).2 nd
  have hc' : (e : ℝ) * q + c * (A k + (2 * n * Nat.card H : ℕ) * j) = 1 := by exact_mod_cast hc
  refine RW_line hΦ hkl (c * (i - i')) (e * (i - i')) ha h1 ?_
  rw [hi, hi', hj]
  field_simp
  push_cast at hc' ⊢
  linear_combination (-(2 * (n : ℝ) * Nat.card H * (i - i'))) * hc'

theorem IsGridVertex.nl {N q A v} (h : IsGridVertex N q A v) : ¬ Lat 1 v := fun hl =>
  let ⟨_, ha⟩ := hl 0
  (h 0).1 _ ha

theorem isConvexRegion_integerStrip_inter (k m l m') : IsConvexRegion (IntegerStrip k m ∩ IntegerStrip l m') :=
  ⟨(isConvexRegion_integerStrip k m).1.inter (isConvexRegion_integerStrip l m').1, fun v hv => (isConvexRegion_integerStrip k m).2 v hv.1⟩

theorem RW_strip (hΦ : RW_Inv Φ n) {q : ℕ} (hq : q.Prime) {A} {k : Fin 2} {m : ℤ} {z w a}
    (ha : IsPathClassWithin (IntegerStrip k m) z w a)
    (hz : IsGridVertex (2 * n * Nat.card H) q A (z.1.2 ())) (hw : IsGridVertex (2 * n * Nat.card H) q A (w.1.2 ())) :
    IsAdmissibleIteratedPath Φ n z w a := by
  obtain ⟨l, hl⟩ := exists_ne k
  have hu : IsGridVertex (2 * n * Nat.card H) q A (Function.update (w.1.2 ()) k (z.1.2 () k)) := fun j => by
    by_cases e : j = k
    · subst e; rw [Function.update_self]; exact hz j
    · rw [Function.update_of_ne e]; exact hw j
  let u : X Unit := ⟨(z.1.1, fun _ => _), Ok_const_of_not_Lat_one hu.nl⟩
  have u1 : u.1.2 () k = z.1.2 () k := Function.update_self ..
  have u2 : u.1.2 () l = w.1.2 () l := Function.update_of_ne hl ..
  have u3 : u.1.2 () ∈ IntegerStrip k m := by
    unfold IntegerStrip; rw [mem_ofPred, u1]; exact ha.left
  have w4 : w.1.2 () ∈ IntegerStrip l ⌊w.1.2 () l⌋ := mem_Ioo_floor_of_ne_intCast (hw l).1
  have u4 : u.1.2 () ∈ IntegerStrip l ⌊w.1.2 () l⌋ := by
    unfold IntegerStrip; rw [mem_ofPred, u2]; exact w4
  obtain ⟨b, hb⟩ := exists_isPathClassWithin (isConvexRegion_integerStrip k m) ha.left u3
  obtain ⟨c, hc⟩ := exists_isPathClassWithin (isConvexRegion_integerStrip_inter _ _ _ _) ⟨u3, u4⟩ ⟨ha.right, w4⟩
  rw [isPathClassWithin_unique (isConvexRegion_integerStrip k m) ha (hb.trans (hc.mono inter_subset_left))]
  exact (RW_line' hΦ hq hl.symm hb u1.symm hz hu).trans hΦ
    (RW_line' hΦ hq hl (hc.mono inter_subset_right) u2 hu hw)
end

theorem exists_isGridVertex_mem_integerStrip {N q : ℕ} (h0 : 0 < N) (h1 : N < q) (A) (z : X Unit) :
    ∃ u : X Unit, IsGridVertex N q A (u.1.2 ()) ∧ ∀ k m, z.1.2 () ∈ IntegerStrip k m → u.1.2 () ∈ IntegerStrip k m := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast h0
  have N1 : (N : ℝ) < q := by exact_mod_cast h1
  have k : ∀ (a m : ℤ), ∃ j : ℤ, ((a : ℝ) + N * j) / q ∈ Ioo (m : ℝ) (m + 1) := fun a m => by
    refine ⟨⌊((m : ℝ) * q - a) / N⌋ + 1, ?_⟩
    have a1 := Int.floor_le (((m : ℝ) * q - a) / N)
    have a2 := Int.lt_floor_add_one (((m : ℝ) * q - a) / N)
    rw [le_div_iff₀ N0] at a1
    rw [div_lt_iff₀ N0] at a2
    rw [mem_Ioo, lt_div_iff₀ (N0.trans N1), div_lt_iff₀ (N0.trans N1)]
    push_cast
    constructor <;> nlinarith
  choose j hj using k
  have hu : IsGridVertex N q A fun k => ((A k : ℝ) + N * j (A k) ⌊z.1.2 () k⌋) / q := fun k =>
    ⟨fun a e => intCast_notMem_Ioo_succ (m := ⌊z.1.2 () k⌋) (a := a) (by rw [← e]; exact hj _ _), _, rfl⟩
  refine ⟨⟨(z.1.1, fun _ => _), Ok_const_of_not_Lat_one hu.nl⟩, hu, fun k m hm => ?_⟩
  obtain rfl : ⌊z.1.2 () k⌋ = m := Int.floor_eq_iff.2 ⟨hm.1.le, hm.2⟩
  exact hj _ _

theorem rw : IteratedPathPower := by
  intro H _ _ Φ n q x hn hΦ hq hlt hx r
  choose A hA hA' using hx
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have vx : IsGridVertex (2 * n * Nat.card H) q A (x.1.2 ()) := fun k =>
    ⟨fun a e => hA k ⟨a, by
      rw [hA', div_eq_iff q0, mul_comm] at e
      exact_mod_cast e⟩, 0, by simp [hA']⟩
  have pos : 0 < 2 * n * Nat.card H := Nat.mul_pos (by omega) Nat.card_pos
  have key := discretePathClass_induction_cover (fun i : Fin 2 × ℤ => {z : X Unit | z.1.2 () ∈ IntegerStrip i.1 i.2})
    (fun i => isOpen_Ioo.preimage (f := fun z : X Unit => z.1.2 () i.1) (by fun_prop)) exists_mem_integerStrip
    (fun z a => ∃ k m u c, IsGridVertex (2 * n * Nat.card H) q A (u.1.2 ()) ∧ IsPathClassWithin (IntegerStrip k m) z u c ∧
      IsAdmissibleIteratedPath Φ n x u (c * a)) ?_ r ?_
  · obtain ⟨k, m, u, c, hu, hc, hg⟩ := key
    have := hg.trans hΦ (RW_strip hΦ hq hc.symm hu vx)
    rw [inv_mul_cancel_left] at this
    obtain ⟨y, b, ⟨g, t, c, d⟩, ⟨p, hp, rfl⟩, e⟩ := this
    exact ⟨y, p, g, t, c, d, fun a => funext fun _ => hp a, e⟩
  · rintro ⟨l, m'⟩ z w p a hp ⟨k, m, u, c, hu, hc, hg⟩
    have ip : IsPathClassWithin (IntegerStrip l m') z w (discretePathClass p) := ⟨p, hp, rfl⟩
    obtain ⟨u', hu', hs⟩ := exists_isGridVertex_mem_integerStrip pos hlt A z
    obtain ⟨c', hc'⟩ := exists_isPathClassWithin (isConvexRegion_integerStrip_inter k m l m') ⟨hc.left, ip.left⟩ ⟨hs _ _ hc.left, hs _ _ ip.left⟩
    refine ⟨l, m', u', _, hu', ip.symm.trans (hc'.mono inter_subset_right), ?_⟩
    have := hg.trans hΦ (RW_strip hΦ hq (hc.symm.trans (hc'.mono inter_subset_left)) hu hu')
    simpa [mul_assoc] using this
  · obtain ⟨i, hi⟩ := exists_mem_integerStrip x
    exact ⟨i.1, i.2, x, 1, vx, .refl hi, x, 1, .refl _ _, .refl rfl, by simp⟩
end PadicSections.GrothendieckTeichmullerTheory.R
