import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FirstKind
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.ZariskiLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {K W : IntermediateField Qbar F} {t e e' : Set F}
  {s f g : F} {z : Point F} {d : ℕ}

structure IsSmoothLevel (W : IntermediateField Qbar F) (t : Set F) : Prop where
  fg : W.FG
  isLinearSystem : IsLinearSystem W t
  isAlgebraic : ∀ s ∈ t, Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ((· / s) '' t)) F
  smooth : ∀ s ∈ t, Algebra.Smooth Qbar (chart W t s)

namespace FirstKind

omit [Algebra Qbar F] in
theorem exists_generator {V : ValuationSubring F} {ι : Type} [Finite ι] (he : e.Nonempty) {y : ι → F}
    (hy : ∀ i, y i ∈ Submodule.span V e) : ∃ s ∈ e, ∀ i, ∃ h ∈ V, y i = h * s := by
  have (f : F) (hf : f ∈ Submodule.span V e) : ∃ s ∈ e, V.valuation f ≤ V.valuation s := by
    induction hf using Submodule.span_induction with
    | mem s hs => exact ⟨s, hs, le_rfl⟩
    | zero => exact he.imp fun s hs => ⟨hs, by simp⟩
    | add f g _ _ hf hg =>
      rcases V.valuation.map_add' f g with h | h
      exacts [hf.imp fun _ => .imp_right h.trans, hg.imp fun _ => .imp_right h.trans]
    | smul a f _ hf => exact hf.imp fun _ => .imp_right ((V.valuation_le_iff _ _).2 ⟨a, rfl⟩).trans
  choose s hs hle using fun i => this _ (hy i)
  rcases isEmpty_or_nonempty ι with _ | _
  · exact he.imp fun s hs => ⟨hs, isEmptyElim⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => V.valuation (s i)
  refine ⟨_, hs j, fun i => ?_⟩
  obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).1 ((hle i).trans (hj i))
  exact ⟨a, a.2, ha.symm⟩

omit [Algebra Qbar F] in
theorem mul_mem_submodule {V : ValuationSubring F} {M : Submodule V F} (hg : g ∈ V) (hf : f ∈ M) : g * f ∈ M :=
  M.smul_mem ⟨g, hg⟩ hf

theorem mem_of_mem_span {M : Submodule z.ring F} (h : e ⊆ M) (hf : f ∈ Submodule.span Qbar e) : f ∈ M :=
  Submodule.span_induction h M.zero_mem (fun _ _ _ _ => M.add_mem)
    (fun c f _ hf => Algebra.smul_def c f ▸ mul_mem_submodule (z.algebraMap_mem c) hf) hf

theorem mem_span_of_mem_sections (z : Point F) (hf : f ∈ sections K e) : f ∈ Submodule.span z.ring e := by
  refine mem_of_mem_span (fun f hf => ?_) hf
  obtain ⟨s, hs, h, hh, rfl⟩ := hf.2 z
  exact mul_mem_submodule hh (Submodule.subset_span hs)

def jacobians (C : Coordinates F d) (z : Point F) : Set F := C.jacobian '' {y | ∀ i, y i ∈ z.ring}

theorem mem_span_jacobians (C : Coordinates F d) (he : e.Nonempty) :
    f ∈ Submodule.span z.ring (e * jacobians C z) ↔
      ∃ s ∈ e, ∃ y : Fin d → F, (∀ i, y i ∈ z.ring) ∧ ∃ h ∈ z.ring, f = h * s * C.jacobian y := by
  simp only [mul_assoc]
  refine ⟨fun hf => ?_, fun ⟨s, hs, y, hy, h, hh, hf⟩ =>
    hf ▸ mul_mem_submodule hh (Submodule.subset_span (Set.mul_mem_mul hs ⟨y, hy, rfl⟩))⟩
  obtain ⟨_, ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩, h⟩ := exists_generator
    (he.mul (t := jacobians C z) ⟨_, 0, fun _ => zero_mem _, rfl⟩) fun _ : Unit => hf
  exact ⟨s, hs, y, hy, h ()⟩

theorem mem_topForms_iff_span (C : Coordinates F d) :
    f ∈ C.topForms e ↔ ∀ z : Point F, f ∈ Submodule.span z.ring (e * jacobians C z) := by
  rcases e.eq_empty_or_nonempty with rfl | he
  · simp [Coordinates.topForms]
  exact ⟨fun h z => mem_of_mem_span (fun f hf => by exact (mem_span_jacobians C he).2 (hf z)) h,
    fun h => Submodule.subset_span fun z => (mem_span_jacobians C he).1 (h z)⟩

def wronskian (C : Coordinates F d) (y : Fin (d + 1) → F) : F :=
  (Matrix.of (Fin.cons y fun i k => C.D i (y k))).det

theorem wronskian_mul (C : Coordinates F d) (y : Fin (d + 1) → F) (s : F) :
    wronskian C (fun k => y k * s) = s ^ (d + 1) * wronskian C y := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact (Matrix.det_eq_zero_of_row_eq_zero 0 (by simp)).trans (by simp)
  rw [wronskian, Matrix.det_eq_of_forall_row_eq_smul_add_const
    (B := s • Matrix.of (Fin.cons y fun i k => C.D i (y k))) (Fin.cons 0 fun i => C.D i s / s) 0 rfl,
    Matrix.det_smul, Fintype.card_fin, wronskian]
  refine Fin.cases (by simp [mul_comm]) fun i k => ?_
  simp
  field_simp
  ring

theorem derivation_mem_of_mul {A : Subalgebra Qbar F} (E : Derivation Qbar F F) (h₀ : g ≠ 0) (hg : g⁻¹ ∈ A)
    (hf : f ∈ A) (h : E g ∈ A) (h' : E (g * f) ∈ A) : E f ∈ A := by
  simpa [h₀] using mul_mem hg (sub_mem h' (mul_mem hf h))

theorem exists_principal (ht : IsLinearSystem W t) (hW : W.FG) (hs : s ∈ t) (hg : g ∈ chart W t s) (h₀ : g ≠ 0) :
    ∃ A : Subalgebra Qbar F, A.FG ∧ (∀ f, f ∈ A ↔ ∃ n, g ^ n * f ∈ chart W t s) ∧
      ∀ f ∈ W, IsIntegral A f → f ∈ A := by
  have hfin := (ht.finite.image (· / s)).insert g⁻¹
  have hgW : g ∈ W := hg.1
  obtain ⟨A, hA, hmem⟩ : ∃ A : Subalgebra Qbar F, A.FG ∧ ∀ f, f ∈ A ↔ f ∈ W ∧
      ∀ z : Point F, insert g⁻¹ ((· / s) '' t) ⊆ z.ring → f ∈ z.ring :=
    ⟨_, integralClosure_fg (Subalgebra.fg_def.2 ⟨_, hfin, rfl⟩) hW (Algebra.adjoin_le (Set.insert_subset
      (W.inv_mem hgW) (Set.image_subset_iff.2 fun _ h => (div_mem_chart ht hs h).1))),
      fun f => and_congr_right' (Point.isIntegral_iff hfin)⟩
  simp only [Set.insert_subset_iff, Set.image_subset_iff] at hmem
  refine ⟨A, hA, fun f => (hmem f).trans ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩, fun f hf hi =>
    (hmem f).2 ⟨hf, fun z hz => z.mem_of_isIntegral (fun a ha => ((hmem a).1 ha).2 z hz) hi⟩⟩
  · exact (eventually_pow_mul_mem_chart ht.finite hs hg h.1 fun z hz hg => h.2 z ⟨z.inv_mem hg, hz.2⟩).exists
  · rw [show f = g⁻¹ ^ n * (g ^ n * f) by simp [h₀]]
    exact ⟨W.mul_mem (pow_mem (W.inv_mem hgW) n) hn.1,
      fun z hz => mul_mem (pow_mem hz.1 n) (Point.InChart.chart_le ⟨hs, hz.2⟩ hn)⟩

theorem mem_stalk_of_pow_mul (hs : z.InChart t s) (hg : g ∈ chart W t s) (h₀ : z g ≠ 0)
    (h : ∃ n, g ^ n * f ∈ chart W t s) : f ∈ z.stalk W t :=
  h.elim fun n hn => ⟨s, hs, _, pow_mem hg n, by simp [h₀], hn⟩

theorem derivation_mem_stalk (hs : z.InChart t s) (ht : IsLinearSystem W t) (E : Derivation Qbar F F)
    (h : ∀ f ∈ chart W t s, E f ∈ z.stalk W t) (hf : f ∈ z.stalk W t) : E f ∈ z.stalk W t := by
  obtain ⟨b, hb, h₀, hbf⟩ := (hs.mem_stalk_iff ht).1 hf
  exact derivation_mem_of_mul (A := z.localRing ht) E (z.ne_zero_of_value_ne_zero h₀)
    (Point.inv_mem_stalk (hs.mem_stalk hb) h₀) hf (h b hb) (h _ hbf)

theorem eventually_mem_ring {w y : Fin d → F} (hw : ∀ i, w i ≠ 0)
    (hy : ∀ i, IsIntegral (Algebra.adjoin Qbar (Set.range w)) (y i)) :
    ∀ᶠ n in Filter.atTop, ∀ z : Point F, (∀ i, w i ^ (n + 2) + y i ∈ z.ring) → ∀ i, w i ∈ z.ring := by
  have ht : IsLinearSystem ⊤ (insert 1 (Set.range w)) :=
    ⟨Set.toFinite _, by simp, by simpa using hw, fun _ _ => trivial⟩
  have (i : Fin d) := eventually_mul_pow_mem_sections ht (Set.mem_insert _ _) (f := y i)
    ((mem_chart_iff ht.finite (Set.mem_insert _ _)).2 ⟨trivial, fun z hz =>
      (Point.isIntegral_iff (Set.finite_range w)).1 (hy i) z fun a ha => by simpa using hz.2 a (.inr ha)⟩)
  filter_upwards [Filter.eventually_all.2 this] with n hn z hz i
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  suffices s ∈ z.ring by simpa [ht.ne_zero hs.1] using mul_mem (hs.2 _ (.inr ⟨i, rfl⟩)) this
  obtain rfl | ⟨j, rfl⟩ := hs.1
  · exact one_mem _
  have hinv := hs.2 1 (.inl rfl)
  convert mul_mem hinv (sub_mem (mul_mem (hz j) (pow_mem hinv n)) ((hs.pow n).div_mem (hn j))) using 1
  have := hw j
  simp only [div_pow, one_pow]
  field_simp
  ring

end FirstKind

open FirstKind

namespace Coordinates
variable (C C' : Coordinates F d)

theorem mem_topForms (he : e.Nonempty) : f ∈ C.topForms e ↔ ∀ z : Point F, ∃ s ∈ e, ∃ y : Fin d → F,
    (∀ i, y i ∈ z.ring) ∧ ∃ h ∈ z.ring, f = h * s * C.jacobian y := by
  simp only [mem_topForms_iff_span, mem_span_jacobians C he]

theorem mul_jacobian_mem_topForms : f * C.jacobian C'.x ∈ C.topForms e ↔ f ∈ C'.topForms e := by
  rcases e.eq_empty_or_nonempty with rfl | he
  · simp [topForms, C.jacobian_ne_zero C']
  have (a : F) (y) : f * C.jacobian C'.x = a * C.jacobian y ↔ f = a * C'.jacobian y := by
    rw [C.jacobian_eq_mul C' y, ← mul_assoc, mul_right_comm, mul_left_inj' (C.jacobian_ne_zero C')]
  simp only [mem_topForms _ he, this]

theorem topForms_le (h : e ⊆ sections K e') : C.topForms e ≤ C.topForms e' := by
  intro f
  simp only [mem_topForms_iff_span, ← Submodule.span_mul_span]
  exact fun hf z => mul_le_mul' (Submodule.span_le.2 fun s hs => mem_span_of_mem_sections z (h hs)) le_rfl (hf z)

theorem mul_mem_topForms (hf : f ∈ C.topForms e) (hg : g ∈ sections K e') :
    f * g ∈ C.topForms (e * e') := by
  rw [mem_topForms_iff_span] at hf ⊢
  intro z
  rw [mul_right_comm, ← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul (hf z) (mem_span_of_mem_sections z hg)

theorem sections_le_topForms {u : Set F} (h : u ⊆ C.topForms e) : sections K u ≤ C.topForms e :=
  fun _ hf => (mem_topForms_iff_span C).2 fun z =>
    Submodule.span_le.2 (fun _ hs => (mem_topForms_iff_span C).1 (h hs) z) (mem_span_of_mem_sections z hf)

theorem map_mem_topForms (σ : F ≃+* F) (hσ : ∀ i, σ (C.x i) = C.x i) (he : ∀ s ∈ e, σ s = s)
    (hf : f ∈ C.topForms e) : σ f ∈ C.topForms e := by
  rcases e.eq_empty_or_nonempty with rfl | hne
  · simpa [topForms] using hf
  rw [C.mem_topForms hne] at hf ⊢
  intro z
  obtain ⟨s, hs, y, hy, h, hh, rfl⟩ := hf (z.map σ.symm)
  refine ⟨s, hs, σ ∘ y, hy, σ h, hh, ?_⟩
  rw [map_mul, map_mul, he s hs, jacobian, σ.map_det]
  exact congrArg (_ * Matrix.det ·) (Matrix.ext fun i j => C.map_D σ hσ i _)

theorem wronskian_mem_topForms (hs : s ∈ sections K t) {y : Fin d → F} (hy : ∀ i, y i ∈ sections K t) :
    s ^ (d + 1) * C.jacobian (fun i => y i / s) ∈ C.topForms (t ^ (d + 1)) := by
  rcases eq_or_ne s 0 with rfl | h₀
  · simp
  have ht : t.Nonempty := Set.nonempty_iff_ne_empty.2 (by rintro rfl; simp [sections, h₀] at hs)
  have : C.jacobian (fun i => y i / s) = wronskian C (Fin.cons 1 fun i => y i / s) := by
    simp [wronskian, Matrix.det_succ_column_zero, Fin.sum_univ_succ, jacobian, Matrix.submatrix]
  rw [this, ← wronskian_mul, mem_topForms_iff_span]
  intro z
  obtain ⟨s', hs', h⟩ := exists_generator (y := fun k => (Fin.cons 1 fun i => y i / s : Fin (d + 1) → F) k * s) ht
    fun k => mem_span_of_mem_sections (K := K) z (by cases k using Fin.cases <;> simp [h₀, hs, hy])
  choose a ha h using h
  rw [funext h, wronskian_mul, ← Submodule.span_mul_span, wronskian, Matrix.det_succ_row_zero]
  exact Submodule.mul_mem_mul (Submodule.subset_span (Set.pow_mem_pow hs')) (sum_mem fun k _ =>
    mul_mem_submodule (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ha k))
      (Submodule.subset_span ⟨a ∘ k.succAbove, fun _ => ha _, rfl⟩))

structure IsEtaleAt (K : IntermediateField Qbar F) (t : Set F) (z : Point F) : Prop where
  x_mem : ∀ i, C.x i ∈ z.stalk K t
  D_mem : ∀ i, ∀ f ∈ z.stalk K t, C.D i f ∈ z.stalk K t

namespace IsEtaleAt
variable {C C'}

theorem jacobian_mem (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t) {y : Fin d → F}
    (hy : ∀ i, y i ∈ z.stalk K t) : C.jacobian y ∈ z.stalk K t :=
  C.jacobian_mem_of_forall (A := z.localRing ht) fun i j => h.D_mem i _ (hy j)

theorem isEtaleAt_iff (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t) (hx : ∀ i, C'.x i ∈ z.stalk K t) :
    C'.IsEtaleAt K t z ↔ z (C.jacobian C'.x) ≠ 0 := by
  have hJ := h.jacobian_mem ht hx
  refine ⟨fun h' => left_ne_zero_of_mul_eq_one (b := z (C'.jacobian C.x)) ?_, fun h₀ => ⟨hx, fun i f hf => ?_⟩⟩
  · rw [← z.value_mul (Point.mem_ring_of_mem_stalk hJ) (Point.mem_ring_of_mem_stalk (h'.jacobian_mem ht h.x_mem)),
      ← jacobian_eq_mul, jacobian_x, z.value_one]
  · rw [← inv_mul_cancel_left₀ (C.jacobian_ne_zero C') (C'.D i f), ← jacobian_update]
    exact (z.localRing ht).mul_mem (Point.inv_mem_stalk hJ h₀)
      (h.jacobian_mem ht fun j => by by_cases hj : j = i <;> simp [hj, hf, hx])

theorem of_le (h : C.IsEtaleAt K t z) (ht : IsLinearSystem W t) (hW : W ≤ K) (hx : ∀ i, C.x i ∈ W) :
    C.IsEtaleAt W t z :=
  ⟨fun i => Point.mem_stalk_of_mem ht (h.x_mem i) (hx i), fun i f hf => Point.mem_stalk_of_mem ht
    (h.D_mem i f (Point.stalk_mono hW hf)) (C.D_mem hx i (Point.mem_of_mem_stalk hf))⟩

theorem exists_principalOpen (h : C.IsEtaleAt W t z) (ht : IsLinearSystem W t) (hW : W.FG) (hs : z.InChart t s)
    {u : Set F} (hu : u.Finite) (hz : u ⊆ z.stalk W t) :
    ∃ b ∈ chart W t s, z b ≠ 0 ∧ ∃ A : Subalgebra Qbar F, A.FG ∧ (∀ f, f ∈ A ↔ ∃ n, b ^ n * f ∈ chart W t s) ∧
      (∀ f ∈ W, IsIntegral A f → f ∈ A) ∧ u ⊆ A ∧ (∀ i, C.x i ∈ A) ∧ ∀ i, ∀ f ∈ A, C.D i f ∈ A := by
  obtain ⟨S, hS⟩ := chart_fg ht hs.1 hW
  obtain ⟨b, hb, h₀, hden⟩ := hs.exists_denominator ht (u := u ∪ ⋃ i, insert (C.x i) (C.D i '' S))
    (hu.union (Set.toFinite _)) (Set.union_subset hz (Set.iUnion_subset fun i => Set.insert_subset (h.x_mem i)
      (Set.image_subset_iff.2 fun f hf => h.D_mem i f (hs.mem_stalk (hS.le (Algebra.subset_adjoin hf))))))
  have hb₀ := z.ne_zero_of_value_ne_zero h₀
  obtain ⟨A, hA, hmem, hnormal⟩ := exists_principal ht hW hs.1 hb hb₀
  have hle : chart W t s ≤ A := fun f hf => (hmem f).2 ⟨0, by simpa⟩
  have hsub : u ∪ ⋃ i, insert (C.x i) (C.D i '' S) ⊆ A := fun f hf => (hmem f).2 ⟨1, by simpa using hden f hf⟩
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff, Set.insert_subset_iff, Set.image_subset_iff] at hsub
  refine ⟨b, hb, h₀, A, hA, hmem, hnormal, hsub.1, fun i => (hsub.2 i).1, fun i f hf => ?_⟩
  have hD (f) (hf : f ∈ chart W t s) : C.D i f ∈ A := by
    rw [← hS] at hf hle
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact (hsub.2 i).2 hf
    | algebraMap c => simp
    | add f g _ _ hf hg => simpa using add_mem hf hg
    | mul f g hf' hg' hf hg => simpa using add_mem (mul_mem (hle hf') hg) (mul_mem (hle hg') hf)
  obtain ⟨n, hn⟩ := (hmem f).1 hf
  exact derivation_mem_of_mul _ (pow_ne_zero n hb₀) ((hmem _).2 ⟨n, by simp [hb₀]⟩) hf (hD _ (pow_mem hb n)) (hD _ hn)

theorem exists_affineOpen (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t) {u : Set F} (hu : u.Finite)
    (hz : u ⊆ z.stalk K t) (hg : g ∈ K) : ∃ A : Subalgebra Qbar F, A.FG ∧ (A : Set F) ⊆ z.stalk K t ∧
      (∀ a ∈ A, IsIntegral A (a * g) → a * g ∈ A) ∧ u ⊆ A ∧ (∀ i, C.x i ∈ A) ∧ ∀ i, ∀ f ∈ A, C.D i f ∈ A := by
  obtain ⟨W, hW, hWK, hsub⟩ : ∃ W : IntermediateField Qbar F, W.FG ∧ W ≤ K ∧
      insert g (t ∪ u ∪ Set.range C.x) ⊆ W :=
    ⟨_, IntermediateField.fg_adjoin_of_finite (((ht.finite.union hu).union (Set.finite_range C.x)).insert g),
      IntermediateField.adjoin_le_iff.2 (Set.insert_subset hg (Set.union_subset
        (Set.union_subset ht.subset fun _ hf => Point.mem_of_mem_stalk (hz hf))
        (Set.range_subset_iff.2 fun i => Point.mem_of_mem_stalk (h.x_mem i)))), IntermediateField.subset_adjoin _ _⟩
  simp only [Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff] at hsub
  have ht' : IsLinearSystem W t := { ht with subset := hsub.2.1.1 }
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨b, hb, h₀, A, hA, hmem, hnormal, hrest⟩ := (h.of_le ht' hWK hsub.2.2).exists_principalOpen ht' hW hs hu
    fun f hf => Point.mem_stalk_of_mem ht' (hz hf) (hsub.2.1.2 hf)
  have hle (f) (hf : f ∈ A) := mem_stalk_of_pow_mul hs hb h₀ ((hmem f).1 hf)
  exact ⟨A, hA, fun f hf => Point.stalk_mono hWK (hle f hf),
    fun a ha => hnormal _ (mul_mem (Point.mem_of_mem_stalk (hle a ha)) hsub.1), hrest⟩

theorem exists_finite (h : C.IsEtaleAt W t z) (ht : IsLinearSystem W t) (hW : W.FG) :
    ∃ u : Set F, u.Finite ∧ u ⊆ z.stalk W t ∧ ∀ z' : Point F, u ⊆ z'.stalk W t → C.IsEtaleAt W t z' := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨b, hb, h₀, A, ⟨S, hS⟩, hmem, -, -, hx, hD⟩ := h.exists_principalOpen ht hW hs Set.finite_empty (by simp)
  refine ⟨S, S.finite_toSet, fun f hf =>
    mem_stalk_of_pow_mul hs hb h₀ ((hmem f).1 (hS.le (Algebra.subset_adjoin hf))), fun z' hz' => ?_⟩
  have hle : chart W t s ≤ A := fun f hf => (hmem f).2 ⟨0, by simpa⟩
  have hA : A ≤ z'.localRing ht := hS.ge.trans (Algebra.adjoin_le hz')
  exact ⟨fun i => hA (hx i), fun i f => derivation_mem_stalk
    ⟨hs.1, fun s' hs' => Point.mem_ring_of_mem_stalk (hA (hle (div_mem_chart ht hs.1 hs')))⟩ ht _
    fun f hf => hA (hD i f (hle hf))⟩

theorem exists_eq_sum (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t) (hf : f ∈ z.stalk K t) (h₀ : z f = 0) :
    ∃ a : Fin d → F, (∀ i, a i ∈ z.stalk K t) ∧
      f = ∑ i, a i * (C.x i - algebraMap Qbar F (z (C.x i))) := by
  obtain ⟨A, hA, hz, -, hfA, hx, hD⟩ := h.exists_affineOpen ht (Set.finite_singleton f) (by simpa) K.one_mem
  have := isNoetherianRing_of_fg hA
  obtain ⟨r, hr, hmem⟩ := exists_mul_mem_span_of_etale (C.etale hA hx hD)
    (z.eval A fun a ha => Point.mem_ring_of_mem_stalk (hz ha)) (f := ⟨f, hfA rfl⟩) h₀
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  have hr₀ : z r ≠ 0 := ne_zero_of_eq_one hr
  refine ⟨fun i => (r : F)⁻¹ * a i,
    fun i => (z.localRing ht).mul_mem (Point.inv_mem_stalk (hz r.2) hr₀) (hz (a i).2), ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ (z.ne_zero_of_value_ne_zero hr₀)]
  exact (congrArg A.val ha).symm.trans (map_sum A.val _ _)

theorem div_mem_stalk (h : C'.IsEtaleAt K t z) (ht : IsLinearSystem K t) (hx : ∀ i, C.x i ∈ K) (hs : s ∈ K)
    (he : ∀ s' ∈ e, s' / s ∈ z.stalk K t) (hf : f ∈ C.topForms e) (hK : f ∈ K) :
    f / (s * C.jacobian C'.x) ∈ z.stalk K t := by
  rcases e.eq_empty_or_nonempty with rfl | hne
  · rw [show f = 0 by simpa [topForms] using hf, zero_div]
    exact (z.localRing ht).zero_mem
  choose s' hs' y hy k hk hfk using (C.mem_topForms hne).1 hf
  obtain ⟨I, hI⟩ := Point.exists_finite_cover (u := fun z' => insert (k z') (Set.range (y z'))) Set.finite_empty
    (fun _ => Set.toFinite _) fun z' _ => ⟨z', Set.insert_subset (hk z') (Set.range_subset_iff.2 (hy z'))⟩
  obtain ⟨A, hA, hz, hg, hu, hx', hD⟩ := h.exists_affineOpen ht (I.finite_toSet.image (s' · / s))
    (Set.image_subset_iff.2 fun z' _ => he _ (hs' z'))
    (div_mem hK (mul_mem hs (C.jacobian_mem hx fun i => Point.mem_of_mem_stalk (h.x_mem i))))
  refine hz (mem_of_forall_valuation C' hA hx' hD hg fun V hV => ?_)
  obtain ⟨z', hz', hsub⟩ := hI V (fun c => hV _ (A.algebraMap_mem c)) (by simp)
  refine ⟨y z', fun i => hsub (.inr ⟨i, rfl⟩), k z' * (s' z' / s),
    mul_mem (hsub (.inl rfl)) (hV _ (hu ⟨z', hz', rfl⟩)), ?_⟩
  have := C.jacobian_ne_zero C'
  rw [hfk z', C.jacobian_eq_mul C' (y z')]
  field_simp

end IsEtaleAt

end Coordinates

theorem isSmoothLevel_of_isEtaleAt (hW : W.FG) (ht : IsLinearSystem W t)
    (h : ∀ z : Point F, ∃ C : Coordinates F d, C.IsEtaleAt W t z) : IsSmoothLevel W t := by
  refine ⟨hW, ht, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨z, hz⟩ := Point.exists_general (ht.finite.image (· / s))
    have hz : z.InChart t s := ⟨hs, fun s' hs' => (hz _ ⟨s', hs', rfl⟩).1⟩
    obtain ⟨C, hC⟩ := h z
    refine IntermediateField.isAlgebraic_adjoin_iff_top.2 ⟨fun f =>
      (C.isAlgebraic_adjoin.1 f).adjoin_of_forall_isAlgebraic ?_⟩
    rintro _ ⟨⟨i, rfl⟩, -⟩
    obtain ⟨b, hb, h₀, hbx⟩ := (hz.mem_stalk_iff ht).1 (hC.x_mem i)
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (z.ne_zero_of_value_ne_zero h₀))
      (mem_chart.1 hb).2.isAlgebraic (mem_chart.1 hbx).2.isAlgebraic
  have := Algebra.FinitePresentation.of_finiteType.1 ((Subalgebra.fg_iff_finiteType _).1 (chart_fg ht hs hW))
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun P => ?_), this⟩
  obtain ⟨z, hz, hP⟩ := exists_point_of_ne_top ht hs P.2.ne_top
  obtain ⟨C, hC⟩ := h z
  obtain ⟨b, hb, h₀, A, hA, hmem, -, -, hx, hD⟩ := hC.exists_principalOpen ht hW hz Set.finite_empty (by simp)
  have hb₀ := z.ne_zero_of_value_ne_zero h₀
  have hle : chart W t s ≤ A := fun f hf => (hmem f).2 ⟨0, by simpa⟩
  let _ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (Subalgebra.inclusion hle)
  have : IsLocalization.Away (⟨b, hb⟩ : chart W t s) A := .mk _
    (isUnit_iff_exists_inv.2 ⟨⟨b⁻¹, (hmem _).2 ⟨1, by simp [hb₀]⟩⟩, Subtype.ext (mul_inv_cancel₀ hb₀)⟩)
    (fun f => ((hmem f).1 f.2).imp fun n hn => ⟨⟨_, hn⟩, Subtype.ext (mul_comm f.1 (b ^ n))⟩)
    fun f g h => ⟨0, by rw [Subalgebra.inclusion_injective hle h]⟩
  have := C.smooth hA hx hD
  exact (Algebra.basicOpen_subset_smoothLocus_iff (f := (⟨b, hb⟩ : chart W t s))).2 (.of_equiv
    ((IsLocalization.algEquiv (.powers (⟨b, hb⟩ : chart W t s)) A _).restrictScalars Qbar)) fun h => h₀ (hP _ h)

theorem FirstKind.exists_coordinates_of_span (C : Coordinates F d) {A : Type} (R : Type) [CommRing A] [CommRing R]
    [IsDomain R] [IsLocalRing R] [Algebra Qbar A] [Algebra Qbar R] [Algebra A R] [Algebra R F]
    [IsScalarTower Qbar A R] [IsScalarTower Qbar R F] [FaithfulSMul R F] [Algebra.IsAlgebraic R F]
    [Algebra.Smooth Qbar A] (M : Submonoid A) [IsLocalization M R] {u : Set A}
    (hu : Submodule.span A (KaehlerDifferential.D Qbar A '' u) = ⊤) :
    ∃ C' : Coordinates F d, (∀ i, ∃ a ∈ u, algebraMap R F (algebraMap A R a) = C'.x i) ∧
      ∀ i r, ∃ r', C'.D i (algebraMap R F r) = algebraMap R F r' := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  have := formallyEtale_of_isAlgebraic R F
  have := Algebra.FormallySmooth.of_isLocalization (Rₘ := R) M
  have := Algebra.FormallySmooth.comp Qbar A R
  have := Module.Finite.of_isLocalizedModule M (Rₚ := R) (KaehlerDifferential.map Qbar Qbar A R)
  have := Module.finitePresentation_of_projective R Ω[R⁄Qbar]
  have hspan := span_eq_top_of_isLocalizedModule R M (KaehlerDifferential.map Qbar Qbar A R) hu
  rw [Set.image_image, Set.image_eq_range] at hspan
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat _ hspan
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale Qbar R F
  obtain ⟨b₀, -⟩ := exists_basis_differentials C.isTranscendenceBasis
  have e := b₀.indexEquiv (hbc.basis b)
  obtain ⟨D, hD⟩ : ∃ D : Fin d → Derivation Qbar F F, ∀ i r,
      D i (algebraMap R F r) = algebraMap R F (b.repr (KaehlerDifferential.D Qbar R r) (e i)) :=
    ⟨fun i => ((hbc.basis b).coord (e i)).compDer (KaehlerDifferential.D Qbar F), fun i r => by
      rw [← hbc.basis_repr_comp_apply, KaehlerDifferential.map_D]; rfl⟩
  simp only [KaehlerDifferential.map_D] at hb
  obtain ⟨C', hx, rfl⟩ := C.exists_of_dual (D := D) (y := fun i => algebraMap R F (algebraMap A R (a (e i))))
    fun i j => by
      rw [hD, ← hb]
      by_cases h : i = j <;> simp [h]
  exact ⟨C', fun i => ⟨_, (a (e i)).2, congr($hx i).symm⟩, fun i r => ⟨_, hD i r⟩⟩

theorem FirstKind.exists_normalization {A : Subalgebra Qbar F} (hA : A.FG) [Algebra.IsAlgebraic A F] :
    ∃ (d : ℕ) (C : Coordinates F d), (∀ i, C.x i ∈ A) ∧
      ∀ f ∈ A, IsIntegral (Algebra.adjoin Qbar (Set.range C.x)) f := by
  have := A.fg_iff_finiteType.1 hA
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg Qbar A
  let x (i : Fin d) : F := φ (.X i)
  have hφ : MvPolynomial.aeval x = A.val.comp φ := MvPolynomial.algHom_ext (by simp [x])
  have hx : AlgebraicIndependent Qbar x := by
    rw [AlgebraicIndependent, hφ]
    exact Subtype.val_injective.comp hinj
  let _ := φ.toRingHom.toAlgebra
  have hi (f) (hf : f ∈ A) : IsIntegral (Algebra.adjoin Qbar (Set.range x)) f :=
    IsIntegral.map_of_comp_eq hx.aevalEquiv.toRingHom A.val.toRingHom (RingHom.ext fun P => congr($hφ P)) (hint ⟨f, hf⟩)
  obtain ⟨C, hC⟩ := exists_coordinates (hx.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (s := (A : Set F)) (fun f hf => (hi f hf.1).isAlgebraic)
      (by rw [Algebra.adjoin_eq]; exact Algebra.IsAlgebraic.isAlgebraic f)⟩)
  refine ⟨d, C, ?_⟩
  rw [hC]
  exact ⟨fun i => (φ _).2, hi⟩

namespace IsSmoothLevel
variable (h : IsSmoothLevel W t) (C : Coordinates F d)
include h

theorem isAlgebraic_of_chart_le (hs : s ∈ t) {A : Subalgebra Qbar F} (hA : chart W t s ≤ A) :
    Algebra.IsAlgebraic A F :=
  ⟨fun f => ((IntermediateField.isAlgebraic_adjoin_iff_top.1 (h.isAlgebraic s hs)).1 f).tower_top_of_subalgebra_le
    (Algebra.adjoin_le (Set.forall_mem_image.2 fun _ hs' => hA (div_mem_chart h.isLinearSystem hs hs')))⟩

theorem exists_coordinates : ∃ (d : ℕ) (C : Coordinates F d), ∀ i, C.x i ∈ W := by
  obtain ⟨s, hs⟩ := h.isLinearSystem.nonempty
  have := h.isAlgebraic_of_chart_le hs le_rfl
  obtain ⟨d, C, hx, -⟩ := FirstKind.exists_normalization (chart_fg h.isLinearSystem hs h.fg)
  exact ⟨d, C, fun i => (hx i).1⟩

include C

theorem exists_isEtaleAt_of_span (hs : z.InChart t s) {u : Set (chart W t s)}
    (hu : Submodule.span (chart W t s) (KaehlerDifferential.D Qbar (chart W t s) '' u) = ⊤) :
    ∃ C' : Coordinates F d, C'.IsEtaleAt W t z ∧ ∀ i, C'.x i ∈ Subtype.val '' u := by
  have ht := h.isLinearSystem
  have hle : chart W t s ≤ z.localRing ht := fun _ => hs.mem_stalk
  let _ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have := IsScalarTower.of_algHom (Subalgebra.inclusion hle)
  let I := RingHom.ker (z.eval (chart W t s) hs.chart_le)
  have : I.IsPrime := RingHom.ker_isPrime _
  have : IsLocalization I.primeCompl (z.localRing ht) := by
    refine (isLocalization_iff _ _).2 ⟨fun b => ?_, fun f => ?_,
      fun h => ⟨1, by rw [Subalgebra.inclusion_injective hle h]⟩⟩
    · have h₀ : z b.1.1 ≠ 0 := b.2
      exact isUnit_iff_exists_inv.2 ⟨⟨_, Point.inv_mem_stalk (hle b.1.2) h₀⟩,
        Subtype.ext (mul_inv_cancel₀ (z.ne_zero_of_value_ne_zero h₀))⟩
    · obtain ⟨b, hb, h₀, hbf⟩ := (hs.mem_stalk_iff ht).1 f.2
      exact ⟨(⟨_, hbf⟩, ⟨⟨b, hb⟩, h₀⟩), Subtype.ext (mul_comm f.1 b)⟩
  have := IsLocalization.AtPrime.isLocalRing (z.localRing ht) I
  have := h.isAlgebraic_of_chart_le hs.1 hle
  have := h.smooth s hs.1
  obtain ⟨C', hx, hD⟩ := exists_coordinates_of_span C (z.localRing ht) I.primeCompl hu
  refine ⟨C', ⟨fun i => ?_, fun i f hf => ?_⟩, hx⟩
  · obtain ⟨a, -, ha⟩ := hx i
    exact ha ▸ hle a.2
  · obtain ⟨r, hr⟩ := hD i ⟨f, hf⟩
    exact (show C'.D i f = r from hr) ▸ r.2

theorem exists_isEtaleAt (z : Point F) : ∃ C' : Coordinates F d, C'.IsEtaleAt W t z := by
  obtain ⟨s, hs⟩ := h.isLinearSystem.exists_inChart z
  exact (h.exists_isEtaleAt_of_span C hs (u := .univ)
    (by rw [Set.image_univ, KaehlerDifferential.span_range_derivation])).imp fun _ => And.left

theorem exists_normalization {A : Subalgebra Qbar F} (hA : A.FG) (hs : z.InChart t s) (hle : chart W t s ≤ A)
    (hz : (A : Set F) ⊆ z.stalk W t) : ∃ C' : Coordinates F d, C'.IsEtaleAt W t z ∧
      (∀ i, C'.x i ∈ A ∧ z (C'.x i) = 0) ∧ ∀ f ∈ A, IsIntegral (Algebra.adjoin Qbar (Set.range C'.x)) f := by
  have ht := h.isLinearSystem
  have := h.isAlgebraic_of_chart_le hs.1 hle
  obtain ⟨d', C₁, h₁, hint⟩ := FirstKind.exists_normalization hA
  obtain rfl : d' = d := by
    simpa using C₁.isTranscendenceBasis.cardinalMk_eq_trdeg.trans C.isTranscendenceBasis.cardinalMk_eq_trdeg.symm
  obtain ⟨C₂, hC₂, h₂⟩ := h.exists_isEtaleAt_of_span C hs (u := .univ)
    (by rw [Set.image_univ, KaehlerDifferential.span_range_derivation])
  have hring {f} (hf : f ∈ A) : f ∈ z.ring := Point.mem_ring_of_mem_stalk (hz hf)
  have centre {f} (hf : f ∈ A) : ∃ g ∈ A, z g = 0 ∧ g + algebraMap Qbar F (z f) = f :=
    ⟨_, sub_mem hf (A.algebraMap_mem (z f)), by simp [z.value_sub (hring hf) (z.algebraMap_mem _)], by simp⟩
  choose w hw hw₀ hwx using fun i => centre (h₁ i)
  choose y hy hy₀ hyx using fun i => centre (hle (Subtype.coe_image_subset _ _ (h₂ i)))
  have hint' (f) (hf : f ∈ A) (z' : Point F) (hz' : ∀ i, w i ∈ z'.ring) : f ∈ z'.ring :=
    (Point.isIntegral_iff (Set.finite_range _)).1 (hint f hf) z'
      (Set.range_subset_iff.2 fun i => hwx i ▸ add_mem (hz' i) (z'.algebraMap_mem _))
  obtain ⟨n, hn⟩ := (eventually_mem_ring (w := w) (y := y)
    (fun i h => by simpa [h, C₁.D_x] using congr(C₁.D i $(hwx i)))
    fun i => (Point.isIntegral_iff (Set.finite_range _)).2 fun z' hz' =>
      hint' _ (hy i) z' (Set.range_subset_iff.1 hz')).exists
  have hx (i) : w i ^ (n + 2) + y i ∈ A := add_mem (pow_mem (hw i) _) (hy i)
  have hD (i) {f} (hf : f ∈ A) : C₂.D i f ∈ z.ring := Point.mem_ring_of_mem_stalk (hC₂.D_mem i f (hz hf))
  have hJ : z (C₂.jacobian fun i => w i ^ (n + 2) + y i) ≠ 0 := by
    let M : Matrix _ _ z.subalgebra := .of fun i j => ⟨_, hD i (hx j)⟩
    have : (z.eval _ le_rfl).mapMatrix M = 1 := by
      ext i j
      change z (C₂.D i (w j ^ (n + 2) + y j)) = _
      rw [map_add, z.value_add (hD i (pow_mem (hw j) _)) (hD i (hy j)), Derivation.leibniz_pow,
        ← Nat.cast_smul_eq_nsmul Qbar, z.value_smul, smul_eq_mul,
        z.value_mul (hring (pow_mem (hw j) _)) (hD i (hw j)), eq_sub_of_add_eq (hyx j)]
      by_cases hij : i = j <;> simp [hw₀, C₂.D_x, Matrix.one_apply, hij]
    exact ne_zero_of_eq_one ((congrArg z (z.subalgebra.val.map_det M)).symm.trans
      (((z.eval _ le_rfl).map_det M).trans (this ▸ Matrix.det_one)))
  obtain ⟨C', hC'⟩ := C₂.exists_of_jacobian_ne_zero (z.ne_zero_of_value_ne_zero hJ)
  refine ⟨C', (hC₂.isEtaleAt_iff ht ?_).2 ?_, ?_⟩ <;> rw [hC']
  · exact fun i => hz (hx i)
  · exact hJ
  · exact ⟨fun i => ⟨hx i, by simp [z.value_add (hring (pow_mem (hw i) _)) (hring (hy i)), hw₀, hy₀]⟩,
      fun f hf => (Point.isIntegral_iff (Set.finite_range _)).2 fun z' hz' =>
        hint' f hf z' (hn z' (Set.range_subset_iff.1 hz'))⟩

theorem finiteDimensional_topForms (hx : ∀ i, C.x i ∈ W) (he : IsFree W t e) :
    FiniteDimensional Qbar ↥(C.topForms e ⊓ W.toSubalgebra.toSubmodule) := by
  have ht := h.isLinearSystem
  choose C' hC' using h.exists_isEtaleAt C
  choose u hu hz hopen using fun z => (hC' z).exists_finite ht h.fg
  obtain ⟨T, hT⟩ := Point.exists_finset_cover ht h.fg (U := .univ) (u ·) (hu ·) (hz ·)
  have hfin := he.1.finite.mul (T.finite_toSet.image fun x => C.jacobian (C' x.1).x)
  refine @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ (finiteDimensional_sections hfin h.fg)
    fun f hf => Submodule.subset_span ⟨hf.2, fun z => ?_⟩
  obtain ⟨x, hxT, hxz⟩ := hT z trivial
  obtain ⟨s, hs, hgen⟩ := he.2 z
  exact ⟨_, Set.mul_mem_mul hs ⟨x, hxT, rfl⟩, _, Point.mem_ring_of_mem_stalk
    ((hopen x z hxz).div_mem_stalk ht hx (he.1.subset hs) hgen hf.1 hf.2),
    (div_mul_cancel₀ _ (mul_ne_zero (he.1.ne_zero hs) (C.jacobian_ne_zero _))).symm⟩

end IsSmoothLevel
end MainClauses.AnabelianReciprocity.Forms.Transfer
