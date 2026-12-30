import Gln.GaussianModel.AllRanks.Families.Defs
import Gln.GaussianModel.AllRanks.Families.FourierMotzkin

noncomputable section

namespace Grand.Toric

open Finset

variable {E L : Type} [AddCommGroup E] [AddCommGroup L] {Λ P Q : Val (E × L) → ℝ} {Δ : Val E → ℝ} {m : L} {G : Val E} {c : ℝ}

variable (L) in
def left (Δ : Val E → ℝ) (G : Val (E × L)) : ℝ := Δ (G.comp (.inl E L))

@[simp] theorem left_coprod (w : Val L) : left L Δ (G.coprod w) = Δ G := by simp [left]

@[fun_prop] theorem isPolytope_left (h : IsPolytope Δ) : IsPolytope (left L Δ) := h.comp _

@[fun_prop] theorem isToric_left (h : IsToric Δ) : IsToric (left L Δ) := h.comp _

theorem forall_val {p : Val (E × L) → Prop} : (∀ G, p G) ↔ ∀ (G : Val E) (w : Val L), p (G.coprod w) :=
  ⟨fun h _ _ => h _, fun h G => G.coprod_unique ▸ h _ _⟩

variable [Module ℚ E]

theorem exists_slice (p : IsPolytope Λ) (m : L) :
    ∃ s : Finset E, ∀ (G : Val E) c, (∀ φ ∈ s, G φ ≤ c) ↔ ∃ w : Val L, Λ (G.coprod w) - w m ≤ c := by
  obtain ⟨v, n, rfl⟩ := p
  obtain ⟨t, fin, mem, H⟩ := ParametrisedFamilies.motzkin fun i : v => i.1.2 - m
  refine ⟨(fin.image fun p => (∑ i, p i)⁻¹ • ∑ i, p i • i.1.1).toFinset, fun G c => ?_⟩
  have key : ∀ p ∈ t, G ((∑ i, p i)⁻¹ • ∑ i, p i • i.1.1) ≤ c ↔ ∑ i, p i * (G i.1.1 - c) ≤ 0 := fun p h => by
    rw [Val.map_rat, Rat.cast_inv, inv_mul_le_iff₀ (Rat.cast_pos.2 (mem p h).2.1)]
    simp only [map_sum, Val.map_rat, mul_sub, sum_sub_distrib, sub_nonpos, Rat.cast_sum, sum_mul]
  simp +contextual only [Set.Finite.mem_toFinset, Set.forall_mem_image, key, sub_le_iff_le_add (a := v.sup' _ _), sup'_le_iff, AddMonoidHom.coprod_apply]
  refine ⟨fun h => (H _ h).imp fun w l x h => by linarith [l ⟨x, h⟩, map_sub w x.2 m], fun ⟨w, l⟩ p h => ?_⟩
  rw [← (mem p h).2.2 (-w)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by simp only [AddMonoidHom.neg_apply, map_sub]; linarith [l i i.2])
    (Rat.cast_nonneg.2 ((mem p h).1 i))

theorem slice_spec (p : IsPolytope Λ) (m : L) : (m ∈ shadow Λ → IsPolytope (slice Λ m)) ∧
    ∀ G c, (m ∈ shadow Λ → slice Λ m G ≤ c) ↔ ∃ w : Val L, Λ (G.coprod w) - w m ≤ c := by
  obtain ⟨s, H⟩ := exists_slice p m
  have low (G : Val E) (w : Val L) := (H G _).2 ⟨w, le_rfl⟩
  rcases s.eq_empty_or_nonempty with rfl | n
  · obtain ⟨w, l⟩ := (H 0 (-1)).1 (by simp)
    have : m ∉ shadow Λ := fun h => by linarith [h w]
    simp only [← H]; simp [this]
  have mem : m ∈ shadow Λ := fun w => by simpa using low 0 w _ n.choose_spec
  have e : slice Λ m = fun G : Val E => s.sup' n G := funext fun G => by
    obtain ⟨w, l⟩ := (H G (s.sup' n G)).1 fun _ => le_sup' G
    exact IsLeast.csInf_eq ⟨⟨w, l.antisymm (sup'_le _ _ (low G w))⟩, Set.forall_mem_range.2 fun w => sup'_le _ _ (low G w)⟩
  exact ⟨fun _ => ⟨s, n, e⟩, fun G c => by rw [← H]; simp [mem, e]⟩

theorem isPolytope_slice (p : IsPolytope Λ) (h : m ∈ shadow Λ) : IsPolytope (slice Λ m) := (slice_spec p m).1 h

theorem slice_le_iff (p : IsPolytope Λ) : (m ∈ shadow Λ → slice Λ m G ≤ c) ↔ ∃ w : Val L, Λ (G.coprod w) - w m ≤ c := (slice_spec p m).2 G c

theorem le_slice_iff (p : IsPolytope Λ) : m ∈ shadow Λ ∧ Δ ≤ slice Λ m ↔ ∀ G w, Δ G + w m ≤ Λ (.coprod G w) := by
  refine ⟨fun h G w => by linarith [(slice_le_iff p (G := G)).2 ⟨w, le_rfl⟩ h.1, h.2 G], fun h => ⟨by_contra fun n => ?_, fun G => ?_⟩⟩
  · obtain ⟨w, l⟩ := (slice_le_iff p (G := 0) (c := Δ 0 - 1)).1 fun h => (n h).elim
    linarith [h 0 w]
  · exact le_ciInf fun w => by linarith [h G w]

theorem slice_add_le (p : IsPolytope Λ) (h : m ∈ shadow Λ) (G : Val E) (w : Val L) : slice Λ m G + w m ≤ Λ (G.coprod w) :=
  (le_slice_iff p).1 ⟨h, le_rfl⟩ G w

theorem slice_mono (p : IsPolytope P) (q : IsPolytope Q) (l : P ≤ Q) (h : m ∈ shadow P) : m ∈ shadow Q ∧ slice P m ≤ slice Q m :=
  (le_slice_iff q).2 fun G w => (slice_add_le p h G w).trans (l _)

theorem slice_eq (p : IsPolytope Λ) (lo : ∀ G w, Δ G + w m ≤ Λ (.coprod G w)) (hi : ∀ G, ∃ w, Λ (.coprod G w) ≤ Δ G + w m) :
    m ∈ shadow Λ ∧ slice Λ m = Δ :=
  have h := (le_slice_iff p).2 lo
  ⟨h.1, le_antisymm (fun G => (slice_le_iff p).2 (by simpa using hi G) h.1) h.2⟩

theorem slice_left_add (d : IsPolytope Δ) (p : IsPolytope Λ) :
    shadow (left L Δ + Λ) = shadow Λ ∧ ∀ m ∈ shadow Λ, slice (left L Δ + Λ) m = Δ + slice Λ m :=
  ⟨by simp [shadow, d.toric.map_zero], fun m h => (slice_eq ((isPolytope_left d).add p) (fun G w => by simpa [add_assoc] using slice_add_le p h G w)
    fun G => by simpa [add_assoc] using (slice_le_iff p (m := m) (G := G)).1 fun _ => le_rfl).2⟩

theorem slice_add_unit (p : IsPolytope Λ) (u : E × L) (h : m ∈ shadow Λ) :
    m + u.2 ∈ shadow (fun G => Λ G + G u) ∧ slice (fun G => Λ G + G u) (m + u.2) = fun G => slice Λ m G + G u.1 :=
  slice_eq (by fun_prop) (fun G w => by simp; linarith [slice_add_le p h G w])
    fun G => ((slice_le_iff p (m := m) (G := G)).1 fun _ => le_rfl).imp fun w l => by simp; linarith

omit [Module ℚ E] in
theorem mem_shadow_add_unit (u : E × L) : m + u.2 ∈ shadow (fun G => Λ G + G u) ↔ m ∈ shadow Λ := by simp [shadow]

omit [Module ℚ E] in
theorem finite_shadow {σ : Type} [Finite σ] (Λ : Val (E × (σ → ℤ)) → ℝ) : (shadow Λ).Finite := by
  let w (j : σ) : Val (σ → ℤ) := (Int.castAddHom ℝ).comp (Pi.evalAddMonoidHom _ j)
  refine (Set.Finite.pi fun j => Set.finite_Icc ⌈-Λ (.coprod 0 (-w j))⌉ ⌊Λ (.coprod 0 (w j))⌋).subset fun m h j _ =>
    ⟨Int.ceil_le.2 (neg_le.1 (h (-w j))), Int.le_floor.2 (h (w j))⟩

omit [Module ℚ E] in
theorem exists_both (p : IsPolytope P) (q : IsPolytope Q) (r : IsPolytope (P ⊓ Q)) {u v : Val L} (a : P (G.coprod u) - u m ≤ c)
    (b : Q (G.coprod v) - v m ≤ c) : ∃ w : Val L, P (G.coprod w) - w m ≤ c ∧ Q (G.coprod w) - w m ≤ c := by
  let w (t : ℝ) : Val L := (1 - t) • u + t • v
  have closed {P : Val (E × L) → ℝ} (p : IsPolytope P) : IsClosed {t | P (G.coprod (w t)) - w t m ≤ c} :=
    isClosed_le (.sub (p.toric.continuous fun φ => by simp [w]; fun_prop) (by simp [w]; fun_prop)) continuous_const
  obtain ⟨t, -, h⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _ (closed p) (closed q) (fun t ⟨lo, hi⟩ => by
    have l := r.add_le ((1 - t) • G.coprod u) (t • G.coprod v)
    rw [r.map_smul lo, r.map_smul (sub_nonneg.2 hi), show (1 - t) • G.coprod u + t • G.coprod v = G.coprod (w t) from
      AddMonoidHom.ext fun x => by simp [w]; ring] at l
    simp only [Set.mem_union, Set.mem_ofPred_eq, sub_le_iff_le_add, ← min_le_iff]
    simp only [Pi.inf_apply] at l
    rw [show w t m = (1 - t) * u m + t * v m from rfl]
    nlinarith [min_le_left (P (G.coprod u)) (Q (G.coprod u)), min_le_right (P (G.coprod v)) (Q (G.coprod v))])
    ⟨0, by simp, by simpa [w] using a⟩ ⟨1, by simp, by simpa [w] using b⟩
  exact ⟨_, h⟩

open Classical in
def onSlice {α : Type*} (z : α) (f : (Val E → ℝ) → α) (Λ : Val (E × L) → ℝ) (m : L) : α := if m ∈ shadow Λ then f (slice Λ m) else z

variable {α : Type*} {z : α} {f : (Val E → ℝ) → α}

omit [Module ℚ E] in
theorem onSlice_of_mem (h : m ∈ shadow Λ) : onSlice z f Λ m = f (slice Λ m) := by simp [onSlice, h]

omit [Module ℚ E] in
theorem onSlice_of_notMem (h : m ∉ shadow Λ) : onSlice z f Λ m = z := by simp [onSlice, h]

theorem onSlice_left_add (d : IsPolytope Δ) (p : IsPolytope Λ) : onSlice z f (left L Δ + Λ) m = onSlice z (fun P => f (Δ + P)) Λ m := by
  by_cases h : m ∈ shadow Λ <;> simp [onSlice, h, (slice_left_add d p).1, (slice_left_add d p).2]

theorem onSlice_rel (rel : α → α → α → α → Prop) (same : ∀ a b, rel a b a b ∧ rel a b b a)
    (H : ∀ P Q, IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → rel (f P) (f Q) (f (P ⊔ Q)) (f (P ⊓ Q)))
    (p : IsPolytope P) (q : IsPolytope Q) (r : IsPolytope (P ⊓ Q)) (m : L) :
    rel (onSlice z f P m) (onSlice z f Q m) (onSlice z f (P ⊔ Q) m) (onSlice z f (P ⊓ Q) m) := by
  have sup (G c) : (m ∈ shadow (P ⊔ Q) → slice (P ⊔ Q) m G ≤ c) ↔ (m ∈ shadow P → slice P m G ≤ c) ∧ (m ∈ shadow Q → slice Q m G ≤ c) := by
    rw [slice_le_iff p, slice_le_iff q, slice_le_iff (p.sup q)]
    simp only [Pi.sup_apply, ← max_sub_sub_right, max_le_iff]
    exact ⟨fun ⟨w, a, b⟩ => ⟨⟨w, a⟩, w, b⟩, fun ⟨⟨_, a⟩, _, b⟩ => exists_both p q r a b⟩
  have inf (G c) : (m ∈ shadow (P ⊓ Q) → slice (P ⊓ Q) m G ≤ c) ↔ (m ∈ shadow P → slice P m G ≤ c) ∨ (m ∈ shadow Q → slice Q m G ≤ c) := by
    rw [slice_le_iff p, slice_le_iff q, slice_le_iff r]
    simp only [Pi.inf_apply, ← min_sub_sub_right, min_le_iff, exists_or]
  obtain ⟨c, l⟩ := exists_lt (min (min (slice P m 0) (slice Q m 0)) (min (slice (P ⊔ Q) m 0) (slice (P ⊓ Q) m 0)))
  have s : m ∈ shadow (P ⊔ Q) ↔ m ∈ shadow P ∨ m ∈ shadow Q := by have := sup 0 c; clear sup inf H same; grind
  have i : m ∈ shadow (P ⊓ Q) ↔ m ∈ shadow P ∧ m ∈ shadow Q := by have := inf 0 c; clear sup inf H same; grind
  have ext {D D' : Val E → ℝ} (h : ∀ G c, D G ≤ c ↔ D' G ≤ c) : D = D' := funext fun G => eq_of_forall_ge_iff (h G)
  by_cases a : m ∈ shadow P <;> by_cases b : m ∈ shadow Q <;> simp only [onSlice, s, i, a, b] at sup inf ⊢
  · have e : slice (P ⊓ Q) m = slice P m ⊓ slice Q m := ext (by simpa using inf)
    simpa [e, show slice (P ⊔ Q) m = slice P m ⊔ slice Q m from ext (by simpa using sup)] using
      H _ _ (isPolytope_slice p a) (isPolytope_slice q b) (e ▸ isPolytope_slice r (i.2 ⟨a, b⟩))
  · simp [show slice (P ⊔ Q) m = slice P m from ext (by simpa using sup), same]
  · simp [show slice (P ⊔ Q) m = slice Q m from ext (by simpa using sup), same]
  · simp [same]

end Grand.Toric
