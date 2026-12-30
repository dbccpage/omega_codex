import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Filter

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {B : LinearMap.BilinForm k V}

variable (B) in
inductive IsChainProduct : ℕ → V → (V → k) → Prop
  | nil (l : V) : IsChainProduct 0 l 1
  | snoc {m l l' φ} : IsChainProduct m l φ → l' ≠ 0 → B l l' = 0 →
      IsChainProduct (m + 1) l' fun x => φ x * B l' x

theorem exists_pairing_eq (hB : B.Nondegenerate) {v : V} (hv : v ≠ 0) (c : k) : ∃ w, B v w = c :=
  LinearMap.surjective (f := B v) (fun h => hv (hB.1 v (by simp [h]))) c

theorem exists_orthogonal_path [FiniteDimensional k V] (hB : B.Nondegenerate) (alt : B.IsAlt)
    (hV : 3 < Module.finrank k V) {x l l' : V} (hl : B l x = 1) (hl' : B l' x = 1) :
    ∃ l₁ l₂, B l₁ x = 1 ∧ B l₂ x = 1 ∧ B l l₁ = 0 ∧ B l₁ l₂ = 0 ∧ B l₂ l' = 0 := by
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    LinearMap.ker_ne_bot_of_finrank_lt (f := (B l).prod ((B.flip l').prod (B.flip x))) (by simpa)
  replace hv : B l v = 0 ∧ B v l' = 0 ∧ B v x = 0 := by simpa using hv
  obtain ⟨w, hw⟩ := exists_pairing_eq hB ne 1
  obtain ⟨l₂, h⟩ : ∃ l₂, B l₂ x = 1 ∧ B l₂ l' = 0 ∧ B v l₂ = 1 :=
    ⟨w + (1 - B w x) • l' + B w l' • x, by simp [alt.self_eq_zero, ← alt.neg_eq l' x, hl', hv, hw]⟩
  exact ⟨l - B l l₂ • v, l₂, by simp [alt.self_eq_zero, h, hv, hl]⟩

theorem eventually_exists_isChainProduct [Finite V] (hB : B.Nondegenerate) (alt : B.IsAlt)
    (hV : 3 < Module.finrank k V) {x : V} (hx : x ≠ 0) :
    ∀ᶠ m in atTop, ∃ l φ, IsChainProduct B m l φ ∧ ∀ y ≠ 0, φ y ≠ 0 ↔ y ∈ k ∙ x := by
  have separate {y : V} (hy : x ∉ k ∙ y) : ∃ l, B l x = 1 ∧ B l y = 0 := by
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hy
    have : f y = 0 := hf' (Submodule.mem_span_singleton_self y)
    exact ⟨(f x)⁻¹ • (B.toDual hB).symm f, by simp [hf, this]⟩
  let R (T : Set V) (m : ℕ) (l : V) := B l x = 1 ∧
    ∃ φ, IsChainProduct B m l φ ∧ (∀ c ≠ (0 : k), φ (c • x) ≠ 0) ∧ ∀ y ∈ T, φ y = 0
  have step {T T' m l l'} (h : R T m l) (hl' : B l' x = 1) (orth : B l l' = 0)
      (hT : ∀ y ∈ T', y ∈ T ∨ B l' y = 0) : R T' (m + 1) l' :=
    let ⟨_, φ, hφ, ne, zero⟩ := h
    ⟨hl', _, hφ.snoc (fun h => by simp [h] at hl') orth, fun c hc => by simp [ne, hc, hl'],
      fun y hy => mul_eq_zero.2 ((hT y hy).imp_left (zero y))⟩
  obtain ⟨m, l, h⟩ : ∃ m l, R {y | x ∉ k ∙ y} m l := by
    refine (Set.toFinite _).induction_on_subset (motive := fun T _ => ∃ m l, R T m l) _ ?_ ?_
    · obtain ⟨l, hl, -⟩ := separate (y := 0) (by simpa)
      exact ⟨0, l, hl, 1, .nil l, by simp⟩
    rintro y T hy - - ⟨m, l, h⟩
    obtain ⟨l', hl', hy⟩ := separate hy
    obtain ⟨l₁, l₂, h₁, h₂, e₁, e₂, e₃⟩ := exists_orthogonal_path hB alt hV h.1 hl'
    exact ⟨_, l', step (step (step h h₁ e₁ fun _ => .inl) h₂ e₂ fun _ => .inl) hl' e₃
      (Set.forall_mem_insert.2 ⟨.inr hy, fun _ => .inl⟩)⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨-, φ, hφ, ne, zero⟩ : R {y | x ∉ k ∙ y} n l :=
    Nat.le_induction h (fun _ _ h => step h h.1 (alt l) fun _ => .inl) n hn
  refine ⟨l, φ, hφ, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (not_not.1 (mt (zero y) h))
    exact Submodule.mem_span_singleton.2 ⟨c⁻¹, inv_smul_smul₀ (left_ne_zero_of_smul hx) y⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ne c (left_ne_zero_of_smul hy)

theorem eventually_exists_sum_ne_zero [Finite V] (hB : B.Nondegenerate) (alt : B.IsAlt)
    (hV : 3 < Module.finrank k V) :
    ∀ᶠ m in atTop, ∃ φ ∈ AddSubmonoid.closure {φ | ∃ l, IsChainProduct B m l φ}, ∀ y ≠ 0, φ y ≠ 0 := by
  have := Fintype.ofFinite (Projectivization k V)
  filter_upwards [eventually_all.2 fun L : Projectivization k V =>
    eventually_exists_isChainProduct hB alt hV L.rep_nonzero] with m h
  choose l φ hφ ne using h
  refine ⟨∑ L, φ L, sum_mem fun L _ => AddSubmonoid.subset_closure ⟨_, hφ L⟩, fun y hy => ?_⟩
  have (L : Projectivization k V) : φ L y ≠ 0 ↔ Projectivization.mk k y hy = L := by
    rw [ne L y hy, Submodule.mem_span_singleton, ← Projectivization.mk_eq_mk_iff' k _ _ hy L.rep_nonzero,
      L.mk_rep]
  rw [Finset.sum_apply, Fintype.sum_eq_single (Projectivization.mk k y hy)
    fun L h => not_not.1 (mt (this L).1 h.symm), this]

variable (k) in
def cupForm (g : ℕ) : LinearMap.BilinForm k (Fin g → k × k) :=
  ∑ i, LinearMap.compl₁₂ ((LinearMap.mul k k).compl₁₂ (.fst k k k) (.snd k k k) -
    (LinearMap.mul k k).compl₁₂ (.snd k k k) (.fst k k k)) (.proj i) (.proj i)

variable {g : ℕ}

theorem cupForm_apply (l l' : Fin g → k × k) :
    cupForm k g l l' = ∑ i, ((l i).1 * (l' i).2 - (l i).2 * (l' i).1) := by
  simp [cupForm]

@[simp] theorem cupForm_single (l : Fin g → k × k) (i : Fin g) (z : k × k) :
    cupForm k g l (Pi.single i z) = (l i).1 * z.2 - (l i).2 * z.1 := by
  rw [cupForm_apply, Fintype.sum_eq_single i fun j h => by simp [h], Pi.single_eq_same]

theorem isAlt_cupForm : (cupForm k g).IsAlt := fun l => by simp [cupForm_apply, mul_comm]

theorem nondegenerate_cupForm : (cupForm k g).Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (isAlt_cupForm (k := k) (g := g)).isRefl).2
    fun l h => funext fun i => Prod.ext (by simpa using h (Pi.single i (0, 1)))
      (by simpa using h (Pi.single i (1, 0)))

end MainClauses.AnabelianReciprocity.Forms.Prym
