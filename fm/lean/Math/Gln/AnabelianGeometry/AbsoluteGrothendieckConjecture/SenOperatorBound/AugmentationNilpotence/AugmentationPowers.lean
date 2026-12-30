import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.AugmentationNilpotence.Basic
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
open MonoidAlgebra
noncomputable section

variable {F : Type} [Group F]

def augmentationSpan (W : Subgroup F) (n : ℕ) : Submodule ℤ (MonoidAlgebra ℤ F) :=
  Submodule.span ℤ {x | ∃ l : List F, (∀ v ∈ l, v ∈ W) ∧ l.length = n ∧ ∃ g, x = augmentationProd l * of ℤ F g}

def powMultiples (q a : ℕ) : Submodule ℤ (MonoidAlgebra ℤ F) :=
  Submodule.span ℤ {x | ∃ y, x = ((q : MonoidAlgebra ℤ F)) ^ a * y}

theorem span_mul_top_le_span {S : Set (MonoidAlgebra ℤ F)}
    (h : ∀ s ∈ S, ∀ g, s * of ℤ F g ∈ Submodule.span ℤ S) :
    Submodule.span ℤ S * ⊤ ≤ Submodule.span ℤ S := by
  rw [Submodule.mul_le]
  rintro m hm n -
  have key : ∀ g, m * of ℤ F g ∈ Submodule.span ℤ S := by
    intro g
    induction hm using Submodule.span_induction with
    | mem x hx => exact h x hx g
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  induction n using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add]; exact add_mem hx hy
  | single g r =>
    have : single g r = r • of ℤ F g := by rw [of_apply, smul_single', mul_one]
    rw [this, mul_smul_comm]; exact Submodule.smul_mem _ r (key g)

theorem top_mul_span_le_span {S : Set (MonoidAlgebra ℤ F)}
    (h : ∀ s ∈ S, ∀ g, of ℤ F g * s ∈ Submodule.span ℤ S) :
    ⊤ * Submodule.span ℤ S ≤ Submodule.span ℤ S := by
  rw [Submodule.mul_le]
  rintro n - m hm
  have key : ∀ g, of ℤ F g * m ∈ Submodule.span ℤ S := by
    intro g
    induction hm using Submodule.span_induction with
    | mem x hx => exact h x hx g
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  induction n using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul]; exact add_mem hx hy
  | single g r =>
    have : single g r = r • of ℤ F g := by rw [of_apply, smul_single', mul_one]
    rw [this, smul_mul_assoc]; exact Submodule.smul_mem _ r (key g)

theorem G_rid (W : Subgroup F) (n : ℕ) : augmentationSpan W n * ⊤ ≤ augmentationSpan W n := by
  apply span_mul_top_le_span
  rintro _ ⟨l, hl, hn, g', rfl⟩ g
  exact Submodule.subset_span ⟨l, hl, hn, g' * g, by rw [mul_assoc, ← map_mul]⟩

theorem G_lid (W : Subgroup F) [W.Normal] (n : ℕ) : ⊤ * augmentationSpan W n ≤ augmentationSpan W n := by
  apply top_mul_span_le_span
  rintro _ ⟨l, hl, hn, g', rfl⟩ g
  refine Submodule.subset_span ⟨l.map fun v => g * v * g⁻¹, ?_, by simpa using hn, g * g', ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ‹W.Normal›.conj_mem u (hl u hu) g
  · rw [← mul_assoc, of_mul_augmentationProd, mul_assoc, ← map_mul]

theorem powerMultiples_mul_top (q a : ℕ) : powMultiples (F := F) q a * ⊤ ≤ powMultiples q a := by
  apply span_mul_top_le_span
  rintro _ ⟨y, rfl⟩ g
  exact Submodule.subset_span ⟨y * of ℤ F g, by rw [mul_assoc]⟩

theorem top_mul_powerMultiples (q a : ℕ) : ⊤ * powMultiples (F := F) q a ≤ powMultiples q a := by
  apply top_mul_span_le_span
  rintro _ ⟨y, rfl⟩ g
  refine Submodule.subset_span ⟨of ℤ F g * y, ?_⟩
  rw [← mul_assoc, ← mul_assoc, ((Nat.cast_commute q (of ℤ F g)).pow_left a).eq]

theorem augmentationSpan_mul_le (W : Subgroup F) [W.Normal] (a b : ℕ) : augmentationSpan W a * augmentationSpan W b ≤ augmentationSpan W (a + b) := by
  rw [augmentationSpan, augmentationSpan, Submodule.span_mul_span, augmentationSpan]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨l, hl, hn, g, rfl⟩, _, ⟨l', hl', hn', g', rfl⟩, rfl⟩
  refine ⟨l ++ l'.map fun v => g * v * g⁻¹, ?_, by simp [hn, hn'], g * g', ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h1 | h1
    · exact hl v h1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      exact ‹W.Normal›.conj_mem u (hl' u hu) g
  · show augmentationProd l * of ℤ F g * (augmentationProd l' * of ℤ F g') = _
    rw [augmentationProd_append, map_mul, mul_assoc, ← mul_assoc (of ℤ F g), of_mul_augmentationProd, mul_assoc, mul_assoc]

theorem augmentationSpan_mono {W W' : Subgroup F} (hW : W ≤ W') (n : ℕ) : augmentationSpan W n ≤ augmentationSpan W' n := by
  apply Submodule.span_mono
  rintro _ ⟨l, hl, hn, g, rfl⟩
  exact ⟨l, fun v hv => hW (hl v hv), hn, g, rfl⟩

theorem augmentationSpan_one_pow_le (W : Subgroup F) [W.Normal] (n : ℕ) : augmentationSpan W 1 ^ n ≤ augmentationSpan W n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨[], by simp, rfl, 1, by rw [augmentationProd_nil, map_one, one_mul]⟩
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih le_rfl).trans (augmentationSpan_mul_le W n 1)

theorem P_mem_pow (W : Subgroup F) (l : List F) (hl : ∀ v ∈ l, v ∈ W) :
    augmentationProd l ∈ augmentationSpan W 1 ^ l.length := by
  induction l with
  | nil => simp [augmentationProd_nil, Submodule.one_eq_span, Submodule.mem_span_singleton_self]
  | cons v l ih =>
    rw [List.length_cons, pow_succ', augmentationProd_cons]
    refine Submodule.mul_mem_mul (Submodule.subset_span ⟨[v], ?_, rfl, 1, ?_⟩)
      (ih fun u hu => hl u (List.mem_cons_of_mem v hu))
    · intro u hu; rw [List.mem_singleton.mp hu]; exact hl v List.mem_cons_self
    · rw [augmentationProd_cons, augmentationProd_nil, mul_one, map_one, mul_one]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
