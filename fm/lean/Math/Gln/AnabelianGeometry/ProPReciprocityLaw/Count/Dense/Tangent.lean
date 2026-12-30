import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Dense.Logarithm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Dense
open Filter Matrix

variable {l r : ℕ} {K Γ V : Type} [NormedField K] [Group Γ] [DecidableEq V]

lemma exists_common_exponent {F : Filter ℕ} {s : ℕ → ℝ} (hs : Tendsto s F atTop) {ι : Type} [Finite ι]
    {P : ι → ℕ → ℝ → Prop} (h : ∀ i, ∃ Θ : ℕ, ∀ᶠ j in F, P i j (s j ^ Θ))
    (hP : ∀ i j C C', P i j C → C ≤ C' → P i j C') : ∃ Θ : ℕ, ∀ᶠ j in F, ∀ i, P i j (s j ^ Θ) := by
  choose Θ hΘ using h
  obtain ⟨B, hB⟩ := Finite.exists_le Θ
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 hΘ, hs.eventually_ge_atTop 1] with j hj h1 i
  exact hP _ _ _ _ (hj i) (pow_le_pow_right₀ h1 (hB i))

variable (l) in
def IsSpanned (ρ : V → Γ →* Mat r K) (G : Subgroup Γ) (C : ℝ) (X : V → Mat r K) : Prop :=
  ∀ φ : (V → Mat r K) →ₗ[K] K, ∃ Z,
    ((∃ γ ∈ G, Z = fun v => log l (ρ v γ)) ∨ ∃ v, Z = Pi.single v 1) ∧ ‖φ X‖ ≤ C * ‖φ Z‖

variable {ρ : V → Γ →* Mat r K}

section spanned
variable {G : Subgroup Γ} {C C' : ℝ} {X Y : V → Mat r K}

lemma isSpanned_log {γ : Γ} (h : γ ∈ G) : IsSpanned l ρ G 1 fun v => log l (ρ v γ) :=
  fun _ => ⟨_, .inl ⟨γ, h, rfl⟩, by simp⟩

lemma isSpanned_single (v : V) : IsSpanned l ρ G 1 (Pi.single v 1) :=
  fun _ => ⟨_, .inr ⟨v, rfl⟩, by simp⟩

lemma isSpanned_zero : IsSpanned l ρ G C 0 :=
  fun _ => ⟨0, .inl ⟨1, one_mem _, funext fun _ => by simp⟩, by simp⟩

lemma IsSpanned.mono (h : IsSpanned l ρ G C X) (hC : C ≤ C') : IsSpanned l ρ G C' X :=
  fun φ => (h φ).imp fun _ h => ⟨h.1, by grw [h.2, hC]⟩

lemma IsSpanned.smul (h : IsSpanned l ρ G C X) {c : K} (hc : ‖c‖ ≤ C') :
    IsSpanned l ρ G (C * C') (c • X) := fun φ => (h φ).imp fun _ h => ⟨h.1, by
  rw [map_smul, norm_smul, mul_comm C, mul_assoc]
  exact mul_le_mul hc h.2 (norm_nonneg _) ((norm_nonneg _).trans hc)⟩

lemma IsSpanned.of_smul {c : K} (h : IsSpanned l ρ G C (c • X)) (hc : 1 ≤ C' * ‖c‖) :
    IsSpanned l ρ G (C * C') X := by
  have h0 : c ≠ 0 := by rintro rfl; norm_num at hc
  simpa [h0] using h.smul (c := c⁻¹) (C' := C') (by
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)])

variable [IsUltrametricDist K]

lemma IsSpanned.add (h : IsSpanned l ρ G C X) (h' : IsSpanned l ρ G C Y) :
    IsSpanned l ρ G C (X + Y) := fun φ => by
  rw [map_add]
  obtain e | e := le_max_iff.1 (IsUltrametricDist.norm_add_le_max (φ X) (φ Y))
  exacts [(h φ).imp fun _ => .imp_right e.trans, (h' φ).imp fun _ => .imp_right e.trans]

lemma IsSpanned.sub (h : IsSpanned l ρ G C X) (h' : IsSpanned l ρ G C Y) :
    IsSpanned l ρ G C (X - Y) :=
  sub_eq_add_neg X Y ▸ h.add fun φ => by simpa only [map_neg, norm_neg] using h' φ

lemma IsSpanned.sum {ι : Type} [Fintype ι] {X : ι → V → Mat r K} (h : ∀ i, IsSpanned l ρ G C (X i)) :
    IsSpanned l ρ G C (∑ i, X i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) isSpanned_zero fun i _ => h i

end spanned

variable [IsUltrametricDist K] {G : ℕ → Subgroup Γ} {F : Filter ℕ} {s : ℕ → ℝ}

variable (l ρ G) in
def tangent (hs : Tendsto s F atTop) : Submodule K (V → Mat r K) where
  carrier := {X | ∃ Θ : ℕ, ∀ᶠ j in F, IsSpanned l ρ (G j) (s j ^ Θ) X}
  zero_mem' := ⟨0, .of_forall fun _ => isSpanned_zero⟩
  add_mem' := fun ⟨Θ, h⟩ ⟨Θ', h'⟩ => ⟨Θ + Θ', by
    filter_upwards [h, h', hs.eventually_ge_atTop 1] with j h h' h1
    exact (h.mono (pow_le_pow_right₀ h1 le_self_add)).add (h'.mono (pow_le_pow_right₀ h1 le_add_self))⟩
  smul_mem' := fun c _ ⟨Θ, h⟩ => ⟨Θ + 1, by
    filter_upwards [h, hs.eventually_ge_atTop ‖c‖] with j h hc
    exact h.smul hc⟩

variable {hs : Tendsto s F atTop}

lemma single_one_mem_tangent (v : V) : Pi.single v 1 ∈ tangent l ρ G hs :=
  ⟨0, .of_forall fun _ => isSpanned_single v⟩

lemma exists_uniform [Fintype V] {J : Set V} (h : ∀ v ∈ J, ∀ Y, Pi.single v Y ∈ tangent l ρ G hs) :
    ∃ Θ : ℕ, ∀ᶠ j in F, ∀ X : V → Mat r K, (∀ v ∉ J, X v = 0) → (∀ v ∈ J, ∀ a b, ‖X v a b‖ ≤ s j) →
      IsSpanned l ρ (G j) (s j ^ Θ) X := by
  obtain ⟨Θ, hΘ⟩ := exists_common_exponent hs
    (P := fun (w : J × Fin r × Fin r) j C => IsSpanned l ρ (G j) C (Pi.single w.1.val (single w.2.1 w.2.2 1)))
    (fun w => h _ w.1.2 _) fun _ _ _ _ => .mono
  refine ⟨Θ + 1, hΘ.mono fun j hj X h0 hX => Finset.univ_sum_single X ▸ .sum fun v => ?_⟩
  by_cases hv : v ∈ J
  · rw [matrix_eq_sum_single (X v), ← LinearMap.single_apply K]
    simp only [map_sum]
    refine .sum fun a => .sum fun b => ?_
    simpa [← Pi.single_smul, pow_succ] using (hj (⟨v, hv⟩, a, b)).smul (hX v hv a b)
  · simpa [h0 v hv] using isSpanned_zero

end MainClauses.AnabelianReciprocity.ProP.Count.Dense
