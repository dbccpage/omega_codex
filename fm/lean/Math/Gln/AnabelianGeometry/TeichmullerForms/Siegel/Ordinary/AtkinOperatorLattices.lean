import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Ordinary.HermiteLatticeFiniteness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
open Matrix Submodule

theorem indicator_biUnion_mem_span {α β : Type*} {F : Set β} (S : β → Set α) (hF : F.Finite)
    (h : ∀ a ∈ F, ∀ b ∈ F, ∃ c ∈ F, S c = S a ∩ S b) :
    (⋃ a ∈ F, S a).indicator 1 ∈ span ℂ ((fun a => (S a).indicator (1 : α → ℂ)) '' F) := by
  set V := span ℂ ((fun a => (S a).indicator (1 : α → ℂ)) '' F)
  have hV : V * V ≤ V := by
    refine (span_mul_span _ _ _).trans_le (span_mono ?_)
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨c, hc, he⟩ := h a ha b hb
    exact ⟨c, hc, by simp only [he, Set.inter_indicator_one]⟩
  refine Set.Finite.induction_on_subset (motive := fun s _ => (⋃ a ∈ s, S a).indicator 1 ∈ V) F hF
    (by simp [← Pi.zero_def]) fun {a s} ha _ _ ih => ?_
  have : (S a).indicator 1 ∈ V := subset_span ⟨a, ha, rfl⟩
  rw [Set.biUnion_insert, eq_sub_of_add_eq (Set.indicator_union_add_inter (1 : α → ℂ) (S a) (⋃ a ∈ s, S a)),
    Set.inter_indicator_one]
  exact sub_mem (add_mem this ih) (hV (mul_mem_mul this ih))

variable {ι : Type} [Fintype ι] {p : ℕ} {L M : Submodule ℤ (ι → ℝ)}

structure IsNeighbour (p : ℕ) (L M : Submodule ℤ (ι → ℝ)) : Prop where
  integral : ∀ x ∈ M, ∀ y ∈ M, x ⬝ᵥ y ∈ (⊥ : Subring ℝ)
  dual : ∀ x, (∀ y ∈ L, x ⬝ᵥ y ∈ (⊥ : Subring ℝ)) → (p : ℝ) • x ∈ M
  smul_mem : ∀ x ∈ M, (p : ℝ) • x ∈ L

theorem IsNeighbour.denominator (hM : IsNeighbour p L M) {N : ℤ}
    (hN : ∀ x ∈ L, ∀ i, N * x i ∈ (⊥ : Subring ℝ)) : ∀ x ∈ M, ∀ i, (N * p : ℤ) * x i ∈ (⊥ : Subring ℝ) :=
  fun x hx i => by simpa [mul_assoc] using hN _ (hM.smul_mem x hx) i

theorem IsNeighbour.hasLevel (hM : IsNeighbour p L M) (hp : p ≠ 0) (h : HasLevel (p ^ 2) L) :
    HasLevel (p ^ 2) M where
  integral := hM.integral
  dual x hx := by
    simpa [sq, mul_smul] using hM.dual ((p : ℝ) • x) fun y hy => by
      simpa using hx _ (hM.dual y (h.integral y hy))
  rational := let ⟨N, h0, hN⟩ := h.rational; ⟨N * p, by positivity, hM.denominator hN⟩

theorem HasLevel.finite_neighbours (h : HasLevel (p ^ 2) L) (hp : p ≠ 0) : {M | IsNeighbour p L M}.Finite :=
  let ⟨N, h0, hN⟩ := h.rational
  (finite_between (M := (p ^ 2 : ℕ) * (N * p)) (N := N * p) (by positivity) (by positivity)).subset
    fun _ hM => ⟨(IsNeighbour.hasLevel hM hp h).mul_mem (hM.denominator hN), hM.denominator hN⟩

variable {n : Type}

def tuples (L : Submodule ℤ (ι → ℝ)) : Set (n → ι → ℝ) := {X | ∀ i, X i ∈ L}

def integralGram : Set (n → ι → ℝ) := {X | ∀ i j, X i ⬝ᵥ X j ∈ (⊥ : Subring ℝ)}

def withDenominator (N : ℝ) : Set (n → ι → ℝ) := {X | ∀ i a, N * X i a ∈ (⊥ : Subring ℝ)}

theorem HasLevel.biUnion_neighbours (h : HasLevel (p ^ 2) L) :
    ⋃ M ∈ {M | IsNeighbour p L M}, tuples (n := n) M = integralGram ∩ ((p : ℝ) • ·) ⁻¹' tuples L := by
  refine subset_antisymm (Set.iUnion₂_subset fun M hM X hX =>
    ⟨fun i j => hM.integral _ (hX i) _ (hX j), fun i => hM.smul_mem _ (hX i)⟩) fun X ⟨hG, hX⟩ => ?_
  let S := Set.range X ∪ ((p : ℝ) • ·) '' {x | ∀ y ∈ L, x ⬝ᵥ y ∈ (⊥ : Subring ℝ)}
  have hS : ∀ x ∈ S, (p : ℝ) • x ∈ L := by
    rintro _ (⟨i, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hX i
    · simpa [sq, mul_smul] using h.dual x hx
  refine Set.mem_biUnion (x := span ℤ S) ⟨fun x hx y hy => ?_, fun x hx => subset_span (.inr ⟨x, hx, rfl⟩),
    fun x hx => span_le (s := S) (p := L.comap (DistribSMul.toLinearMap ℤ (ι → ℝ) (p : ℝ))).2 hS hx⟩
    fun i => subset_span (.inl ⟨i, rfl⟩)
  induction hx, hy using span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ | ⟨x, hx, rfl⟩ := hx
    · obtain ⟨j, rfl⟩ | ⟨y, hy, rfl⟩ := hy
      · exact hG i j
      · simpa [dotProduct_comm y] using hy _ (hX i)
    · simpa using hx _ (hS y hy)
  | zero_left | zero_right => simp
  | add_left _ _ _ _ _ _ h h' | add_right _ _ _ _ _ _ h h' => simpa using add_mem h h'
  | smul_left k _ _ _ _ h => rw [smul_dotProduct]; exact zsmul_mem h k
  | smul_right k _ _ _ _ h => rw [dotProduct_smul]; exact zsmul_mem h k

variable (n ι) in
def levelSpan (q : ℕ) : Submodule ℂ ((n → ι → ℝ) → ℂ) :=
  span ℂ ((fun L => (tuples L).indicator 1) '' {L | HasLevel q L})

theorem indicator_comp_smul_mem (hp : p ≠ 0) {φ : (n → ι → ℝ) → ℂ} (hφ : φ ∈ levelSpan ι n (p ^ 2)) :
    integralGram.indicator 1 * φ ∘ ((p : ℝ) • ·) ∈ levelSpan ι n (p ^ 2) := by
  refine span_le (p := (levelSpan ι n (p ^ 2)).comap (LinearMap.mulLeft ℂ (integralGram.indicator 1) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun X : n → ι → ℝ => (p : ℝ) • X)).2 ?_ hφ
  rintro _ ⟨L, h : HasLevel _ L, rfl⟩
  have := indicator_biUnion_mem_span (tuples (n := n)) (h.finite_neighbours hp) fun M hM M' hM' =>
    ⟨M ⊓ M', ⟨fun x hx y hy => hM.integral x hx.1 y hy.1, fun x hx => ⟨hM.dual x hx, hM'.dual x hx⟩,
      fun x hx => hM.smul_mem x hx.1⟩, Set.ext fun _ => forall_and⟩
  rw [h.biUnion_neighbours, Set.inter_indicator_one] at this
  exact span_mono (Set.image_mono fun M hM => IsNeighbour.hasLevel hM hp h) this

theorem indicator_mem_levelSpan (hp : p ≠ 0) (k : ℕ) :
    (integralGram ∩ withDenominator (p ^ k)).indicator 1 ∈ levelSpan ι n (p ^ 2) := by
  classical
  induction k with
  | zero =>
    let L : Submodule ℤ (ι → ℝ) := .pi .univ fun _ => (⊥ : Subring ℝ).toAddSubgroup.toIntSubmodule
    have hL {x} : x ∈ L ↔ ∀ a, x a ∈ (⊥ : Subring ℝ) := ⟨fun h a => h a trivial, fun h a _ => h a⟩
    have h : HasLevel (p ^ 2) L :=
      ⟨fun x hx y hy => sum_mem fun a _ => mul_mem (hL.1 hx a) (hL.1 hy a),
        fun x hx => hL.2 fun a => mul_mem (natCast_mem _ _) <| by
          simpa using hx (Pi.single a 1) (hL.2 fun b => by by_cases hb : b = a <;> simp [hb]),
        1, one_ne_zero, by simp [hL]⟩
    have : withDenominator (n := n) (p ^ 0) = tuples L := by simp [withDenominator, tuples, hL]
    rw [this, Set.inter_eq_right.2
      (show tuples (n := n) L ⊆ integralGram from fun X hX i j => h.integral _ (hX i) _ (hX j))]
    exact subset_span ⟨L, h, rfl⟩
  | succ k ih =>
    have : (integralGram ∩ withDenominator (p ^ (k + 1)) : Set (n → ι → ℝ)) =
        integralGram ∩ ((p : ℝ) • ·) ⁻¹' (integralGram ∩ withDenominator (p ^ k)) := by
      refine Set.ext fun X => and_congr_right fun hX => ?_
      have : (p : ℝ) • X ∈ integralGram := fun i j => by
        simpa using mul_mem (natCast_mem _ p) (mul_mem (natCast_mem _ p) (hX i j))
      simp [this, withDenominator, pow_succ, mul_assoc]
    rw [this, Set.inter_indicator_one]
    exact indicator_comp_smul_mem hp ih

end MainClauses.AnabelianReciprocity.Forms.Siegel.Ordinary
