import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.IteratedIntegralBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.RootedForest
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.LabelledConfigurationBounds ArtinGalois.LabelledConfigurationBounds.Dg
variable {m r n : ℕ} (d : Dg m r n)

def car : Fin r ⊕ Fin n → Fin m := Sum.elim d.cL d.cM
def HasSrc (S : Set (Fin m)) : Prop := ∃ b ∈ S, b ∈ d.MarkedVertices
def IsLegPairIn (S : Set (Fin m)) (x : (Fin r ⊕ Fin n) × (Fin r ⊕ Fin n)) : Prop :=
  x.1 ≠ x.2 ∧ car d x.1 ∈ S ∧ car d x.2 ∈ S
def srcPt (S : Set (Fin m)) (a : Fin m) : Fin m := if h : HasSrc d S then Classical.choose h else a
def sel {α : Type*} (x : α × α) (b : Fin 4) : α := if b.val < 2 then x.1 else x.2
def legPairRoot (S : Set (Fin m)) (b : Fin 4) (a : Fin m) : Fin m :=
  if h : ∃ x, IsLegPairIn d S x then car d (sel (Classical.choose h) b) else a
def componentRoot (β : Set (Fin m) → Fin 4) (a : Fin m) : Fin m :=
  if HasSrc d (d.comp a) then srcPt d (d.comp a) a else legPairRoot d (d.comp a) (β (d.comp a)) a

variable {d}

theorem legs_pair (hR : d.Rest) (a : Fin m) (hs : ¬ HasSrc d (d.comp a)) : ∃ x, IsLegPairIn d (d.comp a) x := by
  rcases hR a with h | h
  · exact absurd h hs
  unfold legs at h
  by_cases hA : 1 < {l | d.cL l ∈ d.comp a}.ncard
  · obtain ⟨l₁, l₂, h1, h2, hne⟩ := (Set.one_lt_ncard_iff).1 hA
    exact ⟨(Sum.inl l₁, Sum.inl l₂), by simpa using hne, h1, h2⟩
  by_cases hC : 1 < {k | d.cM k ∈ d.comp a}.ncard
  · obtain ⟨k₁, k₂, h1, h2, hne⟩ := (Set.one_lt_ncard_iff).1 hC
    exact ⟨(Sum.inr k₁, Sum.inr k₂), by simpa using hne, h1, h2⟩
  have hA1 : {l | d.cL l ∈ d.comp a}.ncard ≠ 0 := by omega
  have hC1 : {k | d.cM k ∈ d.comp a}.ncard ≠ 0 := by omega
  obtain ⟨l, hl⟩ := Set.nonempty_of_ncard_ne_zero hA1
  obtain ⟨k, hk⟩ := Set.nonempty_of_ncard_ne_zero hC1
  exact ⟨(Sum.inl l, Sum.inr k), Sum.inl_ne_inr, hl, hk⟩

theorem roots_componentRoot (hR : d.Rest) (β : Set (Fin m) → Fin 4) : Roots d (componentRoot d β) := by
  constructor
  · intro a
    by_cases h1 : HasSrc d (d.comp a)
    · simp only [componentRoot, if_pos h1, srcPt, dif_pos h1]; exact (Classical.choose_spec h1).1
    · simp only [componentRoot, if_neg h1, legPairRoot]
      split_ifs with h2
      · have hs := Classical.choose_spec h2
        unfold sel; split_ifs
        · exact hs.2.1
        · exact hs.2.2
      · exact comp_self' d a
  · intro a b hb
    have hc : d.comp b = d.comp a := comp_eq' d hb
    unfold componentRoot; rw [hc]
    by_cases h1 : HasSrc d (d.comp a)
    · simp only [if_pos h1, srcPt, dif_pos h1]
    · obtain hx := legs_pair hR a h1
      simp only [if_neg h1, legPairRoot, dif_pos hx]

section pointwise
variable {X : Type*}

theorem prod_le_sub {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) : ∏ i, f i ≤ (∏ i ∈ s, f i) * B ^ Fintype.card ι := by
  rw [← Finset.prod_sdiff (Finset.subset_univ s), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (hf i).1)
  refine (Finset.prod_le_prod₀ (fun i _ => (hf i).1) (fun i _ => (hf i).2)).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ hB (by simpa using Finset.card_le_univ (Finset.univ \ s))

variable (d) (u v : Fin r ⊕ Fin n → X → ℝ)
def ChosenHalfLegSquare (S : Set (Fin m)) (b : Fin 4) (ζ : X) : ℝ :=
  if h : ∃ x, IsLegPairIn d S x then (if b.val % 2 = 0 then u (sel (Classical.choose h) b) ζ ^ 2
    else v (sel (Classical.choose h) b) ζ ^ 2) else 0
def ChosenHalfLegSquareAtCarrier (S : Set (Fin m)) (b : Fin 4) (ξ : Fin m → X) : ℝ :=
  if h : ∃ x, IsLegPairIn d S x then ChosenHalfLegSquare d u v S b (ξ (car d (sel (Classical.choose h) b))) else 0
def SL : Finset (Set (Fin m)) := Finset.univ.filter fun S => (∃ a, S = d.comp a) ∧ ¬ HasSrc d S

variable {d u v}

theorem zero_le_Zr (S : Set (Fin m)) (b : Fin 4) (ζ : X) : 0 ≤ ChosenHalfLegSquare d u v S b ζ := by
  unfold ChosenHalfLegSquare; split_ifs <;> positivity

theorem zero_le_Zc (S : Set (Fin m)) (b : Fin 4) (ξ : Fin m → X) : 0 ≤ ChosenHalfLegSquareAtCarrier d u v S b ξ := by
  unfold ChosenHalfLegSquareAtCarrier; split_ifs
  · exact zero_le_Zr _ _ _
  · exact le_rfl

theorem SL_pair (hR : d.Rest) {S : Set (Fin m)} (hS : S ∈ SL d) : ∃ x, IsLegPairIn d S x := by
  simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  obtain ⟨⟨a, rfl⟩, hs⟩ := hS
  exact legs_pair hR a hs

theorem legs_le (hR : d.Rest) (ℓ : Fin r ⊕ Fin n → X → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hl : ∀ j ζ, 0 ≤ ℓ j ζ ∧ ℓ j ζ ≤ B) (ξ : Fin m → X) :
    ∏ j, ℓ j (ξ (car d j)) ≤ (∏ S ∈ SL d, if h : ∃ x, IsLegPairIn d S x then
      ℓ (Classical.choose h).1 (ξ (car d (Classical.choose h).1)) * ℓ (Classical.choose h).2 (ξ (car d (Classical.choose h).2))
      else 1) * B ^ (r + n) := by
  set Ch : Finset (Fin r ⊕ Fin n) := (SL d).biUnion fun S =>
    if h : ∃ x, IsLegPairIn d S x then {(Classical.choose h).1, (Classical.choose h).2} else ∅
  have h1 := prod_le_sub Ch (fun j => ℓ j (ξ (car d j))) B hB (fun j => hl _ _)
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun S hS => ?_
    obtain hx := SL_pair hR hS
    simp only [dif_pos hx]
    rw [Finset.prod_pair (Classical.choose_spec hx).1]
  · intro S hS S' hS' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain hx := SL_pair hR hS
    obtain hx' := SL_pair hR hS'
    simp only [dif_pos hx, dif_pos hx', Finset.mem_insert, Finset.mem_singleton] at hj hj'
    have m1 : car d j ∈ S := by
      rcases hj with rfl | rfl
      · exact (Classical.choose_spec hx).2.1
      · exact (Classical.choose_spec hx).2.2
    have m2 : car d j ∈ S' := by
      rcases hj' with rfl | rfl
      · exact (Classical.choose_spec hx').2.1
      · exact (Classical.choose_spec hx').2.2
    simp only [SL, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS hS'
    obtain ⟨⟨a, rfl⟩, -⟩ := hS
    obtain ⟨⟨a', rfl⟩, -⟩ := hS'
    exact hne ((comp_eq' d m1).symm.trans (comp_eq' d m2))
end pointwise
section pointwise2
variable {X : Type*}

theorem pair_le_Z (ℓ u v : Fin r ⊕ Fin n → X → ℝ)
    (hl : ∀ j ζ, 0 ≤ ℓ j ζ ∧ ℓ j ζ ^ 2 ≤ 2 * (u j ζ ^ 2 + v j ζ ^ 2)) (ξ : Fin m → X)
    {S : Set (Fin m)} (hx : ∃ x, IsLegPairIn d S x) :
    ℓ (Classical.choose hx).1 (ξ (car d (Classical.choose hx).1)) * ℓ (Classical.choose hx).2 (ξ (car d (Classical.choose hx).2))
      ≤ ∑ b : Fin 4, 2 * ChosenHalfLegSquareAtCarrier d u v S b ξ := by
  simp only [ChosenHalfLegSquareAtCarrier, ChosenHalfLegSquare, dif_pos hx, Fin.sum_univ_four, sel]
  norm_num
  set x := Classical.choose hx
  obtain ⟨a1, b1⟩ := hl x.1 (ξ (car d x.1))
  obtain ⟨a2, b2⟩ := hl x.2 (ξ (car d x.2))
  nlinarith [sq_nonneg (ℓ x.1 (ξ (car d x.1)) - ℓ x.2 (ξ (car d x.2))), mul_nonneg a1 a2]

theorem beta_expand {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → Fin 4 → ℝ) (hf : ∀ i b, 0 ≤ f i b) :
    ∏ i ∈ s, ∑ b, f i b ≤ ∑ β : ι → Fin 4, ∏ i ∈ s, f i (β i) := by
  set g : ι → Fin 4 → ℝ := fun i b => if i ∈ s then f i b else if b = 0 then 1 else 0
  have e1 : ∏ i ∈ s, ∑ b, f i b = ∏ i, ∑ b, g i b := by
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [g, hi]
    · intro i _ hi
      simp [g, hi]
  rw [e1, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_le_sum fun β _ => ?_
  have hg : ∀ i, 0 ≤ g i (β i) := fun i => by
    simp only [g]; split_ifs <;> first | exact hf _ _ | norm_num
  rw [← Finset.prod_sdiff (Finset.subset_univ s)]
  have e2 : ∏ i ∈ s, g i (β i) = ∏ i ∈ s, f i (β i) := Finset.prod_congr rfl fun i hi => by simp [g, hi]
  rw [e2]
  have h3 : ∏ i ∈ Finset.univ \ s, g i (β i) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ => hg i) fun i hi => ?_
    have hi' : i ∉ s := (Finset.mem_sdiff.1 hi).2
    simp only [g, if_neg hi']; split_ifs <;> norm_num
  calc (∏ i ∈ Finset.univ \ s, g i (β i)) * ∏ i ∈ s, f i (β i) ≤ 1 * ∏ i ∈ s, f i (β i) :=
        mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun i _ => hf _ _)
    _ = _ := one_mul _
end pointwise2
end ArtinGaloisProofs.A6Rest
