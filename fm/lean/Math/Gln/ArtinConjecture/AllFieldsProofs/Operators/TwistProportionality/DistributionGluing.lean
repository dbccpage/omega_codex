import Gln.ArtinConjecture.AllFieldsProofs.Operators.TwistProportionality.FiniteLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)

attribute [local instance] quotFintype
variable {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [CommRing B]

def Additive (κ : Set Z → B) : Prop :=
  ∀ U U', IsCompact U → IsOpen U → IsCompact U' → IsOpen U' → Disjoint U U' → κ (U ∪ U') = κ U + κ U'

theorem additive_empty {κ : Set Z → B} (h : Additive κ) : κ ∅ = 0 := by
  have := h ∅ ∅ isCompact_empty isOpen_empty isCompact_empty isOpen_empty (Set.disjoint_empty _)
  rwa [Set.union_empty, left_eq_add] at this

theorem coset_compact (W : OpenSubgroup Z) (c : Z ⧸ (W : Subgroup Z)) :
    IsCompact ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) ∧ IsOpen ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) :=
  ⟨(coset_isClopen W c).1.isCompact, (coset_isClopen W c).2⟩

theorem additive_union {κ : Set Z → B} (h : Additive κ) (W : OpenSubgroup Z) (s : Finset (Z ⧸ (W : Subgroup Z))) :
    κ (⋃ c ∈ s, (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) = ∑ c ∈ s, κ ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) ∧
      IsCompact (⋃ c ∈ s, (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) ∧ IsOpen (⋃ c ∈ s, (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) := by
  induction s using Finset.induction_on with
  | empty => simp [additive_empty h]
  | insert c s hc ih =>
    obtain ⟨e, hcs, hos⟩ := ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert hc]
    have hd : Disjoint ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) (⋃ d ∈ s, (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {d}) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨d, hd, hzd⟩ := Set.mem_iUnion₂.1 hz'
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz hzd
      exact hc (hz ▸ hzd ▸ hd)
    refine ⟨?_, (coset_compact W c).1.union hcs, (coset_compact W c).2.union hos⟩
    rw [h _ _ (coset_compact W c).1 (coset_compact W c).2 hcs hos hd, e]

theorem additive_inv {κ : Set Z → B} (h : Additive κ) (W : OpenSubgroup Z) {A : Set Z} (hA : ∀ z ∈ A, ∀ w ∈ W, z * w ∈ A) :
    κ A = ∑ c : Z ⧸ (W : Subgroup Z), if (Quotient.out c : Z) ∈ A then κ ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) else 0 := by
  have hA' : A = ⋃ c ∈ Finset.univ.filter (fun c : Z ⧸ (W : Subgroup Z) => (Quotient.out c : Z) ∈ A),
      (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (W : Subgroup Z) z
    constructor
    · intro hz
      exact ⟨_, by rw [hw]; exact hA z hz w w.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have := hA _ hc _ (W.inv_mem w.2)
      rwa [hw, mul_inv_cancel_right] at this
  conv_lhs => rw [hA']
  rw [(additive_union h W _).1, Finset.sum_filter]

theorem additive_integ {κ : Set Z → B} (h : Additive κ) (W : OpenSubgroup Z) {φ : Z → B} (hφ : ∀ z, ∀ w ∈ W, φ (z * w) = φ z) :
    ∑ᶠ b : B, κ (φ ⁻¹' {b}) • b = ∑ c : Z ⧸ (W : Subgroup Z), κ ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) * φ (Quotient.out c) := by
  set s := Finset.univ.image fun c : Z ⧸ (W : Subgroup Z) => φ (Quotient.out c)
  have hrep : ∀ z : Z, φ (Quotient.out (z : Z ⧸ (W : Subgroup Z))) = φ z := fun z => by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (W : Subgroup Z) z
    rw [hw, hφ z w w.2]
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
  · have hpre : ∀ b, κ (φ ⁻¹' {b}) = ∑ c : Z ⧸ (W : Subgroup Z), if φ (Quotient.out c) = b then κ ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) else 0 := by
      intro b
      rw [additive_inv h W (A := φ ⁻¹' {b}) (fun z hz w hw => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢; rw [hφ z w hw, hz])]
      rfl
    simp_rw [hpre, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq s (φ (Quotient.out c)), if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  · intro b hb
    rw [Function.mem_support] at hb
    by_contra hbs
    apply hb
    have : φ ⁻¹' {b} = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hbs (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_univ _, (hrep z).trans hz⟩))
    rw [this, additive_empty h, zero_smul]

end ArtinAllFieldsProofs.GroupRingCharacterSeparation

namespace ArtinAllFieldsProofs.GroupRingCharacterSeparation
open ArtinSoluble.L.Loc (Z2)
open ArtinSoluble.L.Loc (IsCc)

attribute [local instance] quotFintype
variable {Z X ι B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z] [CommRing B] [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X]

theorem mem_iff_of_inv {W : OpenSubgroup Z} {U : Set Z} (hU : ∀ z ∈ U, ∀ w ∈ W, z * w ∈ U) {a b : Z}
    (h : (a : Z ⧸ (W : Subgroup Z)) = b) : a ∈ U ↔ b ∈ U := by
  have hw := QuotientGroup.eq.1 h
  constructor
  · intro ha; have := hU a ha _ hw; rwa [mul_inv_cancel_left] at this
  · intro hb; have := hU b hb _ (W.inv_mem hw); rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this

theorem dist_of_good (m m' : (X → B) → ι → B) (hgood : ∀ W : OpenSubgroup Z, ∃! k, IsGood W m m' k) :
    ∃! κ : Set Z → B, Additive κ ∧ (∀ U, ¬ IsClopen U → κ U = 0) ∧
      ∀ f : X → B, IsCc f → ∀ i, m' f i = ∑ᶠ w : B, κ ((fun z => m (fun x => f (z • x)) i) ⁻¹' {w}) • w := by
  choose kk hkk using fun W => (hgood W).exists
  have huniq : ∀ W k, IsGood W m m' k → k = kk W := fun W k hk => (hgood W).unique hk (hkk W)
  have htrans : ∀ (W W' : OpenSubgroup Z), W ≤ W' → ∀ c' : Z ⧸ (W' : Subgroup Z), kk W' c' =
      ∑ c ∈ Finset.univ.filter (fun c : Z ⧸ (W : Subgroup Z) => ((Quotient.out c : Z) : Z ⧸ (W' : Subgroup Z)) = c'), kk W c := by
    intro W W' hWW'
    have hg : IsGood W' m m' fun c' => ∑ c ∈ Finset.univ.filter (fun c : Z ⧸ (W : Subgroup Z) =>
        ((Quotient.out c : Z) : Z ⧸ (W' : Subgroup Z)) = c'), kk W c := by
      intro g hg hgi i
      have hgi' : IsFixedByOpenSubgroup₂ W g := fun z hz => hgi z (hWW' hz)
      rw [hkk W g hg hgi' i, ← Finset.sum_fiberwise Finset.univ (fun c : Z ⧸ (W : Subgroup Z) => ((Quotient.out c : Z) : Z ⧸ (W' : Subgroup Z)))]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [translate_eq_of_isFixedByOpenSubgroup hgi (a := Quotient.out c) (b := Quotient.out c') ((Finset.mem_filter.1 hc).2.trans (QuotientGroup.out_eq' c').symm)]
    intro c'
    rw [← huniq W' _ hg]
  let val : OpenSubgroup Z → Set Z → B := fun W U => ∑ c : Z ⧸ (W : Subgroup Z), if (Quotient.out c : Z) ∈ U then kk W c else 0
  have hval_le : ∀ W W' : OpenSubgroup Z, W ≤ W' → ∀ U : Set Z, (∀ z ∈ U, ∀ w ∈ W', z * w ∈ U) → val W U = val W' U := by
    intro W W' hWW' U hU
    simp only [val]
    rw [← Finset.sum_fiberwise Finset.univ (fun c : Z ⧸ (W : Subgroup Z) => ((Quotient.out c : Z) : Z ⧸ (W' : Subgroup Z)))]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [htrans W W' hWW' c']
    by_cases h : (Quotient.out c' : Z) ∈ U
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun c hc =>
        if_pos ((mem_iff_of_inv hU ((Finset.mem_filter.1 hc).2.trans (QuotientGroup.out_eq' c').symm)).2 h)
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun c hc =>
        if_neg fun h' => h ((mem_iff_of_inv hU ((Finset.mem_filter.1 hc).2.trans (QuotientGroup.out_eq' c').symm)).1 h')
  have hval : ∀ (W1 W2 : OpenSubgroup Z) (U : Set Z), (∀ z ∈ U, ∀ w ∈ W1, z * w ∈ U) → (∀ z ∈ U, ∀ w ∈ W2, z * w ∈ U) →
      val W1 U = val W2 U := fun W1 W2 U h1 h2 =>
    (hval_le (W1 ⊓ W2) W1 inf_le_left U h1).symm.trans (hval_le (W1 ⊓ W2) W2 inf_le_right U h2)
  let L : ∀ U : Set Z, IsClopen U → OpenSubgroup Z := fun U h => Classical.choose (exists_openSubgroup_of_isClopen h)
  have hL : ∀ U (h : IsClopen U), ∀ z ∈ U, ∀ w ∈ L U h, z * w ∈ U := fun U h =>
    Classical.choose_spec (exists_openSubgroup_of_isClopen h)
  let κ : Set Z → B := fun U => if h : IsClopen U then val (L U h) U else 0
  have hκ : ∀ U (h : IsClopen U) (W : OpenSubgroup Z), (∀ z ∈ U, ∀ w ∈ W, z * w ∈ U) → κ U = val W U := by
    intro U h W hW
    simp only [κ, dif_pos h]
    exact hval _ _ U (hL U h) hW
  have hadd : Additive κ := by
    intro U U' hUc hUo hU'c hU'o hd
    have hU : IsClopen U := ⟨hUc.isClosed, hUo⟩
    have hU' : IsClopen U' := ⟨hU'c.isClosed, hU'o⟩
    set W := L U hU ⊓ L U' hU'
    have i1 : ∀ z ∈ U, ∀ w ∈ W, z * w ∈ U := fun z hz w hw => hL U hU z hz w (inf_le_left (a := L U hU) hw)
    have i2 : ∀ z ∈ U', ∀ w ∈ W, z * w ∈ U' := fun z hz w hw => hL U' hU' z hz w (inf_le_right (a := L U hU) hw)
    rw [hκ _ (hU.union hU') W (fun z hz w hw => hz.elim (fun h => Or.inl (i1 z h w hw)) fun h => Or.inr (i2 z h w hw)),
      hκ U hU W i1, hκ U' hU' W i2]
    simp only [val]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : (Quotient.out c : Z) ∈ U
    · have h2 : (Quotient.out c : Z) ∉ U' := Set.disjoint_left.1 hd h1
      rw [if_pos (Set.mem_union_left _ h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : (Quotient.out c : Z) ∈ U'
      · rw [if_pos (Set.mem_union_right _ h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2, add_zero]
  have hcinv : ∀ (W : OpenSubgroup Z) (c : Z ⧸ (W : Subgroup Z)),
      ∀ z ∈ (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}, ∀ w ∈ W, z * w ∈ (QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c} := by
    intro W c z hz w hw
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
    rw [← hz, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).2 hw, mul_one]
  have hcoset : ∀ (W : OpenSubgroup Z) (c : Z ⧸ (W : Subgroup Z)), κ ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) = kk W c := by
    intro W c
    rw [hκ _ (coset_isClopen W c) W (hcinv W c)]
    simp only [val, Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.out_eq']
    rw [Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ c)]
  have hφ : ∀ (W : OpenSubgroup Z) (f : X → B), IsFixedByOpenSubgroup₂ W f → ∀ i z, ∀ w ∈ W,
      (fun z => m (fun x => f (z • x)) i) (z * w) = (fun z => m (fun x => f (z • x)) i) z := by
    intro W f hf i z w hw
    simp only
    rw [translate_eq_of_isFixedByOpenSubgroup hf (a := z * w) (b := z) (QuotientGroup.eq.2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact W.inv_mem hw))]
  refine ⟨κ, ⟨hadd, fun U hU => by simp only [κ, dif_neg hU], fun f hf i => ?_⟩, fun κ2 ⟨hadd2, hyp432, hform2⟩ => ?_⟩
  · obtain ⟨W, hW⟩ := exists_openSubgroup_inv (Z := Z) hf
    rw [additive_integ hadd W (hφ W f hW i)]
    simp_rw [hcoset W]
    exact hkk W f hf hW i
  · funext U
    by_cases hU : IsClopen U
    · set W := L U hU
      have hg : IsGood W m m' fun c => κ2 ((QuotientGroup.mk : Z → Z ⧸ (W : Subgroup Z)) ⁻¹' {c}) := by
        intro g hg hgi i
        rw [hform2 g hg i, additive_integ hadd2 W (hφ W g hgi i)]
      have hk := huniq W _ hg
      rw [additive_inv hadd2 W (hL U hU), hκ U hU W (hL U hU)]
      simp only [val]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [congrFun hk c]
    · rw [hyp432 U hU]; simp only [κ, dif_neg hU]

end ArtinAllFieldsProofs.GroupRingCharacterSeparation
