import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.FibreUniformizers

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mapDomain_apply_eq_sum_filter {α β : Type} (rp : α → β) (Z : α →₀ ℤ) (y : β) :
    Finsupp.mapDomain rp Z y = ∑ W ∈ Z.support with rp W = y, Z W := by
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
  simp only [Finsupp.single_apply]

theorem zpow_finset_sum_of_ne_zero {Ω ι : Type} [Field Ω] (a : Ω) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

theorem sg_eq_sg_mapDomain_mul_neg_one_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (Φ Ψ Φ₁ : C.Frm)
    (hΨlt : ∀ a b, Ψ.lt a b ↔ Φ.lt (rp a) (rp b) ∨ (rp a = rp b ∧ Φ.lt a b))
    (hΦ₁lt : ∀ a b, Φ₁.lt a b ↔ Φ.lt a b) (Z : C.Dv) (x : C.CurvePlace₂) :
    Cv.sg Ψ Z x = Cv.sg Φ₁ (Finsupp.mapDomain rp Z) (rp x) *
      (-1 : Ω) ^ (∑ W ∈ Z.support with (rp W = rp x ∧ Φ.lt W x), Z W) := by
  have := Φ.strictTotalOrder
  unfold Cv.sg
  have e1 : Z.support.filter (fun W => Ψ.lt W x) =
      Z.support.filter (fun W => Φ.lt (rp W) (rp x)) ∪
        Z.support.filter (fun W => rp W = rp x ∧ Φ.lt W x) := by
    ext W; simp only [Finset.mem_filter, Finset.mem_union, hΨlt]; tauto
  have disj : Disjoint (Z.support.filter (fun W => Φ.lt (rp W) (rp x)))
      (Z.support.filter (fun W => rp W = rp x ∧ Φ.lt W x)) := by
    rw [Finset.disjoint_filter]
    intro W _ h1 h2
    rw [h2.1] at h1
    exact irrefl_of Φ.lt _ h1
  rw [e1, Finset.sum_union disj, zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
  congr 2
  set t := (Z.support.image rp).filter (fun y' => Φ.lt y' (rp x)) with ht
  have hmaps : ∀ W ∈ Z.support.filter (fun W => Φ.lt (rp W) (rp x)), rp W ∈ t := by
    intro W hW
    rw [Finset.mem_filter] at hW
    rw [ht, Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem rp hW.1, hW.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsub : (Finsupp.mapDomain rp Z).support.filter (fun y' => Φ₁.lt y' (rp x)) ⊆ t := by
    intro y' hy'
    rw [Finset.mem_filter, hΦ₁lt] at hy'
    rw [ht, Finset.mem_filter]
    exact ⟨Finsupp.mapDomain_support hy'.1, hy'.2⟩
  rw [← Finset.sum_subset hsub ?_]
  · apply Finset.sum_congr rfl
    intro y' hy'
    rw [Finset.mem_filter, hΦ₁lt] at hy'
    rw [mapDomain_apply_eq_sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext W
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h3]; exact hy'.2, h3⟩
  · intro y' hy' hn
    rw [ht, Finset.mem_filter] at hy'
    have : y' ∉ (Finsupp.mapDomain rp Z).support := by
      intro hs; apply hn; rw [Finset.mem_filter, hΦ₁lt]; exact ⟨hs, hy'.2⟩
    have h0 := Finsupp.notMem_support_iff.1 this
    rw [mapDomain_apply_eq_sum_filter] at h0
    rw [← h0, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext W
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [h3]; exact hy'.2, h3⟩

def QuadraticFactorPairValue {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (lt : C.CurvePlace₂ → C.CurvePlace₂ → Prop) (T : C.CurvePlace₂ → C.F) (x W : C.CurvePlace₂) : Ω :=
  if rp W = rp x ∧ W ≠ x then
    (if lt x W then C.vl x (T (rp x)) - C.vl W (T (rp x)) else C.vl W (T (rp x)) - C.vl x (T (rp x)))
  else 1

theorem quadraticFactorPairValue_symm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (lt : C.CurvePlace₂ → C.CurvePlace₂ → Prop) [IsStrictTotalOrder C.CurvePlace₂ lt] (T : C.CurvePlace₂ → C.F)
    (x W : C.CurvePlace₂) : QuadraticFactorPairValue C rp lt T x W = QuadraticFactorPairValue C rp lt T W x := by
  unfold QuadraticFactorPairValue
  by_cases h : rp W = rp x ∧ W ≠ x
  · have h' : rp x = rp W ∧ x ≠ W := ⟨h.1.symm, Ne.symm h.2⟩
    rw [if_pos h, if_pos h', h.1]
    by_cases hl : lt x W
    · rw [if_pos hl, if_neg (asymm_of lt hl)]
    · have hl' : lt W x := by
        rcases trichotomous_of lt x W with e | e | e
        · exact absurd e hl
        · exact absurd e.symm h.2
        · exact e
      rw [if_neg hl, if_pos hl']
  · have h' : ¬ (rp x = rp W ∧ x ≠ W) := fun h' => h ⟨h'.1.symm, Ne.symm h'.2⟩
    rw [if_neg h, if_neg h']

theorem quadraticFactorPairValue_ne {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (lt : C.CurvePlace₂ → C.CurvePlace₂ → Prop) (T : C.CurvePlace₂ → C.F)
    (hinj : ∀ x W : C.CurvePlace₂, rp W = rp x → C.vl W (T (rp x)) = C.vl x (T (rp x)) → W = x)
    (x W : C.CurvePlace₂) : QuadraticFactorPairValue C rp lt T x W ≠ 0 := by
  unfold QuadraticFactorPairValue
  by_cases h : rp W = rp x ∧ W ≠ x
  · rw [if_pos h]
    split_ifs
    · intro e; exact h.2 (hinj x W h.1 (sub_eq_zero.1 e).symm)
    · intro e; exact h.2 (hinj x W h.1 (sub_eq_zero.1 e))
  · rw [if_neg h]; exact one_ne_zero

theorem prod_fibre_difference_zpow_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (lt : C.CurvePlace₂ → C.CurvePlace₂ → Prop) [IsStrictTotalOrder C.CurvePlace₂ lt] (T : C.CurvePlace₂ → C.F)
    (Z : C.Dv) (x : C.CurvePlace₂) :
    ∏ W ∈ Z.support, QuadraticFactorPairValue C rp lt T x W ^ Z W =
      (∏ W ∈ Z.support, (if rp W = rp x ∧ W ≠ x then
          C.vl x (T (rp x)) - C.vl W (T (rp x)) else 1) ^ Z W) *
        (-1 : Ω) ^ (∑ W ∈ Z.support with (rp W = rp x ∧ lt W x), Z W) := by
  rw [zpow_finset_sum_of_ne_zero _ (neg_ne_zero.2 one_ne_zero), Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro W _
  unfold QuadraticFactorPairValue
  by_cases h : rp W = rp x ∧ W ≠ x
  · rw [if_pos h, if_pos h]
    by_cases hl : lt x W
    · have hn : ¬ (rp W = rp x ∧ lt W x) := fun h' => asymm_of lt hl h'.2
      rw [if_pos hl, if_neg hn, mul_one]
    · have hl' : lt W x := by
        rcases trichotomous_of lt x W with e | e | e
        · exact absurd e hl
        · exact absurd e.symm h.2
        · exact e
      rw [if_neg hl, if_pos ⟨h.1, hl'⟩]
      rw [show C.vl W (T (rp x)) - C.vl x (T (rp x)) =
        (-1) * (C.vl x (T (rp x)) - C.vl W (T (rp x))) by ring, mul_zpow, mul_comm]
  · have hn : ¬ (rp W = rp x ∧ lt W x) := by
      rintro ⟨h1, h2⟩
      have : W = x := by by_contra hne; exact h ⟨h1, hne⟩
      rw [this] at h2; exact irrefl_of lt _ h2
    rw [if_neg h, if_neg h, if_neg hn]; simp

end PadicSections.G.ThetaVarieties
