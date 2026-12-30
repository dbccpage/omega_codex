import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.TwoLegSplit
set_option autoImplicit false
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.LabelledConfigurationBounds ArtinGalois.LabelledConfigurationBounds.Dg
variable {m r n : ℕ} {d : Dg m r n} {X : Type*}

def ForestVertexFactor (hR : d.Rest) (p : Fin m → Fin m → X → X → ℝ) (q : Fin m → X → ℝ) (u v : Fin r ⊕ Fin n → X → ℝ) (w : X → ℝ)
    (β : Set (Fin m) → Fin 4) (a : Fin m) (ξ : Fin m → X) : ℝ :=
  (if componentRoot d β a = a then (if HasSrc d (d.comp a) then q a (ξ a) else 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a))
    else p (edge d (componentRoot d β) (roots_componentRoot hR β) a).1 (edge d (componentRoot d β) (roots_componentRoot hR β) a).2
      (ξ (edge d (componentRoot d β) (roots_componentRoot hR β) a).1) (ξ (edge d (componentRoot d β) (roots_componentRoot hR β) a).2)) * w (ξ a)

theorem integrand_le_prod_forest_factor (hv : d.Valid) (hR : d.Rest) (β : Set (Fin m) → Fin 4) (p : Fin m → Fin m → X → X → ℝ)
    (q : Fin m → X → ℝ) (u v : Fin r ⊕ Fin n → X → ℝ) (w : X → ℝ) (B : ℝ) (hB : 1 ≤ B)
    (hp : ∀ x y ξ η, 0 ≤ p x y ξ η ∧ p x y ξ η ≤ B) (hq : ∀ a ξ, 0 ≤ q a ξ ∧ q a ξ ≤ B) (hw : ∀ ξ, 0 ≤ w ξ)
    (ξ : Fin m → X) :
    (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) *
      (∏ S ∈ SL d, 2 * ChosenHalfLegSquareAtCarrier d u v S (β S) ξ) * ∏ a, w (ξ a) ≤ B ^ (m * m + m) * ∏ a, ForestVertexFactor hR p q u v w β a ξ := by
  set rt := componentRoot d β with hrt
  have hr : Roots d rt := roots_componentRoot hR β
  set e := edge d rt hr
  set NR := Finset.univ.filter fun a => rt a ≠ a
  set RS := Finset.univ.filter fun a => rt a = a ∧ HasSrc d (d.comp a)
  set RL := Finset.univ.filter fun a => rt a = a ∧ ¬ HasSrc d (d.comp a)
  have hpairs : (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) ≤
      (∏ a ∈ NR, p (e a).1 (e a).2 (ξ (e a).1) (ξ (e a).2)) * B ^ (m * m) := by
    have h0 : (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) =
        ∏ z : Fin m × Fin m, if z.1 < z.2 then p z.1 z.2 (ξ z.1) (ξ z.2) else 1 := by
      rw [← Finset.univ_product_univ, Finset.prod_product]
    rw [h0]
    have h1 := prod_le_sub (NR.image e) (fun z : Fin m × Fin m => if z.1 < z.2 then p z.1 z.2 (ξ z.1) (ξ z.2) else 1) B hB
      (fun z => by split_ifs; exacts [hp _ _ _ _, ⟨zero_le_one, hB⟩])
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun a ha => ?_
      have ha' : rt a ≠ a := (Finset.mem_filter.1 ha).2
      rw [if_pos (edge_mem hv hr ha').2]
    · intro a ha b hb hab
      exact edge_inj hr (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 hab
  have hsrc : (∏ a, q a (ξ a)) ≤ (∏ a ∈ RS, q a (ξ a)) * B ^ m := by
    have h1 := prod_le_sub RS (fun a => q a (ξ a)) B hB (fun a => hq _ _)
    simpa using h1
  have hlegs : (∏ S ∈ SL d, 2 * ChosenHalfLegSquareAtCarrier d u v S (β S) ξ) = ∏ a ∈ RL, 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a) := by
    have himg : RL.image d.comp = SL d := by
      ext S
      simp only [Finset.mem_image, RL, SL, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨-, hs⟩, rfl⟩
        exact ⟨⟨a, rfl⟩, hs⟩
      · rintro ⟨⟨b, rfl⟩, hs⟩
        have hmem : rt b ∈ d.comp b := hr.mem b
        have hce : d.comp (rt b) = d.comp b := comp_eq' d hmem
        refine ⟨rt b, ⟨hr.cst b (rt b) hmem, ?_⟩, hce⟩
        rw [hce]; exact hs
    rw [← himg, Finset.prod_image]
    · refine Finset.prod_congr rfl fun a ha => ?_
      obtain ⟨hra, hs⟩ := (Finset.mem_filter.1 ha).2
      have hx := legs_pair hR a hs
      have hroot : car d (sel (Classical.choose hx) (β (d.comp a))) = a := by
        simpa only [hrt, componentRoot, if_neg hs, legPairRoot, dif_pos hx] using hra
      simp only [ChosenHalfLegSquareAtCarrier, dif_pos hx, hroot]
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      have hba : b ∈ d.comp a := by
        have : b ∈ d.comp b := comp_self' d b
        rwa [← hab] at this
      have := hr.cst a b hba
      rw [ha'.1, hb'.1] at this
      exact this.symm
  have hF : ∏ a, ForestVertexFactor hR p q u v w β a ξ = (∏ a ∈ RS, q a (ξ a)) * (∏ a ∈ RL, 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a)) *
      (∏ a ∈ NR, p (e a).1 (e a).2 (ξ (e a).1) (ξ (e a).2)) * ∏ a, w (ξ a) := by
    unfold ForestVertexFactor
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
    simp only [Finset.filter_filter, RS, RL, NR, e, hrt]
  rw [hF, hlegs]
  have hq0 : 0 ≤ ∏ a ∈ RS, q a (ξ a) := Finset.prod_nonneg fun a _ => (hq _ _).1
  have hp0 : 0 ≤ ∏ a ∈ NR, p (e a).1 (e a).2 (ξ (e a).1) (ξ (e a).2) := Finset.prod_nonneg fun a _ => (hp _ _ _ _).1
  have hz0 : 0 ≤ ∏ a ∈ RL, 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a) :=
    Finset.prod_nonneg fun a _ => mul_nonneg zero_le_two (zero_le_Zr _ _ _)
  have hw0 : 0 ≤ ∏ a, w (ξ a) := Finset.prod_nonneg fun a _ => hw _
  have hqa : 0 ≤ ∏ a, q a (ξ a) := Finset.prod_nonneg fun a _ => (hq _ _).1
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hpr0 : 0 ≤ ∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1 :=
    Finset.prod_nonneg fun x _ => Finset.prod_nonneg fun y _ => by split_ifs; exacts [(hp _ _ _ _).1, zero_le_one]
  calc (∏ x, ∏ y, if x < y then p x y (ξ x) (ξ y) else 1) * (∏ a, q a (ξ a)) *
        (∏ a ∈ RL, 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a)) * ∏ a, w (ξ a)
      ≤ ((∏ a ∈ NR, p (e a).1 (e a).2 (ξ (e a).1) (ξ (e a).2)) * B ^ (m * m)) * ((∏ a ∈ RS, q a (ξ a)) * B ^ m) *
        (∏ a ∈ RL, 2 * ChosenHalfLegSquare d u v (d.comp a) (β (d.comp a)) (ξ a)) * ∏ a, w (ξ a) := by
        gcongr
    _ = _ := by rw [pow_add]; ring

end ArtinGaloisProofs.A6Rest
