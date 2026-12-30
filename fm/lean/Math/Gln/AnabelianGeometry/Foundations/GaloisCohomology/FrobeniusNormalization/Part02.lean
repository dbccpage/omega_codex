import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.PowerRelationReduction

noncomputable section

namespace PadicSections
namespace G

theorem existsPairAvoidingFinsets_holds : ExistsPairAvoidingFinsets := by
  intro G _ _ F hF B1 B2 d0 R1 R2 R3 R4 h1 h2 h3 h4 hcard
  classical
  by_contra hne
  set P := F ×ˢ F with hP
  have hcov : P ⊆ ((((((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2))) ∪
      P.filter (fun x => R1 x.1 x.2)) ∪ P.filter (fun x => R2 x.1 x.2)) ∪
      P.filter (fun x => x.1 - x.2 = d0)) ∪ P.filter (fun x => R3 (x.1 - x.2) x.2)) ∪
      P.filter (fun x => R4 (x.1 - x.2) x.1) := by
    rintro ⟨c, e⟩ hx
    obtain ⟨hc, he⟩ := Finset.mem_product.1 hx
    by_cases a1 : c ∈ B1
    · simp [a1, hc, he]
    by_cases a2 : e ∈ B2
    · simp [a2, hc, he]
    by_cases a3 : R1 c e
    · simp [a3, hx]
    by_cases a4 : R2 c e
    · simp [a4, hx]
    by_cases a5 : c - e = d0
    · simp [a5, hx]
    by_cases a6 : R3 (c - e) e
    · simp [a6, hx]
    by_cases a7 : R4 (c - e) c
    · simp [a7, hx]
    exact absurd ⟨c, hc, e, he, a1, a2, a3, a4, a5, a6, a7⟩ hne
  have hq : F.card * F.card = P.card := by rw [hP, Finset.card_product]
  have b1 : ((F.filter (· ∈ B1)) ×ˢ F).card ≤ B1.card * F.card := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2))
  have b2 : (F ×ˢ (F.filter (· ∈ B2))).card ≤ F.card * B2.card := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2))
  have r1 : (P.filter (fun x => R1 x.1 x.2)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · exact (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
    · have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      exact Prod.ext hxy (h1 _ _ _ hx'.2 (hxy ▸ hy'.2))
  have r2 : (P.filter (fun x => R2 x.1 x.2)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · exact (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2
    · have hx' := Finset.mem_filter.1 hx
      have hy' := Finset.mem_filter.1 hy
      exact Prod.ext (h2 _ _ _ hx'.2 (hxy ▸ hy'.2)) hxy
  have r0 : (P.filter (fun x => x.1 - x.2 = d0)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · exact (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2
    · have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      refine Prod.ext ?_ hxy
      have : x.1 = d0 + x.2 := by rw [← hx']; abel
      have h' : y.1 = d0 + y.2 := by rw [← hy']; abel
      rw [this, h', hxy]
  have r3 : (P.filter (fun x => R3 (x.1 - x.2) x.2)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1 - x.2) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_)
    · obtain ⟨a, b⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx).1
      exact hF _ a _ b
    · have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      simp only at hxy
      have he := h3 _ _ _ hx' (hxy ▸ hy')
      refine Prod.ext ?_ he
      have := congrArg (· + x.2) hxy
      simp only [sub_add_cancel] at this
      rw [this, he, sub_add_cancel]
  have r4 : (P.filter (fun x => R4 (x.1 - x.2) x.1)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1 - x.2) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_)
    · obtain ⟨a, b⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hx).1
      exact hF _ a _ b
    · have hx' := (Finset.mem_filter.1 hx).2
      have hy' := (Finset.mem_filter.1 hy).2
      simp only at hxy
      have hc := h4 _ _ _ hx' (hxy ▸ hy')
      refine Prod.ext hc ?_
      have : x.2 = x.1 - (x.1 - x.2) := by abel
      rw [this, hxy, hc]
      abel
  have cu := fun A B : Finset (G × G) => Finset.card_union_le A B
  have hc := Finset.card_le_card hcov
  have := cu ((F.filter (· ∈ B1)) ×ˢ F) (F ×ˢ (F.filter (· ∈ B2)))
  have := cu ((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2))) (P.filter (fun x => R1 x.1 x.2))
  have := cu ((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2)) ∪ P.filter (fun x => R1 x.1 x.2))
    (P.filter (fun x => R2 x.1 x.2))
  have := cu ((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2)) ∪ P.filter (fun x => R1 x.1 x.2) ∪
    P.filter (fun x => R2 x.1 x.2)) (P.filter (fun x => x.1 - x.2 = d0))
  have := cu ((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2)) ∪ P.filter (fun x => R1 x.1 x.2) ∪
    P.filter (fun x => R2 x.1 x.2) ∪ P.filter (fun x => x.1 - x.2 = d0))
    (P.filter (fun x => R3 (x.1 - x.2) x.2))
  have := cu ((F.filter (· ∈ B1)) ×ˢ F ∪ F ×ˢ (F.filter (· ∈ B2)) ∪ P.filter (fun x => R1 x.1 x.2) ∪
    P.filter (fun x => R2 x.1 x.2) ∪ P.filter (fun x => x.1 - x.2 = d0) ∪
    P.filter (fun x => R3 (x.1 - x.2) x.2)) (P.filter (fun x => R4 (x.1 - x.2) x.1))
  have hfin : F.card * F.card ≤ B1.card * F.card + F.card * B2.card + 5 * F.card := by omega
  nlinarith
end G
end PadicSections
