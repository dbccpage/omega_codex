import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.Pullbacks

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def ProductBasePoints {M : Type} [AddCommGroup M] (n : ℕ) (C C' : Fin n → M) (E G : M) : Fin (2 * n) → M × M :=
  fun j => Fin.append (fun _ : Fin n => ((E, G) : M × M))
    (fun i => ((C i + C' i - E, C i - C' i - G) : M × M)) (Fin.cast (two_mul n) j)

theorem sum_productBasePoints {M β : Type} [AddCommGroup M] [AddCommMonoid β] (n : ℕ) (C C' : Fin n → M) (E G : M)
    (φ : M × M → β) : ∑ j, φ (ProductBasePoints n C C' E G j) =
      (∑ _i : Fin n, φ (E, G)) + ∑ i, φ (C i + C' i - E, C i - C' i - G) := by
  calc ∑ j, φ (ProductBasePoints n C C' E G j)
      = ∑ i : Fin (n + n), φ (Fin.append (fun _ : Fin n => ((E, G) : M × M))
          (fun i => ((C i + C' i - E, C i - C' i - G) : M × M)) i) :=
        Fintype.sum_equiv (finCongr (two_mul n)) _ _ (fun j => rfl)
    _ = _ := by rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

theorem prod_productBasePoints {M β : Type} [AddCommGroup M] [CommMonoid β] (n : ℕ) (C C' : Fin n → M) (E G : M)
    (φ : M × M → β) : ∏ j, φ (ProductBasePoints n C C' E G j) =
      (∏ _i : Fin n, φ (E, G)) * ∏ i, φ (C i + C' i - E, C i - C' i - G) := by
  calc ∏ j, φ (ProductBasePoints n C C' E G j)
      = ∏ i : Fin (n + n), φ (Fin.append (fun _ : Fin n => ((E, G) : M × M))
          (fun i => ((C i + C' i - E, C i - C' i - G) : M × M)) i) :=
        Fintype.prod_equiv (finCongr (two_mul n)) _ _ (fun j => rfl)
    _ = _ := by rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]

theorem productBasePoints_cases {M : Type} [AddCommGroup M] (n : ℕ) (C C' : Fin n → M) (E G : M)
    (j : Fin (2 * n)) : ProductBasePoints n C C' E G j = (E, G) ∨
      ∃ i, ProductBasePoints n C C' E G j = (C i + C' i - E, C i - C' i - G) := by
  unfold ProductBasePoints
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (Fin.cast (two_mul n) j)
  · left; rw [Fin.append_left]
  · right; exact ⟨a, by rw [Fin.append_right]⟩

theorem prod_Fx_productBasePoints {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)
    {L : IntermediateField K Ω} (n : ℕ) {C C' : Fin n → T.M} {E G : T.M} (hC : ∀ i, T.IsFixedOverSubfield L (C i))
    (hC' : ∀ i, T.IsFixedOverSubfield L (C' i)) (hE : T.IsFixedOverSubfield L E) (hG : T.IsFixedOverSubfield L G) (j : Fin (2 * n)) :
    (T.prod T).IsFixedOverSubfield L (ProductBasePoints n C C' E G j) := by
  rcases productBasePoints_cases n C C' E G j with e | ⟨a, e⟩
  · rw [e]; exact fixed_prod_mk T T hE hG
  · rw [e]
    exact fixed_prod_mk T T (ThetaVarietyData.fixed_sub_intermediateField T (ThetaVarietyData.fixed_add_intermediateField T (hC a) (hC' a)) hE)
      (ThetaVarietyData.fixed_sub_intermediateField T (ThetaVarietyData.fixed_sub_intermediateField T (hC a) (hC' a)) hG)

end PadicSections.G.ZarhinThetaJacobians
