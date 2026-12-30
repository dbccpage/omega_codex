import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
set_option autoImplicit false
open scoped Kronecker Matrix
open Matrix
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
variable {ι δ : Type} [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ]

theorem eps_mulVec (i : ι) (M : Matrix δ δ ℂ) (u : Finset ι × δ → ℂ) (P : Finset ι) (b : δ) :
    ((UnitaryBaseChange.eps ℂ i ⊗ₖ M) *ᵥ u) (P, b) = if i ∈ P then
      (-1 : ℂ) ^ ((P.erase i).filter (· < i)).card * (M *ᵥ fun b' => u (P.erase i, b')) b else 0 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  by_cases hi : i ∈ P
  · rw [if_pos hi, Finset.sum_eq_single (P.erase i)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [UnitaryBaseChange.eps, Matrix.of_apply, Finset.notMem_erase, not_false_eq_true, Finset.insert_erase hi, and_self, if_true]
      ring
    · intro T _ hT
      refine Finset.sum_eq_zero fun b' _ => ?_
      have : ¬ (i ∉ T ∧ P = insert i T) := fun h => hT (by rw [h.2, Finset.erase_insert h.1])
      simp [UnitaryBaseChange.eps, this]
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun b' _ => ?_
    have : ¬ (i ∉ T ∧ P = insert i T) := fun h => hi (by rw [h.2]; exact Finset.mem_insert_self _ _)
    simp [UnitaryBaseChange.eps, this]

theorem differential_apply_eq_signed_sum (dW : ι → Matrix δ δ ℂ) (u : ι → Finset ι × δ → ℂ) (c : Finset ι × δ → ℂ) (P : Finset ι) (b : δ) :
    (∑ i, ((UnitaryBaseChange.eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ u i + (UnitaryBaseChange.eps ℂ i ⊗ₖ dW i) *ᵥ c)) (P, b) =
      ∑ i ∈ P, (-1 : ℂ) ^ ((P.erase i).filter (· < i)).card *
        (u i (P.erase i, b) + (dW i *ᵥ fun b' => c (P.erase i, b')) b) := by
  rw [Finset.sum_apply]
  simp only [Pi.add_apply, eps_mulVec, Matrix.one_mulVec]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ P)]
  have h2 : ∀ i ∈ Finset.univ.filter (fun i => i ∉ P),
      ((if i ∈ P then (-1 : ℂ) ^ ((P.erase i).filter (· < i)).card * u i (P.erase i, b) else 0) +
      (if i ∈ P then (-1 : ℂ) ^ ((P.erase i).filter (· < i)).card * (dW i *ᵥ fun b' => c (P.erase i, b')) b else 0)) = 0 := by
    intro i hi
    simp [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_eq_zero h2, add_zero]
  refine Finset.sum_congr (by ext i; simp) fun i hi => ?_
  rw [if_pos hi, if_pos hi, mul_add]

theorem erase_orderEmbOfFin_eq_succAbove {k : ℕ} (P : Finset ι) (h : P.card = k + 1) (m : Fin (k + 1))
    (h' : (P.erase (P.orderEmbOfFin h m)).card = k) :
    (fun q => (P.erase (P.orderEmbOfFin h m)).orderEmbOfFin h' q) = fun q => P.orderEmbOfFin h (m.succAbove q) := by
  refine (Finset.orderEmbOfFin_unique h' (fun q => ?_) ?_).symm
  · refine Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne m q ((P.orderEmbOfFin h).injective e), ?_⟩
    exact Finset.orderEmbOfFin_mem _ _ _
  · exact (P.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove m)

theorem card_filter_lt_erase_orderEmbOfFin {k : ℕ} (P : Finset ι) (h : P.card = k + 1) (m : Fin (k + 1)) :
    ((P.erase (P.orderEmbOfFin h m)).filter (· < P.orderEmbOfFin h m)).card = (m : ℕ) := by
  have e : (P.erase (P.orderEmbOfFin h m)).filter (· < P.orderEmbOfFin h m) =
      (Finset.univ.filter (· < m)).image (P.orderEmbOfFin h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hx⟩, hlt⟩
      obtain ⟨q, rfl⟩ : x ∈ Set.range (P.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact ⟨q, (P.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have := (P.orderEmbOfFin h).lt_iff_lt.2 hq
      exact ⟨⟨this.ne, Finset.orderEmbOfFin_mem _ _ _⟩, this⟩
  rw [e, Finset.card_image_of_injective _ (P.orderEmbOfFin h).injective]
  rw [show Finset.univ.filter (· < m) = Finset.Iio m by ext; simp, Fin.card_Iio]

theorem sum_pos {k : ℕ} (P : Finset ι) (h : P.card = k + 1) (F : ι → ℂ) :
    ∑ i ∈ P, F i = ∑ m : Fin (k + 1), F (P.orderEmbOfFin h m) := by
  symm
  refine Finset.sum_bij (fun m _ => P.orderEmbOfFin h m) (fun m _ => Finset.orderEmbOfFin_mem _ _ _)
    (fun a _ b _ e => (P.orderEmbOfFin h).injective e) (fun i hi => ?_) (fun _ _ => rfl)
  obtain ⟨q, hq⟩ : i ∈ Set.range (P.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hi
  exact ⟨q, Finset.mem_univ _, hq⟩

end ArtinGaloisProofs.DeterminantTwistForms
end
