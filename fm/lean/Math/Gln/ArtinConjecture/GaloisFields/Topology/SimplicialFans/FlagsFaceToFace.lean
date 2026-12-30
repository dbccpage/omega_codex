import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.ConeCoefficients

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace ArtinGaloisProofs.v6_ord
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement ArtinGaloisProofs.FanOrdering

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem image_filter {n : ℕ} {A : Finset E} {u : Fin n → E} (hu : Enum A u) (b : Fin n → ℝ) (c : ℝ) :
    (Finset.univ.filter fun j => c ≤ b j).image u = A.filter fun v => c ≤ Function.extend u b 0 v := by
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hu.mem j, by rw [hu.inj.extend_apply]; exact hj⟩
  · rintro ⟨hv, hc⟩
    obtain ⟨j, rfl⟩ := hu.surj v hv
    exact ⟨j, by rwa [hu.inj.extend_apply] at hc, rfl⟩

theorem psum_eq {n : ℕ} (u : Fin n → E) (hu : Function.Injective u) (i : Fin n) :
    psum u i = ∑ v ∈ (Finset.Iic i).image u, v := by
  rw [Finset.sum_image (fun a _ b _ e => hu e)]
  rfl

theorem filter_Iic {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) {i : Fin n} (hi : t i ≠ 0) :
    (Finset.univ.filter fun j => tl t i ≤ tl t j) = Finset.Iic i := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  constructor
  · intro h
    by_contra hij
    rw [not_le] at hij
    have := add_tl_le_tl_of_lt ht hij
    have hp : 0 < t i := lt_of_le_of_ne (ht i) (Ne.symm hi)
    linarith
  · intro h
    exact tailSum_antitone ht h

theorem f2f {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜) (hΩ : OpenCone Ω) {A A' : Finset E}
    (hA : A ∈ 𝒜) (hA' : A' ∈ 𝒜) {n : ℕ} {u u' : Fin n → E} (hu : Enum A u) (hu' : Enum A' u')
    (t t' : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ t' i)
    (h : ∑ i, t i • psum u i = ∑ i, t' i • psum u' i) :
    ∀ i, t i = t' i ∧ (t i ≠ 0 → psum u i = psum u' i) := by
  set a := Function.extend u (tl t) 0 with hadef
  set a' := Function.extend u' (tl t') 0 with ha'def
  have ha : ∀ v ∈ A, 0 ≤ a v := by
    intro v hv
    obtain ⟨j, rfl⟩ := hu.surj v hv
    rw [hadef, hu.inj.extend_apply]
    exact tl_nonneg_of_nonneg ht j
  have ha' : ∀ v ∈ A', 0 ≤ a' v := by
    intro v hv
    obtain ⟨j, rfl⟩ := hu'.surj v hv
    rw [ha'def, hu'.inj.extend_apply]
    exact tl_nonneg_of_nonneg ht' j
  have hs : ∑ v ∈ A, a v • v = ∑ v ∈ A', a' v • v := by
    rw [hu.sum (fun v => a v • v), hu'.sum (fun v => a' v • v)]
    simp only [hadef, ha'def, hu.inj.extend_apply, hu'.inj.extend_apply]
    rw [← sum_psum, ← sum_psum, h]
  have h1 := coef hF hΩ hA hA' ha ha' hs
  have h2 := coef hF hΩ hA' hA ha' ha hs.symm
  have hlev : ∀ c, 0 < c → (A.filter fun v => c ≤ a v) = A'.filter fun v => c ≤ a' v := by
    intro c hc
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hcv⟩
      obtain ⟨hv', he⟩ := h1 v hv (lt_of_lt_of_le hc hcv)
      exact ⟨hv', he ▸ hcv⟩
    · rintro ⟨hv, hcv⟩
      obtain ⟨hv', he⟩ := h2 v hv (lt_of_lt_of_le hc hcv)
      exact ⟨hv', he ▸ hcv⟩
  have htl : tl t = tl t' := by
    refine eq_of_card (tailSum_antitone ht) (tailSum_antitone ht') (tl_nonneg_of_nonneg ht) (tl_nonneg_of_nonneg ht') fun c hc => ?_
    rw [← Finset.card_image_of_injective _ hu.inj, ← Finset.card_image_of_injective _ hu'.inj,
      image_filter hu, image_filter hu', ← hadef, ← ha'def, hlev c hc]
  have htt : t = t' := funext fun j => by rw [t_eq t j, t_eq t' j, htl]
  intro i
  refine ⟨congrFun htt i, fun hi => ?_⟩
  have hi' : t' i ≠ 0 := htt ▸ hi
  have hc : 0 < tl t i := lt_of_lt_of_le (lt_of_le_of_ne (ht i) (Ne.symm hi))
    (by have := tl_nonneg_of_nonneg ht; simpa [tl] using Finset.single_le_sum (fun j _ => ht j) (Finset.mem_Ici.2 (le_refl i)))
  rw [psum_eq u hu.inj, psum_eq u' hu'.inj, ← filter_Iic ht hi, image_filter hu,
    image_filter hu', ← hadef, hlev _ hc, ha'def, htl]

end ArtinGaloisProofs.v6_ord
