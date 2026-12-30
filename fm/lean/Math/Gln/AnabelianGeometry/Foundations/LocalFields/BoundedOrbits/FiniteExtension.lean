import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.RepresentationFromTrace
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.GaloisFixedVectors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.NearRootFiniteExtension
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

variable {l : ℕ} [Fact l.Prime]

theorem fixingBase_one (k : FinitePadicSubfield l) : IsIsometryFixingField k (1 : Au l) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem fixingBase_mul {k : FinitePadicSubfield l} {σ τ : Au l} (hσ : IsIsometryFixingField k σ) (hτ : IsIsometryFixingField k τ) : IsIsometryFixingField k (σ * τ) :=
  ⟨fun z => by change ‖σ (τ z)‖ = ‖z‖; rw [hσ.1, hτ.1], fun a ha => by change σ (τ a) = a; rw [hτ.2 a ha, hσ.2 a ha]⟩

theorem fixingBase_of_le {k k₁ : FinitePadicSubfield l} (h : k.1 ≤ k₁.1) {σ : Au l} (hσ : IsIsometryFixingField k₁ σ) : IsIsometryFixingField k σ :=
  ⟨hσ.1, fun a ha => hσ.2 a (h ha)⟩

theorem orb_coeff (hAx : AxLemma₄) (hU : U0) (k : FinitePadicSubfield l) (x : ℂ_[l]) (O : Finset ℂ_[l])
    (hO : ∀ w, w ∈ O ↔ ∃ σ, IsIsometryFixingField k σ ∧ σ x = w) (m : ℕ) : (∏ w ∈ O, (X - C w)).coeff m ∈ k.1 := by
  apply PadicSections.G.GaloisFixedVectors.fix_mem hAx hU k
  intro σ hσ
  have himg : O.image σ = O := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨τ, hτ, rfl⟩ := (hO u).1 hu
      exact (hO _).2 ⟨σ * τ, fixingBase_mul hσ hτ, rfl⟩
    · rw [Finset.card_image_of_injective _ σ.injective]
  have hmap : (∏ w ∈ O, (X - C w)).map (σ : ℂ_[l] →+* ℂ_[l]) = ∏ w ∈ O, (X - C w) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => σ.injective h)]
    rfl
  have := congrArg (fun p => p.coeff m) hmap
  simpa [Polynomial.coeff_map] using this

theorem norm_coeff_prod_X_sub_C_le_one₂ (O : Finset ℂ_[l]) (hO : ∀ w ∈ O, ‖w‖ ≤ 1) (i : ℕ) :
    ‖(∏ w ∈ O, (X - C w)).coeff i‖ ≤ 1 := by
  induction O using Finset.induction_on generalizing i with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    have ih' := ih (fun t ht => hO t (Finset.mem_insert_of_mem ht))
    have hal := hO a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, mul_comm]
    rcases i with _ | i
    · rw [mul_coeff_zero, norm_mul]
      have h0 : ‖(X - C a).coeff 0‖ = ‖a‖ := by simp
      rw [h0]
      exact mul_le_one₀ (ih' 0) (norm_nonneg _) hal
    · rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih' i) ?_)
      rw [norm_neg, norm_mul]
      exact mul_le_one₀ (ih' (i + 1)) (norm_nonneg _) hal

theorem eval_sub_le (p q : ℂ_[l][X]) (x : ℂ_[l]) (hx : ‖x‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ m, ‖p.coeff m - q.coeff m‖ ≤ ε) : ‖p.eval x - q.eval x‖ ≤ ε := by
  rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun i _ => ?_
  rw [norm_mul, norm_pow, Polynomial.coeff_sub]
  calc ‖p.coeff i - q.coeff i‖ * ‖x‖ ^ i ≤ ε * 1 := mul_le_mul (h i) (pow_le_one₀ (norm_nonneg _) hx) (by positivity) hε
    _ = ε := mul_one ε

theorem near_root (O : Finset ℂ_[l]) (x : ℂ_[l]) (δ : ℝ) (N : ℕ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hN : O.card ≤ N) (h : ‖(∏ w ∈ O, (X - C w)).eval x‖ < δ ^ N) : ∃ t ∈ O, ‖x - t‖ < δ := by
  by_contra hc
  push Not at hc
  rw [Polynomial.eval_prod, norm_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have h1 : δ ^ O.card ≤ ∏ w ∈ O, ‖x - w‖ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ0.le) hc
  have h2 : δ ^ N ≤ δ ^ O.card := pow_le_pow_of_le_one hδ0.le hδ1 hN
  linarith

theorem fin_ext (k : FinitePadicSubfield l) (A : Finset ℂ_[l])
    (hA : ∀ x ∈ A, ∃ p : ℂ_[l][X], p.Monic ∧ (∀ m, p.coeff m ∈ k.1) ∧ p.eval x = 0) :
    ∃ k₁ : FinitePadicSubfield l, k.1 ≤ k₁.1 ∧ ∀ x ∈ A, x ∈ k₁.1 := by
  have := k.2
  have hint : ∀ x ∈ (A : Set ℂ_[l]), IsIntegral k.1 x := by
    intro x hx
    obtain ⟨p, hpm, hpk, hpx⟩ := hA x hx
    have hl : p ∈ Polynomial.lifts (algebraMap k.1 ℂ_[l]) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨p.coeff n, hpk n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hpm
    exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hpx]⟩
  have h1 : FiniteDimensional k.1 (IntermediateField.adjoin k.1 (A : Set ℂ_[l])) :=
    IntermediateField.finiteDimensional_adjoin hint
  have h2 : FiniteDimensional ℚ_[l] (IntermediateField.adjoin k.1 (A : Set ℂ_[l])) :=
    FiniteDimensional.trans ℚ_[l] k.1 _
  refine ⟨⟨(IntermediateField.adjoin k.1 (A : Set ℂ_[l])).restrictScalars ℚ_[l], h2⟩, ?_, ?_⟩
  · intro x hx
    rw [IntermediateField.mem_restrictScalars]
    exact (IntermediateField.adjoin k.1 (A : Set ℂ_[l])).algebraMap_mem ⟨x, hx⟩
  · intro x hx
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ hx

end PadicSections.G.NearRootFiniteExtension
