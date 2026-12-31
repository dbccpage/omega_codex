import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.HochschildSerreStatements
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.HochschildSerreAnnihilator

theorem mul_smul_eq_zero_of_filtration_step {T X A : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup A] [Module T A]
    {U V : Submodule T X} (h : ArithmeticGroupCohomology.HochschildSerrePairMaps.IsQuotientBoundedBy U V A) (t s : T) (hA : ∀ a : A, t • a = 0)
    (hU : ∀ u ∈ U, s • u = 0) : ∀ v ∈ V, (s * t) • v = 0 := by
  obtain ⟨R, hR, hR'⟩ := h
  intro v hv
  obtain ⟨a, ha⟩ := hR v hv
  have h1 : t • ((a, v) : A × X) ∈ R := R.smul_mem t ha
  have h2 : t • ((a, v) : A × X) = (0, t • v) := by simp [hA a]
  rw [h2] at h1
  rw [mul_smul]
  exact hU _ (hR' _ h1)

end ArtinAllFieldsLemmas.HochschildSerreAnnihilator

theorem ArtinAllFieldsProofs.P3_11.hSProd_holds : ArtinAllFieldsProofs.P3_11.HochschildSerreProduct := by
  unfold ArtinAllFieldsProofs.P3_11.HochschildSerreProduct
  intro T Γ _ _ N _ M n f h x
  obtain ⟨F, h0, hn, hs⟩ := filt N n M
  have key : ∀ b, b ≤ n → ∀ v ∈ F b, (∏ i ∈ Finset.range (b + 1), f i) • v = 0 := by
    intro b
    induction b with
    | zero =>
      intro _ v hv
      rw [h0] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [Finset.prod_range_one, ← map_smul]
      have := h 0 (Nat.zero_le _)
      simp only [Nat.sub_zero] at this
      rw [this c, map_zero]
    | succ b ih =>
      intro hb
      rw [Finset.prod_range_succ]
      exact ArtinAllFieldsLemmas.HochschildSerreAnnihilator.mul_smul_eq_zero_of_filtration_step (hs b (n - (b + 1)) (by omega)) _ _ (h (b + 1) hb) (ih (by omega))
  exact key n le_rfl x (hn ▸ Submodule.mem_top)
