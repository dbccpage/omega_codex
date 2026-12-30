import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.DenseKey

namespace PadicSections.G

open HE PadicSections.G.GeometricGaloisSubgroup

namespace GenerationOfDensity

theorem gen_of_dense {K : Type} [Field K] (p : ℕ) (hD : Dense (PositiveFrobeniusOnConstants K p)) :
    ∃ g0 : GK K, (Subgroup.closure
      (insert g0 ((GeometricGaloisSubgroup₅ K p : Subgroup (GK K)) : Set (GK K)))).topologicalClosure = ⊤ := by
  classical
  have hne : (PositiveFrobeniusOnConstants K p).Nonempty := hD.nonempty
  have hex : ∃ a : ℕ, 1 ≤ a ∧ ∃ e : GK K, ∀ x ∈ kSet (K := K) p, e x = x ^ (p ^ a) := by
    obtain ⟨e, a, ha, he⟩ := hne
    exact ⟨a, ha, e, he⟩
  obtain ⟨ha0, g0, hg0⟩ := Nat.find_spec hex
  refine ⟨g0, ?_⟩
  set H := Subgroup.closure (insert g0 ((GeometricGaloisSubgroup₅ K p : Subgroup (GK K)) : Set (GK K))) with hH
  have hg0H : g0 ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hFbH : ∀ e ∈ GeometricGaloisSubgroup₅ K p, e ∈ H := fun e he =>
    Subgroup.subset_closure (Set.mem_insert_of_mem _ he)
  have hall : ∀ a : ℕ, ∀ e : GK K, (∀ x ∈ kSet (K := K) p, e x = x ^ (p ^ a)) → e ∈ H := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro e he
      by_cases h0 : a = 0
      · apply hFbH
        intro x hx
        rw [he x hx, h0, pow_zero, pow_one]
      by_cases hlt : a < Nat.find hex
      · exact absurd ⟨by omega, e, he⟩ (Nat.find_min hex hlt)
      · have hle : Nat.find hex ≤ a := by omega
        have he' : ∀ x ∈ kSet (K := K) p, (g0⁻¹ * e) x = x ^ (p ^ (a - Nat.find hex)) := by
          intro x hx
          have hy : x ^ (p ^ (a - Nat.find hex)) ∈ kSet (K := K) p := by
            obtain ⟨n, hn, hxn⟩ := hx
            exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hxn]⟩
          have h1 := hg0 _ hy
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle, ← he x hx] at h1
          show g0.symm (e x) = _
          rw [← h1]
          exact g0.symm_apply_apply _
        have h3 := ih (a - Nat.find hex) (by omega) _ he'
        have h2 : e = g0 * (g0⁻¹ * e) := by group
        rw [h2]
        exact H.mul_mem hg0H h3
  have hsub : PositiveFrobeniusOnConstants K p ⊆ (H : Set (GK K)) := by
    rintro e ⟨a, -, he⟩
    exact hall a e he
  rw [eq_top_iff]
  intro σ _
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
  exact closure_mono hsub (hD σ)

end GenerationOfDensity

theorem galoisDensityAndGeneration_holds : GaloisDensityAndGeneration := by
  intro p hp ka K _ _ _ _ _ hF
  letI : Fintype ka := Fintype.ofFinite ka
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨f, -, hq⟩ := FiniteField.card ka p
  have hD := PadicSections.G.ArtbDengenKey.dense_positiveFrobeniusOnConstants (ka := ka) p hp f.1 f.2 hq hF.2.2
  exact ⟨hD, GenerationOfDensity.gen_of_dense p hD⟩

end PadicSections.G
