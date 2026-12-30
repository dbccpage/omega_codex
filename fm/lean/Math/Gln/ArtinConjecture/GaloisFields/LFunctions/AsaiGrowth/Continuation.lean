import Gln.Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem main_cont {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (h2 : Module.finrank K L = 2) {n : ℕ} (hn : 0 < n) (ρ : AutomorphicRepresentationsGL.Cusp L (Fin n)) (hc : AutomorphicRepresentationsGL.Cen ρ.1 0) :
    ∃ (S : Finset (RankinSelbergTheory.Pl K)) (α : RankinSelbergTheory.Pl L → Fin n → ℂ),
      (∀ v ∉ S, ∀ w ∈ AutomorphicRepresentationsGL.placesOver₃ L v, AutomorphicRepresentationsGL.HeckeM (ρ.loc w) (α w)) ∧
      ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧
        ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v : {v // v ∉ S'} =>
          (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ L v.1) fun w => AutomorphicRepresentationsGL.ms (α w)))⁻¹) a ∧
          f s = (s - 1) * a := by
  obtain ⟨E⟩ := CyclicBaseChange.embAll K L h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, α, hα, H⟩ := CyclicBaseChange.A.AsaiPoleTheorem.partialL_continuation_period_of_ne_zero E (CyclicBaseChange.A.globP CyclicBaseChange.A.dominatedFamilyContinuation_holds) CMBaseChange.cmp CMBaseChange.conj (CMBaseChange.locU CMBaseChange.lit)
    (CMBaseChange.asaiLocalIntegralAnyPlace_holds CMBaseChange.cmp) (RankinSelbergTheory.ArchimedeanIwasawa.arch CMBaseChange.cmp) (π := ρ) (z := 0) (by simp) hc
  refine ⟨S, α, hα, fun S' hS' => ?_⟩
  obtain ⟨f, x₀, hf, hp, -⟩ := H S' hS'
  refine ⟨f, x₀, hf, fun s hs => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hp s hs
  exact ⟨a, ha, by rw [hfa]; simp⟩

end ArtinGaloisProofs.a12_as
