import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.VolumeOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]

def ApR (g : GlobalChoices k) : Subring (RamanujanSelberg.Ad k) where
  carrier := {x | g.c x = x}
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simp only [Set.mem_setOf_eq, map_neg] at *; rw [ha]
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [ha, hb]

def conjFixedRationalPoints (g : GlobalChoices k) : Set (RamanujanSelberg.Ad k) := {a | a ∈ kS k ∧ g.c a = a}

def ConjFixedFundamentalDomain (g : GlobalChoices k) : Set (RamanujanSelberg.Ad k) :=
  {a | g.c a = a ∧ ∃ μ : k, algebraMap k (RamanujanSelberg.Ad k) μ ∈ AntiInvariantAdeles g.c ∧ a + algebraMap k (RamanujanSelberg.Ad k) μ ∈ (GT.San.D0 k : Set (RamanujanSelberg.Ad k))}

lemma ap_am_zero (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) (h1 : g.c x = x) (h2 : g.c x = -x) : x = 0 := by
  have : x + x = 0 := by
    have e : x = -x := h1.symm.trans h2
    nth_rewrite 1 [e]; exact neg_add_cancel x
  rw [← hh_mul_add_self x, this, mul_zero]

lemma hh_eq_algebraMap_half : hh k = algebraMap k (RamanujanSelberg.Ad k) (1 / 2) := rfl

lemma exact_p (g : GlobalChoices k) (s : RamanujanSelberg.Ad k) (hs : s ∈ ApR g) : ∃! a, a ∈ conjFixedRationalPoints g ∧ a + s ∈ ConjFixedFundamentalDomain g := by
  have hs' : g.c s = s := hs
  obtain ⟨c₀, hc₀⟩ := GT.San.exists_rep s
  set γ := algebraMap k (RamanujanSelberg.Ad k) c₀
  have hcγ : g.c γ = algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k c₀) := g.hc.2 c₀
  have hinv := cInvAll_holds k g
  refine ⟨hh k * (γ + g.c γ), ⟨⟨⟨(1 / 2) * (c₀ + IsCMField.complexConj k c₀), ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [map_mul, map_add, ← hcγ]; rfl
  · rw [map_mul, conj_adeleHalf, map_add, hinv, add_comm]
  · refine ⟨?_, (1 / 2) * (c₀ - IsCMField.complexConj k c₀), ?_, ?_⟩
    · rw [map_add, map_mul, conj_adeleHalf, map_add, hinv, hs', add_comm (g.c γ)]
    · rw [map_mul, map_sub, ← hcγ, ← hh_eq_algebraMap_half, mem_Am, map_mul, conj_adeleHalf, map_sub, hinv, ← mul_neg, neg_sub]
    · rw [map_mul, map_sub, ← hcγ, ← hh_eq_algebraMap_half]
      have : hh k * (γ + g.c γ) + s + hh k * (γ - g.c γ) = γ + s := by
        rw [add_right_comm, ← mul_add, show γ + g.c γ + (γ - g.c γ) = γ + γ by abel, hh_mul_add_self]
      rw [this]; exact hc₀
  · rintro a ⟨⟨⟨α, rfl⟩, hα⟩, hαc, μ, hμ, hD⟩
    have e1 : algebraMap k (RamanujanSelberg.Ad k) (α + μ) + s ∈ (GT.San.D0 k : Set (RamanujanSelberg.Ad k)) := by
      rw [map_add, add_right_comm]; exact hD
    have e2 : algebraMap k (RamanujanSelberg.Ad k) c₀ + s ∈ (GT.San.D0 k : Set (RamanujanSelberg.Ad k)) := hc₀
    have h := GT.San.rep_unique e1 e2
    have hα' : algebraMap k (RamanujanSelberg.Ad k) α = γ - algebraMap k (RamanujanSelberg.Ad k) μ := by rw [← map_sub, ← h]; simp
    have hμm : g.c (algebraMap k (RamanujanSelberg.Ad k) μ) = -algebraMap k (RamanujanSelberg.Ad k) μ := (mem_Am g _).1 hμ
    have key : algebraMap k (RamanujanSelberg.Ad k) α = hh k * (γ + g.c γ) := by
      have h1 : g.c (algebraMap k (RamanujanSelberg.Ad k) α) = algebraMap k (RamanujanSelberg.Ad k) α := hα
      have : algebraMap k (RamanujanSelberg.Ad k) α + algebraMap k (RamanujanSelberg.Ad k) α = γ + g.c γ := by
        nth_rewrite 2 [← h1]
        rw [hα', map_sub, hμm]; abel
      rw [← this, hh_mul_add_self]
    exact key

lemma count_k' : Countable k := inferInstance

lemma meas_Dp (g : GlobalChoices k) : MeasurableSet {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g} := by
  have e : {a : ConjFixedAdeles g | a.1 ∈ ConjFixedFundamentalDomain g} = ⋃ μ : k, {a : ConjFixedAdeles g | algebraMap k (RamanujanSelberg.Ad k) μ ∈ AntiInvariantAdeles g.c ∧
      a.1 + algebraMap k (RamanujanSelberg.Ad k) μ ∈ (GT.San.D0 k : Set (RamanujanSelberg.Ad k))} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, ConjFixedFundamentalDomain]
    exact ⟨fun h => h.2, fun h => ⟨(mem_Ap g _).1 a.2, h⟩⟩
  rw [e]
  refine MeasurableSet.iUnion fun μ => ?_
  by_cases hμ : algebraMap k (RamanujanSelberg.Ad k) μ ∈ AntiInvariantAdeles g.c
  · simp only [hμ, true_and]
    exact (continuous_subtype_val.add continuous_const).measurable GT.San.D0_meas
  · simp [hμ]
end ArtinGaloisProofs.OrbitalDecomposition
