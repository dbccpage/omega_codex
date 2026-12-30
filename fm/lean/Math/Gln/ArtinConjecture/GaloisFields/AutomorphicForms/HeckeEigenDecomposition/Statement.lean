import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeEigenDecomposition.UnramifiedSums
import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.PairingForms
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St

def CuspFormHeckeDecomposition : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ (J : ℕ) (φ : Fin J → RamanujanSelberg.G k N → ℂ) (a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ),
    (∀ z, F z = ∑ j, φ j z) ∧ (∀ j, ArtinGalois.FieldTowers.InSpan F (φ j)) ∧ ∀ j, φ j ≠ 0 → ∀ w ∉ Sg, RamanujanSelberg.Sat w (φ j) (a j w)

def HeckeDecompositionOfPremises : Prop := ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent →
  WeilDeligneDictionary.Conductors → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → CuspFormHeckeDecomposition

def InHeckeTranslationAlgebra {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (A : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ)
    (a : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) : Prop :=
  ∀ S : ((RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ) → ((RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) → Prop,
    S id (fun _ => 1) →
    (∀ w ∉ Sg, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ i ≤ N,
      S (RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ)) (fun s => √(RamanujanSelberg.q w) ^ (i * (N - i)) * (s w).esymm i)) →
    (∀ w ∉ Sg, ∀ x ∈ RamanujanSelberg.KO w N, S (fun φ g => φ (g * RamanujanSelberg.finitePlaceEmbedding w x)) (fun _ => 1)) →
    (∀ A a B b, S A a → S B b → S (A + B) (a + b)) →
    (∀ (c : ℂ) A a, S A a → S (c • A) (c • a)) →
    (∀ A a B b, S A a → S B b → S (A ∘ B) (a * b)) → S A a

def HeckeSystemsFiniteOrthogonal : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → ∃ Λ : Finset (RamanujanSelberg.Pl k → Multiset ℂ), (∀ s ∈ Λ, ∀ w ∉ Sg, (s w).card = N) ∧
    ∀ A a, InHeckeTranslationAlgebra Sg A a → (∀ s ∈ Λ, a s = 0) → A F = 0

def HeckeOrthogonalityOfPremises : Prop := ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.IsArtinConductorExponent →
  WeilDeligneDictionary.Conductors → ArtinGalois.BaseChangeLemmaOfInputs.FormOps → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → HeckeSystemsFiniteOrthogonal

def HeckeAcrossPairing : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
  (A : (RamanujanSelberg.G k N → ℂ) → RamanujanSelberg.G k N → ℂ) (a : (RamanujanSelberg.Pl k → Multiset ℂ) → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)),
  0 < N → Sp.Adm Sg F → RamanujanSelberg.IsCuspForm F → InHeckeTranslationAlgebra Sg A a → PairingFormFiniteness.PairsW (A F) π → PairingFormFiniteness.PairsW F π ∧ a (RamanujanSelberg.satR π) ≠ 0
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGaloisProofs.HeckeFiniteDecomposition
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis

theorem eig_of_dec {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {F : RamanujanSelberg.G k N → ℂ}
    (hF : RamanujanSelberg.IsCuspForm F) {J : ℕ} {φ : Fin J → RamanujanSelberg.G k N → ℂ} {a : Fin J → RamanujanSelberg.Pl k → Multiset ℂ}
    (hs : ∀ z, F z = ∑ j, φ j z) (hi : ∀ j, ArtinGalois.FieldTowers.InSpan F (φ j))
    (ht : ∀ j, φ j ≠ 0 → ∀ w ∉ Sg, RamanujanSelberg.Sat w (φ j) (a j w)) :
    ∃ J' φ' a', Sp.EigDec Sg F J' φ' a' := by
  let key : Fin J → ({w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ) := fun j w => a j w.1
  let ψ : ({w : RamanujanSelberg.Pl k // w ∉ Sg} → Multiset ℂ) → RamanujanSelberg.G k N → ℂ :=
    fun d g => ∑ j ∈ Finset.univ.filter (fun j => key j = d), φ j g
  let Ks := (Finset.univ : Finset (Fin J)).image key
  let Good := Ks.filter (fun d => ψ d ≠ 0)
  let e := Good.equivFin.symm
  refine ⟨Good.card, fun i => ψ (e i).1, fun i w => if h : w ∈ Sg then 0 else (e i).1 ⟨w, h⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hs z]
    have h1 : ∑ j, φ j z = ∑ d ∈ Ks, ψ d z :=
      (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem key (Finset.mem_univ j)) _).symm
    have h2 : ∑ d ∈ Ks, ψ d z = ∑ d ∈ Good, ψ d z := by
      refine (Finset.sum_filter_of_ne fun d _ hd => ?_).symm
      intro h0; exact hd (by rw [h0]; rfl)
    rw [h1, h2, ← Finset.sum_coe_sort Good]
    exact (Equiv.sum_comp e (fun d => ψ d.1 z)).symm
  · intro i
    have hne : ψ (e i).1 ≠ 0 := (Finset.mem_filter.1 (e i).2).2
    exact ArtinGaloisProofs.SatakeLocalReciprocity.cusp_span hF (inSpan_sum F _ φ fun j _ => hi j) hne
  · intro i w hw
    have hne : ψ (e i).1 ≠ 0 := (Finset.mem_filter.1 (e i).2).2
    obtain ⟨j0, hj0, hyp427⟩ : ∃ j ∈ Finset.univ.filter (fun j => key j = (e i).1), φ j ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (funext fun g => Finset.sum_eq_zero fun j hj => by rw [hc j hj]; rfl)
    have hkey : key j0 = (e i).1 := (Finset.mem_filter.1 hj0).2
    have hval : (e i).1 ⟨w, hw⟩ = a j0 w := by rw [← hkey]
    simp only [dif_neg hw]
    refine sat_sum _ φ w _ ?_ fun j hj => ?_
    · rw [hval]; exact (ht j0 hyp427 w hw).1
    · by_cases h0 : φ j = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        have hk : key j = (e i).1 := (Finset.mem_filter.1 hj).2
        have hv : (e i).1 ⟨w, hw⟩ = a j w := by rw [← hk]
        rw [hv]; exact ht j h0 w hw
  · intro i i' hii'
    have hd : (e i).1 ≠ (e i').1 := fun h => hii' (e.injective (Subtype.ext h))
    obtain ⟨⟨w, hw⟩, hw'⟩ := Function.ne_iff.1 hd
    exact ⟨w, hw, by simpa [dif_neg hw] using hw'⟩

theorem spectralFiniteness_of_heckeDecomposition (h : HeckeDecompositionOfPremises) : Sp.FinitenessOfBrumleyThornerZaman := by
  intro hB hNP hSL hST hAC hCo hFO hCI k _ _ N Sg F hN0 hAdm
  rcases hAdm.1 with h0 | hc
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun z => by simp [h0], fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  · obtain ⟨J, φ, a, hs, hi, ht⟩ := h hB hNP hSL hST hAC hCo hFO hCI k N Sg F hN0 hAdm hc
    exact eig_of_dec hc hs hi ht

end ArtinGaloisProofs.HeckeFiniteDecomposition
