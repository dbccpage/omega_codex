import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTwist.EulerFactorRoots
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTwistedParameters

theorem exponent_of_mem_tensor {l : SymmetricPowerDeduction.Loc} {φ ψ : l.Par} {a : l.Irr × ℝ} (h : a ∈ tenP φ ψ) :
    ∃ b ∈ φ, ∃ c ∈ ψ, a.2 = b.2 + c.2 := by
  unfold tenP at h
  obtain ⟨b, hb, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨c, hc, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨b, hb, c, hc, rfl⟩

theorem exponent_of_mem_dual {l : SymmetricPowerDeduction.Loc} {φ : l.Par} {a : l.Irr × ℝ} (h : a ∈ dualP φ) : ∃ b ∈ φ, a.2 = -b.2 := by
  unfold dualP at h
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨b, hb, rfl⟩

theorem eulB_tenF_and_dual {k : Fld} [NumberField k] (η ξ : TotallyRealAndCMFunctoriality.Fam k) (n m : ℕ)
    (hη : ∀ u, LocalLanglandsCorrespondence.SmP (η.fin u) ∧ parameterDim (η.fin u) = n) (hξ : ∀ u, LocalLanglandsCorrespondence.SmP (ξ.fin u) ∧ parameterDim (ξ.fin u) = m) :
    ArtinGaloisProofs.ConverseTheoremNiceness.EulerFactorsBounded (CompletedLFunctionTheory.tenF η ξ) ∧ ArtinGaloisProofs.ConverseTheoremNiceness.EulerFactorsBounded (CompletedLFunctionTheory.dualF (CompletedLFunctionTheory.tenF η ξ)) := by
  have hc : ∀ u, Multiset.card (tenP (η.fin u) (ξ.fin u)) ≤ n * m := fun u => by
    have L := LocalCoefficients.wlf.laws (ptV k u)
    rw [← (hη u).2, ← (hξ u).2, ← dimP_tenP_eq_mul L]
    exact card_le_parameterDim₂ L _
  have hb : ∀ u, ∀ a ∈ tenP (η.fin u) (ξ.fin u), |a.2| < 1 := fun u a ha => by
    obtain ⟨b, hb, c, hc, e⟩ := exponent_of_mem_tensor ha
    have h1 := (hη u).1 b hb
    have h2 := (hξ u).1 c hc
    rw [e]
    calc |b.2 + c.2| ≤ |b.2| + |c.2| := abs_add_le _ _
      _ < 1 := by linarith
  refine ⟨eulerFactorsBounded_of_card_le _ (n * m) hc fun u a ha => ?_, eulerFactorsBounded_of_card_le _ (n * m) (fun u => ?_) fun u a ha => ?_⟩
  · have := hb u a ha
    linarith [neg_abs_le a.2]
  · show Multiset.card (dualP (tenP (η.fin u) (ξ.fin u))) ≤ n * m
    unfold dualP
    rw [Multiset.card_map]
    exact hc u
  · obtain ⟨b, hb', e⟩ := exponent_of_mem_dual (show a ∈ dualP (tenP (η.fin u) (ξ.fin u)) from ha)
    have := hb u b hb'
    rw [e]
    linarith [le_abs_self b.2]

theorem expI_tenF_one {k : Fld} [NumberField k] (η ξ : TotallyRealAndCMFunctoriality.Fam k)
    (hηr : ∀ w, ∀ a ∈ η.re w, |a.2| < 1 / 2) (hηc : ∀ w, ∀ a ∈ η.co w, |a.2.re| < 1 / 2)
    (hξr : ∀ w, ∀ a ∈ ξ.re w, |a.2| < 1 / 2) (hξc : ∀ w, ∀ a ∈ ξ.co w, |a.2.re| < 1 / 2) :
    CompletedLFunctionTheory.HasBoundedInfiniteExponents (CompletedLFunctionTheory.tenF η ξ) 1 := by
  rw [CompletedLFunctionTheory.RealGammaFactors.exp_iff]
  refine ⟨fun w a ha => ?_, fun w a ha => ?_⟩
  · obtain ⟨b, hb, c, hc, e⟩ := exponent_of_mem_tensor (l := WeilDeligneTheory.locR) (show a ∈ tenP (l := WeilDeligneTheory.locR) (η.re w) (ξ.re w) from ha)
    have h1 := hηr w b hb
    have h2 := hξr w c hc
    rw [e]
    calc |b.2 + c.2| ≤ |b.2| + |c.2| := abs_add_le _ _
      _ < 1 := by linarith
  · have ha' : a ∈ AdmissibleField.In.tenC (η.co w) (ξ.co w) := ha
    unfold AdmissibleField.In.tenC at ha'
    obtain ⟨b, hb, h⟩ := Multiset.mem_bind.1 ha'
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 h
    have h1 := hηc w b hb
    have h2 := hξc w c hc
    simp only [Prod.snd_add, Complex.add_re]
    calc |b.2.re + c.2.re| ≤ |b.2.re| + |c.2.re| := abs_add_le _ _
      _ < 1 := by linarith

end ArtinGaloisProofs.ConverseTwistedParameters
