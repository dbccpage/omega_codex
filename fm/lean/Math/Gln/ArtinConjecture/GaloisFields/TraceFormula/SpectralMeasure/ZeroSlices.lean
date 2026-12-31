import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St
def UnrEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), ∃ Sg : Finset (RamanujanSelberg.Pl k), Z.Unr Sg
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem P_zero {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) : Z.P 0 = 0 := by
  funext g
  simp [Fix.P]

theorem hecke_zero {k : Fld} [NumberField k] {n : ℕ} (v : RamanujanSelberg.Pl k) (t : GL (Fin n) (v.adicCompletion k)) :
    RamanujanSelberg.hecke v t (0 : RamanujanSelberg.G k n → ℂ) = 0 := by
  funext g
  simp [RamanujanSelberg.hecke]

theorem foldr_zero {k : Fld} [NumberField k] {n : ℕ} (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin n) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (0 : RamanujanSelberg.G k n → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.foldr_cons, ih, hecke_zero]

theorem zeroSl_of (h : UnrEx) : ZeroSl := by
  intro k _ _ r Z hr
  obtain ⟨Sg, hSg⟩ := h k r Z
  refine ⟨Sg, hSg, ?_, ?_⟩
  · rw [P_zero]
    refine ⟨continuous_const, fun a g => rfl, fun v hv x hx g => rfl, MemLp.zero, fun e he => ⟨0, continuous_const,
      HasCompactSupport.zero, fun v hv x hx g => ⟨rfl, rfl⟩, ?_⟩⟩
    rw [P_zero, sub_zero]
    simp
  · rw [P_zero]
    refine ⟨inferInstance, measurable_const, fun x => by simp, by simp, fun l hl => ⟨integrable_zero_measure, ?_⟩⟩
    rw [integral_zero_measure, foldr_zero]
    simp [Fix.WhittakerCoefficientAt]
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St
def AddCharTrivialOnIntegersAE : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), ∃ S : Finset (RamanujanSelberg.Pl k), ∀ v ∉ S,
  ∀ y : v.adicCompletion k, ‖y‖ ≤ 1 →
    Z.ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y) = 1
def AddCharNontrivialOnInversePrimeAE : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (Z : Fix k r), ∃ S : Finset (RamanujanSelberg.Pl k), ∀ v ∉ S,
  ∃ y : v.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q v ∧
    Z.ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y) ≠ 1
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AdelicMeasuresSpectralDensities DworkFamily.St ArtinGaloisProofs.SliceSpectralMeasureAssembly
theorem unrEx_of (hA : AddCharTrivialOnIntegersAE) (hB : AddCharNontrivialOnInversePrimeAE) : UnrEx := by
  intro k _ _ r Z
  obtain ⟨S1, h1⟩ := hA k r Z
  obtain ⟨S2, h2⟩ := hB k r Z
  refine ⟨S1 ∪ S2, fun v hv m => ?_⟩
  have hv1 : v ∉ S1 := fun h => hv (Finset.mem_union_left _ h)
  have hv2 : v ∉ S2 := fun h => hv (Finset.mem_union_right _ h)
  have hq : 1 ≤ RamanujanSelberg.q v := q_one_le v
  constructor
  · intro h
    by_contra hm
    push Not at hm
    obtain ⟨y, hy, hne⟩ := h2 v hv2
    apply hne
    apply h y
    calc ‖y‖ ≤ RamanujanSelberg.q v := hy
      _ = RamanujanSelberg.q v ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ RamanujanSelberg.q v ^ m := zpow_le_zpow_right₀ hq (by omega)
  · intro hm y hy
    apply h1 v hv1 y
    calc ‖y‖ ≤ RamanujanSelberg.q v ^ m := hy
      _ ≤ RamanujanSelberg.q v ^ (0 : ℤ) := zpow_le_zpow_right₀ hq hm
      _ = 1 := zpow_zero _
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
