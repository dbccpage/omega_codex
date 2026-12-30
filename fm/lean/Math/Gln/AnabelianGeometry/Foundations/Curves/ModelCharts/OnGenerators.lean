import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def PXg : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) ε (t₀ : F) a', Ac b.j k τ → IsSupersingularParameter l ε a → Transcendental Ω t₀ → ArtinSchreierPicard.Cor a' →
  ∃ (M : GaussModel b F) (k₀ : FinitePadicSubfield l), M.t ∈ Subfield.closure (insert t₀ (algebraMap Ω F '' {c | b.j c ∈ k.1})) ∧ k.1 ≤ k₀.1 ∧
    ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E : El P b a ε), k₀.1 ≤ k'.1 → M.ActsWithinComponentClasses k' τ ∧ (∃ n u u' N, IsRationalDualBasisFamily (n := n) M k' τ a u u' N) ∧
      ∃ (r : ℕ) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), ∀ i u J, IsInducedByPoint X E i u J → ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z'
section PXA
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {r : ℕ} {S : Sv P r} {a : κ} {ε : ℤˣ} {E : El P b a ε}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_multiple_in_la_of_generators (X : ModelInDiscsAtInfinity M τ S.C) (a' : Pic Ω F →+ Pic Ω F)
    (hg : ∀ i u J, IsInducedByPoint X E i u J → ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z') :
    ∀ j ∈ InducedHomLattice X E, ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • j z' := by
  intro j hj
  induction hj using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, u, hu⟩ := hx
    exact hg i u x hu
  | zero => exact ⟨0, zero_mem _, 1, one_ne_zero, fun _ _ _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨j₁, h₁, N₁, hN₁, r₁⟩ := hx
    obtain ⟨j₂, h₂, N₂, hN₂, r₂⟩ := hy
    refine ⟨N₂ • j₁ + N₁ • j₂, add_mem (zsmul_mem h₁ _) (zsmul_mem h₂ _), N₁ * N₂, mul_ne_zero hN₁ hN₂, ?_⟩
    intro y' z z' hz hz'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, r₁ y' z z' hz hz', r₂ y' z z' hz hz']
    rw [smul_smul, smul_smul, smul_add, mul_comm N₂ N₁]
  | neg x _ hx =>
    obtain ⟨j₁, h₁, N₁, hN₁, r₁⟩ := hx
    exact ⟨-j₁, neg_mem h₁, N₁, hN₁, fun y' z z' hz hz' => by simp [r₁ y' z z' hz hz']⟩
end PXA
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem px_of_pxg (h : PXg) : GoodChartStatement := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε t₀ a' hA hS hT hC
  obtain ⟨M, k₀, h₁, h₂, h₃⟩ := h l Ω κ F b k τ a ε t₀ a' hA hS hT hC
  refine ⟨M, k₀, h₁, h₂, fun k' ρ f R _ P E hk => ?_⟩
  obtain ⟨s₁, s₂, r, S, X, hX⟩ := h₃ k' ρ f R P E hk
  exact ⟨s₁, s₂, r, S, X, exists_multiple_in_la_of_generators X a' hX⟩
end PadicSections.G.LocalCurveModels
