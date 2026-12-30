import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerCharacterLevel
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.GenusComparison
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace SeparableDegreeBoundProof

theorem separableDegreeSqBound_of (hA4 : KummerClassAntiInvariantDescent) (hA6 : InfIsFunctionField) (hP0 : TowerPairFirstStep) (hHw : FunctionFieldRiemannHurwitz) : SeparableDegreeSqBound := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf hkeep hfix ω hω n hn H
  have hk : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  have hck : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  obtain ⟨ω₂, hcomp⟩ := PicardLevelTransport.exists_ω₂ 𝒯 hT.1.1 Z hkeep ω hω
  have hZ₂f := hA6 p l K k hlp hK 𝒯 hT N hN hNn Z hZ hZf hkeep hfix
  have hFf : B.IsFunField k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    have h := (hT.1.2 ∅).1
    rwa [Finset.coe_empty] at h
  have hF'f : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h := (hT.2.1.2 ∅).1
    rwa [Finset.coe_empty] at h
  obtain ⟨g', hg'2, hg'⟩ := hT.2.2.2.1
  have hg'n : ((g'.toNat : ℕ) : ℤ) = g' := Int.toNat_of_nonneg (by omega)
  rw [← hg'n] at hg'
  obtain ⟨φ, hφi, hcov⟩ := TrivialLevelCover.cov hA4 hP0 p l K k hlp hK 𝒯 hT N hN hNn χ hχN s hs hgen Z hZ hZf
    hkeep hfix ω hω n hn H ω₂ hcomp
  obtain ⟨g₂, hg₂⟩ := (PadicSections.V.CBaseT_base k _ hZ₂f).1
  obtain ⟨gF, hgF⟩ := (PadicSections.V.CBaseT_base k _ hFf).1
  have hle : g'.toNat ≤ g₂ := genusComparison_holds p l k hk hlp _ _ hF'f hZ₂f _ φ _ hφi hcov g'.toNat g₂ hg' hg₂
  have hHw' := hHw k _ _ hk hZ₂f hFf (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)))
    g₂ gF hg₂ hgF (by omega)
  have hgen' := hgen gF hgF
  rw [hs] at hgen'
  generalize (@Field.finSepDegree ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) _ _
    (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))).toRingHom.toAlgebra) = d at hHw' ⊢
  have h0 : (2 : ℤ) ≤ (g₂ : ℤ) := by omega
  have h1 : (d : ℤ) ≤ (gF : ℤ) - 1 := by nlinarith
  have h2 : d < gF := by omega
  have h3 : d ^ 2 < gF ^ 2 := Nat.pow_lt_pow_left h2 two_ne_zero
  omega

end SeparableDegreeBoundProof

end PadicSections.G.Mv
