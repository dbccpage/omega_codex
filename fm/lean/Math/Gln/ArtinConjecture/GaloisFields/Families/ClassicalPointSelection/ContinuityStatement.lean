import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.CharacterContinuity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

def PAxCont : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems →
  ForallCyclicExtensionSetting fun B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 =>
    ∀ (s : ℕ → 𝓕'.TT) (e : 𝓕'.TT), (∀ M : Ideal 𝓕'.TT, M.IsMaximal → ∀ k : ℕ, ∀ᶠ m in NatHyperfilter₂, s m - e ∈ M ^ k) →
      IsIwasawaUltralimit B.p (fun m => a.α (t0 (s m))) (a.α (t0 e))

def PAxFrob : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems →
  ForallCyclicExtensionSetting fun B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 =>
    ∀ (w : ℕ → RamanujanSelberg.Pl D'.K) (P : ℕ → Ideal Zb) (g : ℕ → AbsGaloisRat), NullSeq w →
      (∀ m, Lies (P m) (w m) ∧ IsFrob D'.K (P m) (g m)) →
      ∀ᶠ m in NatHyperfilter₂, a.α (t0 (Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w m))) = Eof B.p (A.InducedAxisMatrix c (g m)⁻¹).charpolyRev

def N_lim : Prop := PAxFrob → ArtinGalois.Fam.F12_one.P_lim
end ArtinGalois.Fam.CharacterContinuity
