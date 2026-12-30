import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GaloisActionStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.WeightGaloisAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)

def PDense : Prop := ∀ (B : Base) (D : Datum B) (G : Type) [CommGroup G] [TopologicalSpace G] [T2Space G]
  (φ ψ : WeightGroup D →* G), Continuous φ → Continuous ψ →
  (∀ (v : D.P) (x : D.F) (u : (v.1.adicCompletionIntegers D.F)ˣ),
    ((u : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) = algebraMap D.F _ x →
    φ (QuotientGroup.mk (atv v u)) = ψ (QuotientGroup.mk (atv v u))) → φ = ψ

def NormInvariantUnderConjugation : Prop := ∀ [CanP] (B : Base) (D D' : Datum B) (L : DatumLiesOver D D') (γ : AbsGaloisRat), γ ∈ Gal D.F →
  (∀ x ∈ D'.F, γ x ∈ D'.F) → (∀ x ∈ D'.F, γ⁻¹ x ∈ D'.F) →
  ∀ (v v' : D'.P) (x x' : D'.F) (u : (v.1.adicCompletionIntegers D'.F)ˣ) (u' : (v'.1.adicCompletionIntegers D'.F)ˣ),
    MvP γ v.1 v'.1 → (x' : Qb) = γ x →
    ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F) = algebraMap D'.F _ x →
    ((u' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = algebraMap D'.F _ x' →
    L.ν (QuotientGroup.mk (atv v u), 1) = L.ν (QuotientGroup.mk (atv v' u'), 1)

def PTorsor : Prop := ∀ [CanP] (B : Base) (D D' : Datum B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f) [NeZero f]
  (v : RamanujanSelberg.Pl D.F), (∀ P, Lies P v → DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D'.F) → ∀ v0 : RamanujanSelberg.Pl D'.F, PlaceLiesAbove v0 v →
  ∃ t : ZMod f → RamanujanSelberg.Pl D'.F, t 0 = v0 ∧ Function.Injective t ∧ (∀ v', PlaceLiesAbove v' v ↔ ∃ g, t g = v') ∧
    ∀ g, MvP Y.γ (t g) (t (g + 1))

def SplitWeightSpaceProduct : Prop := ∀ [CanP] (B : Base) (D D' : Datum B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f) [NeZero f],
  PDense → PTorsor → Y.Spl →
  ∃ T : WeightGroup D' ≃ₜ* (ZMod f → WeightGroup D), (∀ x, T (Y.σ (x, 1)).1 = fun g => T x (g - 1)) ∧
    ∀ x, (Y.L.ν (x, 1)).1 = ∏ g, T x g

def SplitDiamondGroupPower : Prop := ∀ [CanP] (B : Base) (D D' : Datum B) (A : F0 D) (A' : F0 D') (f : ℕ) (Y : Cyc A A' f) [NeZero f],
  PTorsor →
  ∃ T : Dg D' ≃ₜ* (ZMod f → Dg D), (∀ d, Y.σ (1, d) = (1, T.symm fun g => T d (g - 1))) ∧
    ∀ d, (Y.L.ν (1, d)).2 = ∏ g, T d g
def N_sig : Prop := NormInvariantUnderConjugation → ArtinGalois.Fam.F12_zero.WeightGaloisActionBijective
def N_coord : Prop := NormInvariantUnderConjugation → PTorsor → SplitWeightSpaceProduct → SplitDiamondGroupPower → ArtinGalois.Fam.F12_zero.PCoord
end ArtinGalois.Fam.WeightGaloisAction
