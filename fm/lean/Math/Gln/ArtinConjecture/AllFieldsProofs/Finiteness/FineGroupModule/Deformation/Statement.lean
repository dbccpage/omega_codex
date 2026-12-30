import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModule
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ChangeOfRings
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.ParabolicInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Zeta

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

abbrev hyp (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) : Hyp n R X T :=
  ⟨F, pi p S T (piZero X 𝔫 S R F w), ∅, ∅⟩

theorem deforms (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (R F : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R]
    [AddCommGroup F] [Module R F] [Module.Free R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) (ch : (p : R) = 0) (lS : IsLev p S)
    (lT : IsLev p T) (le : S ⊆ T) (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
    (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) (q e : ℕ) [NeZero q] (hq : q = p ^ (e + 1)) :
    FrameConstruction.Deforms q (hyp X 𝔫 R F S T w) :=
  deforms_of_high X 𝔫 R F lS le mul sm q (exists_high X lT _)

theorem deforms_ext (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (pos : n ≠ 0) (R F : Type) [CommRing R] [Algebra ℤ_[p] R] [IsSt p R]
    [AddCommGroup F] [Module R F] [Module.Free R F] (S T : Set (Pl K)) (w : GA K n → Rˣ) (ch : (p : R) = 0) (lS : IsLev p S)
    (lT : IsLev p T) (le : S ⊆ T) (mul : ∀ a ∈ 𝔫.fine X S, ∀ b ∈ 𝔫.fine X S, w (a * b) = w a * w b)
    (sm : ∃ U ∈ nhds 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) (q e : ℕ) [NeZero q] (hq : q = p ^ (e + 1)) :
    FrameConstruction.Deforms q ((hyp X 𝔫 R F S T w).ext q) :=
  deforms_ext_of_high X 𝔫 R F lS le mul sm q (exists_high X lT _)

end ArtinAllFieldsProofs.FineGroupModule
