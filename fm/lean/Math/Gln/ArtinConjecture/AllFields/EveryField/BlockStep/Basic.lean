import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MatrixDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCutUnitCase.Main
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Nilpotence
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Idempotents
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Vanishing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Injectivity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.Surjectivity
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules
variable {p r : ℕ} [Fact p.Prime] {ι₀ ι k O A : Type} [Field k] [CommRing O] [IsLocalRing O] [Algebra k O] [CommRing A]

structure IsDiv {E : CyclicPatchedModules.Cx A} (s γ : A) (σ τ : DegreewiseAddEnd E) (𝒞 : Set (End E)) : Prop where
  ch : σ.IsChainEndomorphism ∧ τ.IsChainEndomorphism
  right : ∀ i v, s • σ i v = v
  left : ∀ i v, τ i (γ • v) = v
  comm : Commute σ τ
  lin : σ.Lin γ ∧ τ.Lin s
  const : ∀ f ∈ 𝒞, Commute σ (.of f) ∧ Commute τ (.of f)

variable (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator}
  {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E} {u : A}
  (odd : 2 < p) (ch : (p : k) = 0) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
  (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ) (po : ↑t.ℓ.support ⊆ polar) (hu : π u * evalLetters id t.θ t.ℓ ^ (p - 1) = 1)
  (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
include odd ch su ker sec laws po hu faith

theorem Table.cut_unit (h : IsUnit (t.θ t.Z)) : Y.Cut (.span {ϖ}) g (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).X) φ 0 :=
  ArtinAllFieldsProofs.TriangularCompressionAlgebra.cut_unit t u odd su sec laws po faith h

theorem Table.cut [IsDomain O] {s γ : A} (h : t.Zero (π s) (π γ)) (ne : π s ≠ 0) {a : Fin r} (ha : dZ a.succ = (op t.Za).E) (hσ : dZ 0 = (op t.Zσ).E) {σ τ : DegreewiseAddEnd Y.E}
    (div : IsDiv s γ σ τ (Set.range (fun ν => (op (t.lift ν)).E) ∪ (· • 1) '' insert ϖ (Set.range f))) :
    Y.Cut (.span {ϖ}) g (u • t.z f fun ν => (op ν).B) (u • t.z f fun ν => (op ν).X) φ
      fun J => .of (evalWords f (fun ν => (op (t.lift ν)).E) t.e) * (if a ∈ J then .of (γ • 1) * τ else 1) * (1 - σ * .of (s • 1)) := by
  have σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1)) := (div.const _ (Or.inr ⟨ϖ, Set.mem_insert _ _, rfl⟩)).1
  exact ⟨ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_kill t u odd laws po (ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_vanish t odd su ker sec laws faith h.Z div.ch.1 div.right σϖ),
    ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_nil t odd su sec laws po hu faith,
    ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_idem t su sec faith div.ch div.right div.left div.comm div.lin div.const _ rfl,
    ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_inj t odd ch su ker sec laws po hu faith div.ch div.right div.left div.comm div.lin div.const h ne ha hσ _ rfl,
    ArtinAllFieldsProofs.PolynomialRealisedMatrices.cut_surj t odd ch su ker sec laws po hu faith div.ch div.right div.left div.comm div.lin div.const h ne ha hσ _ rfl⟩

end ArtinAllFields.EF.BlockStep₂
