import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.LiftBasePoint
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.IntervalInduction
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.ThinPolynomial
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.LinkedRigid
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidModuleFace
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelSeparationAtLift
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Purity₃ Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls}
  (X : ParallelLociChoices W A)

theorem falls_all {n : ℕ} : ∀ᶠ S in high A, ∀ (c k₁ b' : Fin (n + 1)) (f : Bool), c.1 + (k₁.1 + 0 + 1) ≤ n → b'.1 + 2 * D.b ≤ k₁.1 →
    ∀ ℓ, Rat.LinkedModules.IsMass (𝔷 := X.𝔷) (S := S) ℓ → ∃ d, (X.𝔷.zetaAlphabet true S).IsStep (summand (X.𝔜.pt 0 n) c.1 (k₁.1 + 0 + 1)) (⟨k₁.1, 0, f, rfl⟩ : Cut (k₁.1 + 0 + 1)) d b'.1 ∧
      Rat.LinkedModules.Falls _ ℓ (summand (X.𝔜.pt 0 n) c.1 (k₁.1 + 0 + 1)) b'.1 (⟨k₁.1, 0, f, rfl⟩ : Cut (k₁.1 + 0 + 1)) d ∧
      Rat.LinkedModules.Inherits _ ℓ (summand (X.𝔜.pt 0 n) c.1 (k₁.1 + 0 + 1)) b'.1 (⟨k₁.1, 0, f, rfl⟩ : Cut (k₁.1 + 0 + 1)) d := by
  refine eventually_all.2 fun c => eventually_all.2 fun k₁ => eventually_all.2 fun b' => eventually_all.2 fun f => ?_
  by_cases h : c.1 + (k₁.1 + 0 + 1) ≤ n ∧ b'.1 + 2 * D.b ≤ k₁.1
  · have hs := (has_pt X.𝔜 0 n).summand h.1
    filter_upwards [Rat.LinkedModules.falls X.𝔷 (C := (⟨k₁.1, 0, f, rfl⟩ : Cut (k₁.1 + 0 + 1))) rfl (fun _ _ l => simpleBase X (hs.summand l)) (simpleBase X hs) h.2]
      with S H _ _ ℓ m
    exact H ℓ m
  · exact .of_forall fun _ a b => (h ⟨a, b⟩).elim

theorem ready_all {n : ℕ} : ∀ᶠ S in high A, ∀ (c k : Fin (n + 1)), c.1 + k.1 ≤ n → Ready X.𝔱 A (summand (X.𝔜.pt 0 n) c.1 k.1) S := by
  refine eventually_all.2 fun c => eventually_all.2 fun k => ?_
  by_cases h : c.1 + k.1 ≤ n
  · exact (ready X ((has_pt X.𝔜 0 n).summand h)).mono fun _ r _ => r
  · exact .of_forall fun _ a => (h a).elim

theorem apart_at {n b : ℕ} (sg : IsSeg D 0 n b) : ∀ᶠ S in high A, ∀ (𝔣 𝔷 𝔮 : Ideal (𝒰 (OO W) D.K n)), Foot b (X.𝔜.pt 0 n) S 𝔣 → (p : 𝒰 (OO W) D.K n) ∉ 𝔣 →
    Purity₃.Btw ((zer D b (outside D b)).all _ n S) 𝔷 𝔣 → ¬ (X.𝔷.zetaAlphabet true S).Bad (summand (X.𝔜.pt 0 n) b (2 * D.b)) 0 (summand 𝔷 b (2 * D.b)) → 𝔮 ≤ 𝔷 →
    Nice ((blk D b).locus (X.𝔜.pt 0 n) S) 𝔮 (X.𝔜.pt 0 n) →
    Rat.Apart X.𝔱 n b S ((X.𝔷.zetaAlphabet true S).set n) ((blk D b).locus (X.𝔜.pt 0 n) S) 𝔮 := by
  have h := has_pt X.𝔜 0 n
  filter_upwards [Rat.LinkedModules.noRigidModuleMeets_of_intervals (𝔱 := X.𝔱) (X.𝔜.base 0 n) sg.le, X.input.output.generic sg,
    Rat.LinkedModules.rigid X.𝔷 (fun _ _ l => simpleBase X (h.summand l)) (simpleBase X h) b, falls_all X (n := n), ready_all X (n := n)]
    with S L G R F Rd 𝔣 𝔷 𝔮 f ch w nb l N
  obtain ⟨ℓ, mℓ⟩ := Rat.LinkedModules.exists_mass X.𝔷 (show A.Level from ⟨S, G.level⟩).isDeep G.large
  have lone := L (X.𝔷.zetaAlphabet true S) ℓ 𝔣 𝔷 (fun c k hck => Rd ⟨c, by omega⟩ ⟨k, by omega⟩ hck) (fun c k b' C hck e _ fits => by
      obtain ⟨k₁, k₂, fst, sum⟩ := C
      obtain rfl : k₂ = 0 := e
      subst sum
      have fits' : b' + 2 * D.b ≤ k₁ := fits
      exact F ⟨c, by omega⟩ ⟨k₁, by omega⟩ ⟨b', by omega⟩ fst hck fits' ℓ mℓ) f ch w nb
  have N' : Nice ((blk D b).locus (X.𝔜.pt 0 n) S) 𝔷 (X.𝔜.pt 0 n) :=
    ⟨w.prime, N.ge.trans l, w.le.trans f.le, fun v _ _ e => (f.avoids v e).imp fun _ => mt (w.le ·)⟩
  exact Rat.LinkedModules.apart_of_at G N' (fun M lk => lone M lk.1 (R G ℓ mℓ M lk)) l

end ThetaMeasures.ParallelSeparationAtLift
