import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.Classes
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.RootWitness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Sum.Family
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}

theorem Seeds.exists_cls (s : Seeds D) : ∃ A : D.Cls, D.IsLevel A.set s.S ∧
    ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0 := ArtinAllFieldsProofs.GrowthAtP.exists_cls s

theorem Seeds.roots (s : Seeds D) (l : D.IsLevel A.set s.S) (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) :
    ∃ r : Roots O A, ∀ B : Bases O A, B.toRoots = r → ∀ a n, MC.HasWitness (B.pt a n) ∧ MC.HasSum A (B.pt a n) := by
  have hP := ArtinAllFieldsProofs.GrowthAtP.fam_root (O := O) (A := A) s l h
  refine ⟨⟨fun a n => RingHom.ker ((ArtinAllFieldsProofs.GrowthAtP.rootPt O s l h a n).hom O), fun a n => (hP.pt a n).base,
    fun a n => ArtinAllFieldsProofs.GrowthAtP.l_mem s (hP.pt a n), hP.sub, hP.symm⟩, fun B hB a n => ?_⟩
  have e : ∀ a n, B.root a n = RingHom.ker ((ArtinAllFieldsProofs.GrowthAtP.rootPt O s l h a n).hom O) := fun a n => by
    exact congrArg (fun r : Roots O A => r.root a n) hB
  refine ⟨ArtinAllFieldsProofs.GrowthAtP.hasWitness_of_root B a n fun v => ?_, ArtinAllFieldsProofs.GrowthAtP.sum_fam s l h B e a n⟩
  rw [e a n]; exact ArtinAllFieldsProofs.GrowthAtP.witness_fam s (hP.pt a n) v


end ArtinAllFields.EF.LocalAtP
