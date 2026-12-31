import Gln.ArtinConjecture.GaloisFields.Statements.Families.PointOfForm
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_kt1
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B}

theorem rk_pt {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (f.comp (prT D c n)) rk = rk n := by
  have key : ∀ r, ((f.comp (prT D c n)) (ind {m | rk m = r}) = 1 ↔ r = rk n) := by
    intro r
    show f (@ite _ (n ∈ {m | rk m = r}) (Classical.propDecidable _) 1 0) = 1 ↔ _
    by_cases h : rk n = r
    · rw [if_pos (show n ∈ {m | rk m = r} from h)]; simp [h]
    · rw [if_neg (show n ∉ {m | rk m = r} from h)]; simp [Ne.symm h]
  unfold rankAtPoint
  rw [dif_pos ⟨rk n, (key _).2 rfl⟩]
  exact (Nat.find_eq_iff _).2 ⟨(key _).2 rfl, fun m hm h => (ne_of_lt hm) ((key m).1 h)⟩

theorem mat_pt {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ}
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b : ℕ)
    (ha : a < rankAtPoint (f.comp (prT D c n)) rk') (hb : b < rankAtPoint (f.comp (prT D c n)) rk) (ha' : a < rk' n) (hb' : b < rk n) :
    matrixFamilyAtPoint (f.comp (prT D c n)) M ⟨a, ha⟩ ⟨b, hb⟩ = f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, ha'⟩ ⟨b, hb'⟩)) := by
  show f (if h : a < rk' n ∧ b < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos ⟨ha', hb'⟩]

end ArtinGaloisProofs.f6_kt1

theorem ArtinGalois.Fam.pointRankEqLevelRank_holds : ArtinGalois.Fam.PointRankEqLevelRank := by
  unfold ArtinGalois.Fam.PointRankEqLevelRank
  intro B D c rk n L _ f
  exact ArtinGaloisProofs.f6_kt1.rk_pt n f rk

theorem ArtinGalois.Fam.pointMatrixEqLevelMatrix_holds : ArtinGalois.Fam.KT2 := by
  unfold ArtinGalois.Fam.KT2
  intro B D c rk rk' M n L _ f a b ha hb ha' hb'
  exact ArtinGaloisProofs.f6_kt1.mat_pt n f M a b ha hb ha' hb'
