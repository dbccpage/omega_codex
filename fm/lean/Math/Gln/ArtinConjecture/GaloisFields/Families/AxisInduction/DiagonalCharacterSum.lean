import Gln.ArtinConjecture.GaloisFields.Families.AxisInduction.Statements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.WeilRestriction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.AbelianRepresentations
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.BijectiveExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneDiagonalSum
open LocalCorrespondence (WD)
open Matrix

variable {x : LocalCorrespondence.LF} {n : ℕ}

def diagonalCharacterSum (U : Fin n → WD x 1) : WD x n where
  ρ :=
    { toFun := fun w => Matrix.diagonal fun j => (U j).ρ w 0 0
      map_one' := by simp
      map_mul' := fun a b => by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext j
        simp [Matrix.mul_apply] }
  N := 0
  smooth := by
    have h : IsOpen (⋂ j, {w : x.W | (U j).ρ w = 1}) := isOpen_iInter_of_finite fun j => (U j).smooth
    convert h using 1
    ext w
    simp only [Set.mem_iInter, Set.mem_setOf_eq, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_eq_one]
    constructor
    · intro hw j
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq]
      exact congrFun hw j
    · intro hw
      funext j
      rw [hw j]
      rfl
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := ArtinGaloisProofs.WeilDeligneUnramifiedTwist.diagonal_isSemisimple _

theorem diagonalCharacterSum_apply (U : Fin n → WD x 1) (w : x.W) :
    (diagonalCharacterSum U).ρ w = Matrix.diagonal fun j => (U j).ρ w 0 0 := rfl

def col (i : Fin n) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun k _ => if k = i then 1 else 0

theorem col_span : (⨆ i : Fin n, LinearMap.range (col i).mulVecLin) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ i, (col i).mulVecLin (fun _ => v i) by
    funext k
    simp [col, Matrix.mulVec, dotProduct]]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _)

theorem dsum_mul_col (U : Fin n → WD x 1) (w : x.W) (i : Fin n) :
    (diagonalCharacterSum U).ρ w * col i = col i * (U i).ρ w := by
  ext k a
  rw [diagonalCharacterSum_apply, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim a 0]
  by_cases h : k = i
  · subst h; simp [col]
  · simp [col, h]

theorem isSum_dsum (U : Fin n → WD x 1) : WD.IsSum U 0 (diagonalCharacterSum U) := by
  refine ⟨by simp, col, col_span, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [ArtinGaloisProofs.RankOneHeckeRestriction.N1 (U i)]
    simp [diagonalCharacterSum]
  · rw [dsum_mul_col]
    simp [LocalCorrespondence.LF.nrm]

theorem pi_comp {y z : LocalCorrespondence.LF} (e1 : LocalCorrespondence.Ext y z) (e2 : LocalCorrespondence.Ext x z) (h2 : e2.deg = 1)
    (hπ1 : ∀ w' : z.W, ∃! w : y.W, e1.Im w' w)
    (hπ : ∀ w' : x.W, ∃! w : y.W, (ArtinGaloisProofs.DescentAtP.extComp e1 (ArtinGaloisProofs.DescentAtP.extInv e2 h2)).Im w' w)
    {w' : z.W} {w : x.W} (h : e2.Im w' w) :
    ArtinGaloisProofs.RankOneHeckeRestriction.pi (ArtinGaloisProofs.DescentAtP.extComp e1 (ArtinGaloisProofs.DescentAtP.extInv e2 h2)) hπ w =
      ArtinGaloisProofs.RankOneHeckeRestriction.pi e1 hπ1 w' := by
  apply ArtinGaloisProofs.RankOneHeckeRestriction.pi_eq
  intro a
  show e2.b.symm (e1.b ((ArtinGaloisProofs.RankOneHeckeRestriction.pi e1 hπ1 w').1.1 a)) = w.1.1 (e2.b.symm (e1.b a))
  rw [ArtinGaloisProofs.RankOneHeckeRestriction.pi_spec e1 hπ1 w' a]
  exact ArtinGaloisProofs.DescentAtP.extInv_im e2 h2 h (e1.b a)

theorem wd_aux : ArtinGalois.Fam.InductionAtP.DegreeOneCharacterTransport := by
  unfold ArtinGalois.Fam.InductionAtP.DegreeOneCharacterTransport
  intro x n yv zv e1 e2 hL h1 h2 hzx hzy P'
  let e : ∀ j, LocalCorrespondence.Ext (yv j) x := fun j => ArtinGaloisProofs.DescentAtP.extComp (e1 j) (ArtinGaloisProofs.DescentAtP.extInv (e2 j) (h2 j))
  have hπ1 := fun j => hL.2.1.2.1 _ _ (e1 j)
  have hπ := fun j => hL.2.1.2.1 _ _ (e j)
  have hq : ∀ j, 2 ≤ (yv j).q := fun j => ArtinGaloisProofs.e_e53.two_le_q _
  have hc1 : ∀ j m, Nat.Coprime (yv j).q m → Nat.Coprime (zv j).q m := fun j m h => by rwa [hzy j]
  have hc : ∀ j m, Nat.Coprime (yv j).q m → Nat.Coprime x.q m := fun j m h => by rwa [← hzx j, hzy j]
  let V' : ∀ j, WD (zv j) 1 := fun j => ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD (e1 j) (hπ1 j) (hq j) (hc1 j) (P' j)
  let U : Fin n → WD x 1 := fun j => ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD (e j) (hπ j) (hq j) (hc j) (P' j)
  refine ⟨V', e, U, diagonalCharacterSum U, fun j => ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD_res _ _ _ _ _,
    fun j => ⟨?_, fun a => ?_, ArtinGaloisProofs.RankOneHeckeRestriction.restrictRankOneWD_res _ _ _ _ _⟩, ?_, isSum_dsum U⟩
  · exact ArtinGaloisProofs.DescentAtP.extComp_deg _ _ (h1 j) (ArtinGaloisProofs.DescentAtP.extInv_deg _ _)
  · exact (ArtinGaloisProofs.DescentAtP.feq (e2 j) (h2 j)).apply_symm_apply _
  · refine ⟨by simp [h2], col, ?_, fun i => ⟨?_, fun w' w h => ?_⟩⟩
    · rw [eq_top_iff, ← col_span]
      refine iSup_mono fun i => le_iSup_of_le 1 ?_
      rw [map_one, Matrix.one_mul]
    · show (0 : LocalCorrespondence.Mat n) * col i = col i * (0 : LocalCorrespondence.Mat 1)
      simp
    · rw [dsum_mul_col]
      show col i * (P' i).ρ (ArtinGaloisProofs.RankOneHeckeRestriction.pi (e i) (hπ i) w) = col i * (P' i).ρ (ArtinGaloisProofs.RankOneHeckeRestriction.pi (e1 i) (hπ1 i) w')
      rw [pi_comp (e1 i) (e2 i) (h2 i) (hπ1 i) (hπ i) h]

end ArtinGaloisProofs.WeilDeligneDiagonalSum

theorem ArtinGalois.Fam.InductionAtP.wd_holds : ArtinGalois.Fam.InductionAtP.DegreeOneCharacterTransport := ArtinGaloisProofs.WeilDeligneDiagonalSum.wd_aux
