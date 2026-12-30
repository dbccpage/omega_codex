import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Globalization
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.RegularRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InducedTrivialExistence
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_glob
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

def Good {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (t : (lf v).W → ℂ) : Prop :=
  ∃ (m m' : ℕ) (ρ : AbsGaloisRat → GL (Fin m) ℂ) (ρ' : AbsGaloisRat → GL (Fin m') ℂ) (A A' : Fam F), ArtinRep F ρ ∧ ArtinRep F ρ' ∧
    OfArtin F ρ A ∧ OfArtin F ρ' A' ∧ t + (A'.fin v).tr = (A.fin v).tr

theorem good_zero {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) : Good v 0 :=
  ⟨0, 0, ArtinGaloisProofs.TrivialFamilyDeterminant.one 0, ArtinGaloisProofs.TrivialFamilyDeterminant.one 0, ArtinGaloisProofs.TrivialFamilyDeterminant.trivialFamily F 0, ArtinGaloisProofs.TrivialFamilyDeterminant.trivialFamily F 0,
    ArtinGaloisProofs.TrivialFamilyDeterminant.artinRep_one F 0, ArtinGaloisProofs.TrivialFamilyDeterminant.artinRep_one F 0, ArtinGaloisProofs.TrivialFamilyDeterminant.ofArtin_one_trivialFamily F 0, ArtinGaloisProofs.TrivialFamilyDeterminant.ofArtin_one_trivialFamily F 0,
    zero_add _⟩

theorem good_neg {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {t : (lf v).W → ℂ} (h : Good v t) : Good v (-t) := by
  obtain ⟨m, m', ρ, ρ', A, A', h1, h2, h3, h4, h5⟩ := h
  refine ⟨m', m, ρ', ρ, A', A, h2, h1, h4, h3, ?_⟩
  funext w
  have := congrFun h5 w
  simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
  linear_combination -this

def M {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) : Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

theorem M_mul {a b : ℕ} (X X' : Matrix (Fin a) (Fin a) ℂ) (Y Y' : Matrix (Fin b) (Fin b) ℂ) :
    M X Y * M X' Y' = M (X * X') (Y * Y') := by
  simp only [M, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]

theorem M_one {a b : ℕ} : M (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  simp only [M, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem M_cont {a b : ℕ} : Continuous fun p : Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ => M p.1 p.2 := by
  unfold M
  simp only [Matrix.reindex_apply]
  exact (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_submatrix _ _

theorem M_roots {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) :
    (M X Y).charpoly.roots = X.charpoly.roots + Y.charpoly.roots := by
  simp only [M, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  exact Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic X).ne_zero (Matrix.charpoly_monic Y).ne_zero)

theorem M_trace {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℂ) (Y : Matrix (Fin b) (Fin b) ℂ) :
    (M X Y).trace = X.trace + Y.trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _), M_roots, Multiset.sum_add,
    ← Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    ← Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

def blk {a b : ℕ} (A : GL (Fin a) ℂ) (B : GL (Fin b) ℂ) : GL (Fin (a + b)) ℂ where
  val := M A.val B.val
  inv := M (A⁻¹ : GL (Fin a) ℂ).val (B⁻¹ : GL (Fin b) ℂ).val
  val_inv := by rw [M_mul, Units.mul_inv, Units.mul_inv, M_one]
  inv_val := by rw [M_mul, Units.inv_mul, Units.inv_mul, M_one]

def blkRep {m m' : ℕ} (ρ : AbsGaloisRat → GL (Fin m) ℂ) (ρ' : AbsGaloisRat → GL (Fin m') ℂ) : AbsGaloisRat → GL (Fin (m + m')) ℂ :=
  fun g => blk (ρ g) (ρ' g)

theorem artinRep_blkRep {F : Fld} {m m' : ℕ} {ρ : AbsGaloisRat → GL (Fin m) ℂ} {ρ' : AbsGaloisRat → GL (Fin m') ℂ} (h : ArtinRep F ρ)
    (h' : ArtinRep F ρ') : ArtinRep F (blkRep ρ ρ') := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · show M _ _ = M _ _ * M _ _
    rw [M_mul, h.1 a ha b hb, h'.1 a ha b hb, Units.val_mul, Units.val_mul]
  · exact M_cont.comp_continuousOn (h.2.prodMk h'.2)

theorem sum_tr_bool (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {x : LocalCorrespondence.LF} {n : ℕ} {d : Bool → ℕ} {V : ∀ b, WD x (d b)} {U : WD x n}
    (h : WD.IsSum V 0 U) : U.tr = (V true).tr + (V false).tr := by
  obtain ⟨hn, j, hs, hj⟩ := h
  have h' : WD.IsSum (ι := Fin 2) (d := fun i => d (finTwoEquiv i)) (fun i => V (finTwoEquiv i)) 0 U := by
    refine ⟨by rw [hn]; exact (Equiv.sum_comp finTwoEquiv d).symm, fun i => j (finTwoEquiv i), ?_, fun i => hj _⟩
    rw [← hs]
    exact Equiv.iSup_comp (g := fun b => LinearMap.range (j b).mulVecLin) finTwoEquiv
  have := (hR.2.2.1 x 2 n _ _ 0 U h').2
  rw [this]
  funext w
  simp [Fin.sum_univ_two, LocalCorrespondence.LF.nrm, finTwoEquiv, add_comm]

end ArtinGaloisProofs.e_glob
