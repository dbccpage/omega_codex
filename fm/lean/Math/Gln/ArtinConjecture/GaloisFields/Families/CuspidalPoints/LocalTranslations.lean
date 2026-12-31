import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.SemilinearEigenclasses
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open CategoryTheory NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.CuspidalSystemForm
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem comp_eq (t : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D t w = (atW D w t).val := rfl

def Supp (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)) (t : FiniteAdelicGL₁₁ D) : Prop :=
  ∀ w ∉ S, ∃ h ∈ Uw w, h.val = comp D t w

theorem supp_loc {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}
    {v : RamanujanSelberg.Pl D.K} (hv : v ∈ S) (g : GL (Fin D.N) (v.adicCompletion D.K)) : Supp Uw S (ArtinGaloisProofs.DoubleCosetLeftReps.loc v D.N g) := by
  intro w hw
  refine ⟨1, one_mem _, ?_⟩
  have hne : w ≠ v := fun h => hw (by rw [h]; exact hv)
  rw [comp_eq, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hne g]

def dg (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : (w.adicCompletion D.K)ˣ) : GL (Fin D.N) (w.adicCompletion D.K) :=
  Units.map (Matrix.diagonalRingHom (Fin D.N) (w.adicCompletion D.K)).toMonoidHom
    (MulEquiv.piUnits.symm fun j : Fin D.N => if j.val < k then x else 1)

theorem blockScalarDiagonal_val (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : (w.adicCompletion D.K)ˣ) :
    (dg w k x).val = Matrix.diagonal fun j : Fin D.N => if j.val < k then x.val else 1 := by
  show Matrix.diagonal _ = _
  refine congrArg _ (funext fun j => ?_)
  show ((if j.val < k then x else 1 : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) = _
  split_ifs <;> simp

theorem isLoc_blockScalarDiagonal (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : (w.adicCompletion D.K)ˣ) :
    IsLoc D w k x (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (dg w k x)) := by
  intro a b w'
  rw [comp_eq]
  by_cases h : w' = w
  · subst h
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, blockScalarDiagonal_val, Matrix.diagonal_apply]
    by_cases hk : a.val < k <;> simp [hk]
  · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, Units.val_one, Matrix.one_apply, dif_neg fun h' => h h'.1]

theorem isLocAt_blockScalarDiagonal (w : RamanujanSelberg.Pl D.K) (k : ℕ) (x : (w.adicCompletion D.K)ˣ) :
    IsLocAt D w (Matrix.diagonal fun j : Fin D.N => if j.val < k then x.val else 1) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (dg w k x)) := by
  rw [← blockScalarDiagonal_val]
  exact (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w _ _).2 rfl

theorem loc_gl (w : RamanujanSelberg.Pl D.K) (M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h : M.det ≠ 0) :
    ∃ g : GL (Fin D.N) (w.adicCompletion D.K), g.val = M ∧ IsLocAt D w M (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M h, rfl, ?_⟩
  exact (ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) _).2 rfl

theorem levelSubgroup_supp {n cc : ℕ} (hcc : 1 ≤ cc) {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hKO : ∀ w ∉ S, Uw w = RamanujanSelberg.KO w D.N) (hS : S = {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}) {u : FiniteAdelicGL₁₁ D}
    (hu : u ∈ LevelSubgroup D n cc) : Supp Uw S u := by
  intro w hw
  refine ⟨atW D w u, ?_, rfl⟩
  rw [hKO w hw]
  have h := hu
  rw [← SetLike.mem_coe, (ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds B D n cc hcc).1] at h
  have h' := ArtinGaloisProofs.ProductLevelGenEigenspace.inLocalLevelSubgroup_mem_integralGL (h w)
  exact (ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂ w _).2 h'

theorem isHk_of_isRt_of_normalizes {M : Type} [AddCommGroup M] [Module ℂ M] {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {σ : Representation ℂ (GL (Fin D.N) D.K) M} {u : FiniteAdelicGL₁₁ D} (hn : ∀ x ∈ U, u⁻¹ * x * u ∈ U)
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (hψ : IsRightTranslation D U σ u ψ) : IsDoubleCosetHeckeOperator₃ D U σ u ψ := by
  intro F g
  have horb : MulAction.orbit U ((u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = {((u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext x
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      show (((v : FiniteAdelicGL₁₁ D) * u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [QuotientGroup.eq, _root_.mul_inv_rev]
      exact hn _ (U.inv_mem v.2)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [horb, finsum_mem_singleton]
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U u
  rw [show Quotient.out ((u : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = u * (v : FiniteAdelicGL₁₁ D) from hv, ← mul_assoc]
  exact (hψ F g).trans (F.2 v v.2 (g * u)).symm

theorem emb_ex (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) :
    ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.adicCompletion D.K),
      PlaceLiesAbove w (D.q j n) ∧ (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w x) ∧ e (D.unif j n) ≠ 0 := by
  obtain ⟨v, hv, hov⟩ := hw
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv
  · exact absurd hv (Set.notMem_empty _) 
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨e, he⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w hov).1
  exact ⟨j, e, hov, he, (map_ne_zero e).2 (fun h => by
    have h' := D.hunif j n
    rw [h, map_zero] at h'
    exact WithZero.exp_ne_zero h'.symm)⟩

end ArtinGaloisProofs.CuspidalSystemForm
