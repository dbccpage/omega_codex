import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearTrace.SeparatingCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator

noncomputable section
namespace ProPGrothendieck.IR.J2
open Matrix Polynomial ProPGrothendieck.SurfaceGroupOuterActions.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem exists_functionalCalculus_isSemisimple {K n : Type} [Field K] [PerfectField K] [Fintype n] [DecidableEq n] (h : K → K) (T : Matrix n n K) : ∃ S, IsFunctionalCalculus h T S ∧ Module.End.IsSemisimple (toLin' S) := by
  obtain ⟨N, j⟩ := exists_jordan_decomposition T
  obtain ⟨f, -, w⟩ := exists_polynomial_isFunctionalCalculus h (T - N).charpoly_monic.ne_zero
  refine ⟨aeval (T - N) f, fun z v g => w _ _ (aeval_self_charpoly _) z v ⟨1, ?_⟩, ?_⟩
  · have e : (T - N) *ᵥ v = z • v := j.fc z v g
    generalize T - N = s at e
    simp [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec]
  · rw [show toLin' (aeval (T - N) f) = toLinAlgEquiv' (aeval (T - N) f) from rfl, ← aeval_algHom_apply]
    exact j.2.2.aeval f
theorem sz_of (fn : NaturalFamilyIsPoint) : CharacterPointExists := by
  intro p _ H h p2 o ⟨h0, _, h1⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  have : MeasureValuedCocycles.Pf H := {}
  obtain ⟨Θ, nt, sn⟩ := SurfaceGroupOuterActions.se_holds₂ p H p2 o
  choose z u s using fun (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℚ_[p]) => exists_functionalCalculus_isSemisimple h (Θ ι ρ)
  have c {κ : Type} [Fintype κ] [DecidableEq κ] : Continuous (1 : H →* Matrix κ κ ℚ_[p]) := continuous_const
  have a := (nt.2 Unit (Unit × Unit) 1 1 c c).1 (of fun _ _ => 1) (by simp)
  rw [(nt.2 Unit Unit 1 1 c c).2 1 (by simp)] at a
  have b : Θ Unit 1 = 0 := by ext ⟨⟩ ⟨⟩; simpa [mul_apply, Fintype.sum_prod_type] using congrFun (congrFun a ((), ())) ()
  have e0 (ι : Type) [Fintype ι] [DecidableEq ι] : Θ ι 1 = 0 := by
    ext i j
    have d := (nt.2 ι Unit 1 1 c c).1 (single () i 1) (by simp)
    simpa [b, mul_apply, single, apply_ite (algebraMap ℚ_[p] ℂ_[p])] using congrFun (congrFun d ()) j
  obtain ⟨ζ, q, r⟩ := fn p H z fun ι κ _ _ _ _ ρ ρ' c c' => ⟨s ι ρ, matrix_ext_of_generalizedEigenvectors 0 fun _ v _ => (u ι 1 0 v ⟨1, by simp [e0]⟩).trans (by simp [h0]),
    fun A e => (u ι ρ).nat (u κ ρ') ((nt.2 ι κ ρ ρ' c c').1 A e), fun t e => Fc_kronecker_sum_eq_kronecker h1 (u ι ρ) (u κ ρ') (by rw [← (nt.2 ι κ ρ ρ' c c').2 t e]; exact u _ t)⟩
  refine ⟨ζ, q, fun m ρ T y v c t g => ?_⟩
  rw [((sn _ ρ c).1 T).1 t] at g
  rw [r _ ρ c]
  exact u _ ρ y v ⟨m, by simpa [Algebra.algebraMap_eq_smul_one] using g⟩
end ProPGrothendieck.IR.J2
