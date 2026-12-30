import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertTestFunctions.WhittakerSmoothness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs

instance compactSpace_integralGL {E : Type} [Field E] [NumberField E] (v : RamanujanSelberg.Pl E) (n : ℕ) : CompactSpace (RamanujanSelberg.KO v n) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.compactSpace_localIntegralGL

section
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
  {n : ℕ}

instance borelSpace_symmetricSpace : BorelSpace (Q.BorelMatrixSpace n) := ⟨rfl⟩

theorem norm_entry_le_one_of_glIntegers (u : RamanujanSelberg.KO Q.x.v n) : (∀ i j, ‖u.1.val i j‖ ≤ 1) ∧ ∀ i j, ‖(u.1⁻¹).val i j‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := u
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, SymplecticTransfer.mem_integralGLSubgroup] at hg
  exact hg

theorem act_one_right (s : Matrix (Fin n) (Fin n) Q.x.K) : Q.act s 1 = s := by
  change (1 : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ * s * Q.entrywiseConjugate 1 = s
  rw [inv_one, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_one₄, Matrix.one_mul, Matrix.mul_one]

theorem act_cont : Continuous (fun p : Q.BorelMatrixSpace n × RamanujanSelberg.KO Q.x.v n => Q.act p.1 p.2.1.val) := by
  have e : (fun p : Q.BorelMatrixSpace n × RamanujanSelberg.KO Q.x.v n => Q.act p.1 p.2.1.val) =
      fun p => ((p.2.1)⁻¹).val * p.1 * (p.2.1.val.map Q.σ) := by
    funext p; simp [QL.act, QL.entrywiseConjugate, Matrix.coe_units_inv]
  rw [e]
  have h1 : Continuous fun p : Q.BorelMatrixSpace n × RamanujanSelberg.KO Q.x.v n => p.2.1 := continuous_subtype_val.comp continuous_snd
  exact ((Units.continuous_coe_inv.comp h1).matrix_mul continuous_fst).matrix_mul
    ((Units.continuous_val.comp h1).matrix_map Q.cont)

theorem continuous_act_left₂ (g : Q.x.G n) : Continuous (fun s : Q.BorelMatrixSpace n => Q.act s g.val) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

def rightActionHomeomorph (g : Q.x.G n) : Q.BorelMatrixSpace n ≃ₜ Q.BorelMatrixSpace n where
  toFun s := Q.act s g.val
  invFun s := Q.act s (g⁻¹).val
  left_inv s := by
    change Q.act (Q.act s g.val) (g⁻¹).val = s
    rw [← ArtinGaloisProofs.InertUnramifiedVector.act_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, act_one_right]
  right_inv s := by
    change Q.act (Q.act s (g⁻¹).val) g.val = s
    rw [← ArtinGaloisProofs.InertUnramifiedVector.act_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, act_one_right]
  continuous_toFun := continuous_act_left₂ Q g
  continuous_invFun := continuous_act_left₂ Q g⁻¹

theorem integ_act (μ : Measure (Q.BorelMatrixSpace n)) (g : Q.x.G n) (hinv : μ.map (fun s : Q.BorelMatrixSpace n => (Q.act s g.val : Q.BorelMatrixSpace n)) = μ)
    (f : Q.BorelMatrixSpace n → ℂ) : ∫ s, f s ∂μ = ∫ s, f (Q.act s g.val) ∂μ := by
  conv_lhs => rw [← hinv]
  exact integral_map_equiv (rightActionHomeomorph Q g).toMeasurableEquiv f

def SymmetricSpaceIntegralPoints : Set (Q.BorelMatrixSpace n) := {s | Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1}

theorem act_one_mem_symmetricSpaceIntegralPoints (u : RamanujanSelberg.KO Q.x.v n) : Q.act 1 u.1.val ∈ SymmetricSpaceIntegralPoints Q := by
  have hu : IsUnit u.1.val.det := (Matrix.isUnit_iff_isUnit_det _).1 u.1.isUnit
  refine ArtinGaloisProofs.InertUnramifiedVector.act_int Q 1 u.1.val hu (norm_entry_le_one_of_glIntegers Q u).1 ?_ ⟨?_, ?_⟩
  · intro i j; rw [← Matrix.coe_units_inv]; exact (norm_entry_le_one_of_glIntegers Q u).2 i j
  · change (1 : Matrix (Fin n) (Fin n) Q.x.K) * Q.entrywiseConjugate 1 = 1
    rw [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_one₄, Matrix.one_mul]
  · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem act_mem_iff (s : Q.BorelMatrixSpace n) (u : RamanujanSelberg.KO Q.x.v n) : Q.act s u.1.val ∈ SymmetricSpaceIntegralPoints Q ↔ s ∈ SymmetricSpaceIntegralPoints Q :=
  ArtinGaloisProofs.InertUnramifiedVector.act_iff Q s u.1 (norm_entry_le_one_of_glIntegers Q u).1 (norm_entry_le_one_of_glIntegers Q u).2

theorem act_meas : @Measurable (Q.BorelMatrixSpace n × RamanujanSelberg.KO Q.x.v n) (Q.BorelMatrixSpace n)
    (@Prod.instMeasurableSpace _ _ _
      (LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x n)) _
    (fun p => Q.act p.1 p.2.1.val) := by
  let _ := LocalCorrespondence.LF.instMeasurableSpaceSubtypeGeneralLinearGroupFinAdicCompletionRingOfIntegersFVMemSubgroupKO Q.x n
  have _ : BorelSpace (RamanujanSelberg.KO Q.x.v n) := ⟨rfl⟩
  have _ : SecondCountableTopology (Q.BorelMatrixSpace n) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → Q.x.K))
  have _ : OpensMeasurableSpace (Q.BorelMatrixSpace n) := inferInstance
  have _ : SecondCountableTopologyEither (Q.BorelMatrixSpace n) (RamanujanSelberg.KO Q.x.v n) := secondCountableTopologyEither_of_left _ _
  have _ : OpensMeasurableSpace (Q.BorelMatrixSpace n × RamanujanSelberg.KO Q.x.v n) := Prod.opensMeasurableSpace
  exact (act_cont Q).measurable

end
end ArtinGaloisProofs.InertUnfolding
