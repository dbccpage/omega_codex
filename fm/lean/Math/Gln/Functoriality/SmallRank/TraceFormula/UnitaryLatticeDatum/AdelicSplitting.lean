import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SymmetricSpace
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open UnitaryLift (V OddUnitaryIndex OddFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace AdelicUnitarySplitting
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)

instance imG (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsModuleTopology A (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) :=
  inferInstanceAs (IsModuleTopology A (OddUnitaryIndex n → OddUnitaryIndex n → A))

def hM : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) ≃ₜ* GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := MatrixAlgebraFrames.hU (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E))

def fS : UnitaryLift.AdelicOddUnitary E n →* GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  (Matrix.GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).comp (UnitaryLift.UG (OddFormMatrix n (AdeleRingProduct E))).subtype

variable {E n}

theorem finiteAdelicMatrixHom_val (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : (hM E n x).val = MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val := rfl

theorem fS_val (x : UnitaryLift.AdelicOddUnitary E n) : (fS E n x).val = (UnitaryLift.mat x).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := rfl

theorem memU_iff (g : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : g ∈ UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) ↔
    (hM E n g).val * OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (hM E n g).valᴴ = OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  rw [finiteAdelicMatrixHom_val]
  set M := MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) g.val with hMd
  have hS : OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 1 := UnitaryLift.oddFormMatrix_mul_self
  have hst : MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star g.val) = OddFormMatrix n _ * Mᴴ * OddFormMatrix n _ := MatrixAlgebraFrames.tensorMatrixAlgEquiv_star₂ _
  constructor
  · intro h
    have h1 : star g.val * g.val = 1 := congrArg Units.val h
    have h2 := congrArg (MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h1
    rw [map_mul, hst, map_one, ← hMd] at h2
    have h3 : M * (OddFormMatrix n _ * Mᴴ * OddFormMatrix n _) = 1 := mul_eq_one_comm.1 h2
    calc M * OddFormMatrix n _ * Mᴴ = M * (OddFormMatrix n _ * Mᴴ * OddFormMatrix n _) * OddFormMatrix n _ := by
          simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = OddFormMatrix n _ := by rw [h3, Matrix.one_mul]
  · intro h
    have h3 : M * (OddFormMatrix n _ * Mᴴ * OddFormMatrix n _) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
    have h2 : OddFormMatrix n _ * Mᴴ * OddFormMatrix n _ * M = 1 := mul_eq_one_comm.1 h3
    refine Units.ext ((MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective ?_)
    show MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star g.val * g.val) = MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 1
    rw [map_mul, hst, map_one, ← hMd, h2]

theorem sG_mem_UG_iff (y : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : UnitaryWhittaker.Pl.sG y ∈ UnitaryLift.UG (OddFormMatrix n (AdeleRingProduct E)) ↔
    y.val * OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y.valᴴ = OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  show UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding y.val * OddFormMatrix n (AdeleRingProduct E) * (UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding y.val)ᴴ = OddFormMatrix n (AdeleRingProduct E) ↔ _
  constructor
  · intro h
    have h1 : (UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding y.val * OddFormMatrix n (AdeleRingProduct E) * (UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding y.val)ᴴ).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) =
        (OddFormMatrix n (AdeleRingProduct E)).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by rw [h]
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.oddFormMatrix_map,
      Matrix.conjTranspose_map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (fun _ => rfl)] at h1
    exact h1
  · intro h
    refine UnitaryWhittaker.Pl.mat_ext (fun w => ?_) fun v => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ (UnitaryLift.eC_map_star w), UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding_map_complexEval, UnitaryLift.oddFormMatrix_map]
      simp
    · rw [Matrix.map_mul, Matrix.map_mul, Matrix.conjTranspose_map _ (UnitaryLift.adeleProjection_star v), UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding_map_adeleProjection, UnitaryLift.oddFormMatrix_map,
        ← Matrix.conjTranspose_map _ (UnitaryLift.finiteAdeleProjection_star v), ← UnitaryLift.oddFormMatrix_map (UnitaryLift.prf v), ← Matrix.map_mul, ← Matrix.map_mul, h]

variable (E n) in
def eFin : UnitaryLift.FiniteAdelicSubgroup E n ≃ₜ* FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) where
  toFun h := ⟨(hM E n).symm (UnitaryWhittaker.Pl.FinitePartGL h), (memU_iff _).2 (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact (sG_mem_UG_iff _).1 (by rw [UnitaryWhittaker.Pl.sG_Fp_eq_val]; exact h.1.2))⟩
  invFun g := ⟨⟨UnitaryWhittaker.Pl.sG (hM E n g.1), (sG_mem_UG_iff _).2 ((memU_iff _).1 g.2)⟩,
    UnitaryWhittaker.Pl.mem_finiteAdelicSubgroup.2 fun w => Subtype.ext (Units.ext (UnitaryWhittaker.Pl.finiteAdelicMatrixEmbedding_map_complexEval _ w))⟩
  left_inv h := Subtype.ext (Subtype.ext (by
    show UnitaryWhittaker.Pl.sG (hM E n ((hM E n).symm (UnitaryWhittaker.Pl.FinitePartGL h))) = h.1.1
    rw [ContinuousMulEquiv.apply_symm_apply, UnitaryWhittaker.Pl.sG_Fp_eq_val]))
  right_inv g := Subtype.ext ((hM E n).injective (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact Units.ext (Matrix.ext fun i j => rfl)))
  map_mul' a b := Subtype.ext (by
    show (hM E n).symm (UnitaryWhittaker.Pl.FinitePartGL (a * b)) = (hM E n).symm (UnitaryWhittaker.Pl.FinitePartGL a) * (hM E n).symm (UnitaryWhittaker.Pl.FinitePartGL b)
    rw [← map_mul]
    exact congrArg _ (map_mul (Matrix.GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) a.1.1 b.1.1))
  continuous_toFun := ((hM E n).symm.continuous.comp UnitaryWhittaker.Pl.Fp_cont).subtype_mk _
  continuous_invFun := ((UnitaryWhittaker.Pl.continuous_sG.comp ((hM E n).continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem hM_eFin_eq_fS (h : UnitaryLift.FiniteAdelicSubgroup E n) : hM E n (eFin E n h).1 = fS E n h.1 :=
  ContinuousMulEquiv.apply_symm_apply _ _

theorem finitePart_infinitePart_eq_one (x : UnitaryLift.AdelicOddUnitary E n) : fS E n (UnitaryWhittaker.Pl.iP x) = 1 := Units.ext (by
  rw [fS_val, UnitaryWhittaker.Pl.iP, UnitaryWhittaker.Pl.mat_infiniteEmbedding]
  ext a b
  rfl)

def pc {A B C D : Type} [Mul A] [Mul B] [Mul C] [Mul D] [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (f : A ≃ₜ* B) (g : C ≃ₜ* D) : A × C ≃ₜ* B × D where
  toFun x := (f x.1, g x.2)
  invFun y := (f.symm y.1, g.symm y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' a b := by simp
  continuous_toFun := (f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd)
  continuous_invFun := (f.symm.continuous.comp continuous_fst).prodMk (g.symm.continuous.comp continuous_snd)

variable (E n) in
def eS : UnitaryLift.AdelicOddUnitary E n ≃ₜ* (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) × FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) :=
  UnitaryWhittaker.Pl.eProd.symm.trans (pc UnitaryWhittaker.Pl.eInf.symm (eFin E n))

theorem eS_fst_eq_pC (x : UnitaryLift.AdelicOddUnitary E n) (w) : (eS E n x).1 w = UnitaryLift.archimedeanProjection w x :=
  show UnitaryLift.archimedeanProjection w (UnitaryWhittaker.Pl.iP x) = UnitaryLift.archimedeanProjection w x from UnitaryWhittaker.Pl.complexProjection_infiniteEmbedding _ w

theorem hM_eS_snd_eq_fS (x : UnitaryLift.AdelicOddUnitary E n) : hM E n (eS E n x).2.1 = fS E n x := by
  show hM E n (eFin E n ⟨(UnitaryWhittaker.Pl.iP x)⁻¹ * x, UnitaryWhittaker.Pl.fP_mem x⟩).1 = _
  rw [hM_eFin_eq_fS, map_mul, map_inv, finitePart_infinitePart_eq_one, inv_one, one_mul]

end AdelicUnitarySplitting
open AdelicUnitarySplitting

theorem adelicUnitary_split : UnitaryAdelicSplitting := by
  intro E _ _ _ n ψ hU hn hP
  refine ⟨eS E n, fun x w => eS_fst_eq_pC x w, fun x v => ?_, fun b b' h => ?_⟩
  · have e : MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (eS E n x).2.1.1 = (UnitaryLift.mat x).map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
      congrArg Units.val (hM_eS_snd_eq_fS x)
    rw [e, Matrix.map_map]
    rfl
  · refine Subtype.ext ((hM E n).injective ?_)
    rw [hM_eS_snd_eq_fS]
    refine Units.ext ?_
    rw [fS_val, finiteAdelicMatrixHom_val]
    show _ = MatrixAlgebraFrames.TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.1.val)
    rw [MatrixAlgebraFrames.tensorMatrixAlgEquiv_tmul₂, one_smul, ← h]
    rfl
end UnitaryBaseChange
