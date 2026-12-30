import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
structure MatFr (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) where
  SB : Z.SB = ∅
  e : FiniteAdelicUnits₃ E 𝔅 ≃ₜ* GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  α : 𝔅 ≃ₐ[E] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) E
  rat_e : ∀ b : 𝔅ˣ, (e (rat b)).val = (α b.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  g : ∀ w : Pl E, GL (Fin (2 * n + 1)) (Fv E w)
  g_mem : ∀ w, g w ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))
  loc : ∀ w (hw : w ∉ Z.SB) (x : FiniteAdelicUnits₃ E 𝔅), Z.gl hw (prW w x) = g w * SimpleTraceFormula.cp w (e x) * (g w)⁻¹
  gi : A.I → GL (Fin (2 * n + 1)) ℂ
  gi_unit : ∀ i, (gi i).valᴴ * (gi i).val = 1
  arc : ∀ i b, A.ψ i b = (gi i).val * (α b).map (A.φ i) * ((gi i)⁻¹).val
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

instance : StarModule E (MatrixAlgebraWithInvolution₂ n E) := ⟨fun r x => by
  show OddFormMatrix n E * (r • x.m)ᴴ * OddFormMatrix n E = star r • (OddFormMatrix n E * x.mᴴ * OddFormMatrix n E)
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

instance : FiniteDimensional E (MatrixAlgebraWithInvolution₂ n E) := inferInstanceAs (FiniteDimensional E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E))

namespace MatrixAlgebraFrames

variable (n) in
def TensorMatrixAlgEquiv₂ (A : Type) [CommRing A] [Algebra E A] : A ⊗[E] MatrixAlgebraWithInvolution₂ n E ≃ₐ[A] Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (OddUnitaryIndex n) E A).symm.toRingEquiv) fun a => by
    show (matrixEquivTensor (OddUnitaryIndex n) E A).symm (a ⊗ₜ 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_eq_smul_one]

theorem tensorMatrixAlgEquiv_tmul₂ (A : Type) [CommRing A] [Algebra E A] (a : A) (m : MatrixAlgebraWithInvolution₂ n E) :
    TensorMatrixAlgEquiv₂ n A (a ⊗ₜ m) = a • m.m.map (algebraMap E A) := rfl

variable (n) in
def MatrixBaseChangeEquiv (A : Type) [CommRing A] [Algebra E A] :
    A ⊗[E] MatrixAlgebraWithInvolution₂ n E ≃ₐ[A] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) A :=
  (TensorMatrixAlgEquiv₂ n A).trans (Matrix.reindexAlgEquiv A A (ixE n))

def hU {R A B : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsModuleTopology R A] [Ring B] [Algebra R B] [TopologicalSpace B]
    [IsModuleTopology R B] (f : A ≃ₐ[R] B) : Aˣ ≃ₜ* Bˣ :=
  haveI := IsModuleTopology.toContinuousAdd R A
  haveI := IsModuleTopology.toContinuousAdd R B
  have c1 : Continuous f := IsModuleTopology.continuous_of_linearMap f.toLinearMap
  have c2 : Continuous f.symm := IsModuleTopology.continuous_of_linearMap f.symm.toLinearMap
  { toMulEquiv := Units.mapEquiv f.toRingEquiv.toMulEquiv,
    continuous_toFun := Units.continuous_iff.2 ⟨c1.comp Units.continuous_val, c1.comp Units.continuous_coe_inv⟩,
    continuous_invFun := Units.continuous_iff.2 ⟨c2.comp Units.continuous_val, c2.comp Units.continuous_coe_inv⟩ }

theorem hU_val_eq_apply {R A B : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] [IsModuleTopology R A] [Ring B] [Algebra R B] [TopologicalSpace B]
    [IsModuleTopology R B] (f : A ≃ₐ[R] B) (x : Aˣ) : (hU f x).val = f x.val := rfl

instance instIsModuleTopologyAdelic : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) := ⟨rfl⟩
instance isModuleTopology_localisedAlgebra (w : Pl E) : IsModuleTopology (Fv E w) (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w) := ⟨rfl⟩
instance imM (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (N : ℕ) :
    IsModuleTopology A (Matrix (Fin N) (Fin N) A) :=
  inferInstanceAs (IsModuleTopology A (Fin N → Fin N → A))

variable (n) in
def eH : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) ≃ₜ* GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := hU (MatrixBaseChangeEquiv n (AutomorphicRepresentationsGL.FiniteAdeles₄ E))

variable (n) in
def ψw (w : Pl E) : LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w ≃ₐ[Fv E w] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w) := MatrixBaseChangeEquiv n (Fv E w)

theorem ev_eq (w : Pl E) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : DefiniteUnitaryGroup.ev w a = AutomorphicRepresentationsGL.ev w a := rfl

theorem MT_tensorMap_ev (w : Pl E) (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) :
    TensorMatrixAlgEquiv₂ n (Fv E w) (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E (MatrixAlgebraWithInvolution₂ n E)) x) = (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x).map (AutomorphicRepresentationsGL.ev w) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.map_add _ (map_add _)]
  | tmul a m =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorMatrixAlgEquiv_tmul₂, tensorMatrixAlgEquiv_tmul₂]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [← ev_eq, ← ev_eq, (DefiniteUnitaryGroup.ev w).commutes]

end MatrixAlgebraFrames
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem alg_star (a : E) : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star a) = star (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a) :=
  ((UnitaryLift.cA E).ext a).symm

theorem tensorMatrixAlgEquiv_star₂ (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = OddFormMatrix n _ * (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ * OddFormMatrix n _ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a m =>
    rw [TensorProduct.star_tmul, tensorMatrixAlgEquiv_tmul₂, tensorMatrixAlgEquiv_tmul₂]
    show star a • (OddFormMatrix n E * m.mᴴ * OddFormMatrix n E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) =
      OddFormMatrix n _ * (a • m.m.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ * OddFormMatrix n _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.oddFormMatrix_map, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_map _ alg_star]

def Mw (w : Pl E) (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w) := (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x).map (AutomorphicRepresentationsGL.ev w)

def Sv (A : Type) [CommRing A] : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A := (OddFormMatrix n ℤ).map (Int.castRingHom A)

theorem SG_eq_Sv (A : Type) [CommRing A] [StarRing A] : OddFormMatrix n A = Sv A := (UnitaryLift.oddFormMatrix_map (Int.castRingHom A)).symm

theorem Mw_star_eq_form_conj_transpose {w u : Pl E} (h : cP w = u) (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) :
    Mw u (star x) = Sv _ * ((Mw w x).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ * Sv _ := by
  rw [Mw, tensorMatrixAlgEquiv_star₂, Matrix.map_mul, Matrix.map_mul, SG_eq_Sv, Sv, Matrix.map_map]
  have e : (AutomorphicRepresentationsGL.ev u) ∘ (Int.castRingHom (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = Int.castRingHom (Fv E u) := funext fun z => by simp
  rw [e]
  congr 2
  refine Matrix.ext fun i j => ?_
  show (UnitaryLift.cA E).c ((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) j i) u = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h (((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) j i) w)
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _

theorem intM_Sv (w : Pl E) : SymplecticTransfer.IsIntegralMatrix₃ w (Sv (n := n) (Fv E w)) := fun i j => by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [Sv, UnitaryLift.OddFormMatrix, UnitaryLift.EvenFormMatrix, Matrix.one_apply] <;> split_ifs <;> simp

theorem Sv_mul_self (A : Type) [CommRing A] : Sv (n := n) A * Sv A = 1 := by
  rw [Sv, ← Matrix.map_mul, UnitaryLift.oddFormMatrix_mul_self, Matrix.map_one _ (map_zero _) (map_one _)]

theorem norm_det_Sv (w : Pl E) : ‖(Sv (n := n) (Fv E w)).det‖ = 1 := by
  have h := congrArg Matrix.det (Sv_mul_self (n := n) (Fv E w))
  rw [Matrix.det_mul, Matrix.det_one] at h
  have h2 : ‖(Sv (n := n) (Fv E w)).det‖ * ‖(Sv (n := n) (Fv E w)).det‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg (Sv (n := n) (Fv E w)).det, mul_self_nonneg (‖(Sv (n := n) (Fv E w)).det‖ - 1)]

def IsIntegralUnitDet₂ (w : Pl E) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) : Prop := SymplecticTransfer.IsIntegralMatrix₃ w M ∧ ‖M.det‖ = 1

theorem KI_form_conj_transpose {w u : Pl E} (h : cP w = u) {M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)} (hM : IsIntegralUnitDet₂ w M) :
    IsIntegralUnitDet₂ u (Sv _ * (M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ * Sv _) := by
  have hn : ∀ a, ‖DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h a‖ = ‖a‖ := fun a => UnitaryLift.norm_cL h a
  have h1 : SymplecticTransfer.IsIntegralMatrix₃ u (M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ := fun i j => by
    rw [Matrix.transpose_apply, Matrix.map_apply, hn]; exact hM.1 j i
  have h2 : SymplecticTransfer.IsIntegralMatrix₃ u (Sv (n := n) (Fv E u) * (M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ) := SymplecticTransfer.IsIntegralMatrix₃.mul (intM_Sv u) h1
  refine ⟨SymplecticTransfer.IsIntegralMatrix₃.mul h2 (intM_Sv u), ?_⟩
  · have hd : (M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h)).det = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h M.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd, norm_mul, norm_mul, hn, hM.2, norm_det_Sv, one_mul,
      one_mul]

theorem mem_integralGL_iff_KI_of_reindex {w : Pl E} (g : GL (Fin (2 * n + 1)) (Fv E w)) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w))
    (hg : g.val = Matrix.reindex (ixE n) (ixE n) M) : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) ↔ IsIntegralUnitDet₂ w M := by
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det, hg, AdelicMatching.intM_reindex_iff, Matrix.det_reindex_self]; rfl

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable (n) in
def localUnitsEquivGL (w : Pl E) : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ ≃ₜ* GL (Fin (2 * n + 1)) (Fv E w) := hU (ψw n w)

variable (n) in
def Kw (w : Pl E) : Subgroup (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ :=
  (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))).comap (Units.map (ψw n w).toRingEquiv.toRingHom.toMonoidHom)

theorem mem_Kw_iff_mem_integralGL {w : Pl E} (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) : y ∈ Kw n w ↔ localUnitsEquivGL n w y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := Iff.rfl

theorem cpe (w : Pl E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : localUnitsEquivGL n w (prW w x) = SimpleTraceFormula.cp w (eH n x) := Units.ext (by
  show Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (Fv E w) (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E _) x.val)) =
    (Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val)).map (AutomorphicRepresentationsGL.ev w)
  rw [MT_tensorMap_ev, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_map])

theorem localUnitsEquivGL_prW_val (w : Pl E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    (localUnitsEquivGL n w (prW w x)).val = Matrix.reindex (ixE n) (ixE n) (Mw w x.val) := by
  rw [cpe]
  show (Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val)).map (AutomorphicRepresentationsGL.ev w) = _
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map]; rfl

theorem prW_mem_Kw_iff (w : Pl E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : prW w x ∈ Kw n w ↔ IsIntegralUnitDet₂ w (Mw w x.val) :=
  mem_integralGL_iff_KI_of_reindex _ _ (localUnitsEquivGL_prW_val w x)

theorem K_star' (w : Pl E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) (h : prW w x ∈ Kw n w) : prW (cP w) (star x) ∈ Kw n (cP w) := by
  rw [prW_mem_Kw_iff] at *
  rw [show (star x).val = star x.val from rfl, Mw_star_eq_form_conj_transpose rfl]
  exact KI_form_conj_transpose rfl h

theorem star_loc' (w : Pl E) (x y : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) (h : prW w x = prW w y) :
    prW (cP w) (star x) = prW (cP w) (star y) := by
  have e : Mw w x.val = Mw w y.val := (Matrix.reindex (ixE n) (ixE n)).injective (by rw [← localUnitsEquivGL_prW_val, ← localUnitsEquivGL_prW_val, h])
  refine (localUnitsEquivGL n _).injective (Units.ext ?_)
  rw [localUnitsEquivGL_prW_val, localUnitsEquivGL_prW_val, show (star x).val = star x.val from rfl, show (star y).val = star y.val from rfl,
    Mw_star_eq_form_conj_transpose rfl, Mw_star_eq_form_conj_transpose rfl, e]

variable (n) in
def prv (v : V E) : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) →* LocalInvolutionMatrixUnits n v :=
  (Units.map ((RingHom.mapMatrix (UnitaryLift.prf v)).comp (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toRingEquiv.toRingHom).toMonoidHom :
    FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) →* (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v))ˣ)

theorem prv_val_eq_map (v : V E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : (prv n v x).val.m = (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v) := rfl

theorem prv_map_star (v : V E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : prv n v (star x) = star (prv n v x) := Units.ext (by
  show (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.val)).map (UnitaryLift.prf v) = OddFormMatrix n _ * ((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v))ᴴ * OddFormMatrix n _
  rw [tensorMatrixAlgEquiv_star₂, Matrix.map_mul, Matrix.map_mul, UnitaryLift.oddFormMatrix_map, Matrix.conjTranspose_map _ (UnitaryLift.finiteAdeleProjection_star v)])

theorem reindex_prv_map_evO (v : V E) (w : Ov v) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    Matrix.reindex (ixE n) (ixE n) ((prv n v x).val.m.map (evO w)) = ψw n w.1 (prW w.1 x).val := by
  rw [show ψw n w.1 (prW w.1 x).val = (localUnitsEquivGL n w.1 (prW w.1 x)).val from rfl, localUnitsEquivGL_prW_val, prv_val_eq_map, Matrix.map_map]
  rfl

variable (so : SimpleTraceFormula.Soft E (2 * n + 1))
include so

theorem cont' (w : Pl E) : Continuous (prW (𝔅 := MatrixAlgebraWithInvolution₂ n E) w) := by
  have e : (prW w : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) → _) = fun x => (localUnitsEquivGL n w).symm (SimpleTraceFormula.cp w (eH n x)) :=
    funext fun x => by rw [← cpe]; simp
  rw [e]; exact (localUnitsEquivGL n w).symm.continuous.comp ((so.continuousLocalComponent w).comp (eH n).continuous)

theorem ext' (x y : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) (h : ∀ w, prW w x = prW w y) : x = y :=
  (eH n).injective (so.ext _ _ fun w => by rw [← cpe, ← cpe, h])

theorem ae' (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : ∀ᶠ w in cofinite, prW w x ∈ Kw n w :=
  (so.ae (eH n x)).mono fun w hw => by rw [mem_Kw_iff_mem_integralGL, cpe]; exact hw

theorem glue' (y : ∀ w : Pl E, (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) (hy : ∀ᶠ w in cofinite, y w ∈ Kw n w) :
    ∃ x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E), ∀ w, prW w x = y w := by
  obtain ⟨g, hg⟩ := so.glue (fun w => localUnitsEquivGL n w (y w)) (hy.mono fun w h => h)
  exact ⟨(eH n).symm g, fun w => (localUnitsEquivGL n w).injective (by rw [cpe, ContinuousMulEquiv.apply_symm_apply, hg])⟩

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (so : SimpleTraceFormula.Soft E (2 * n + 1))
include so

theorem inc_ex (w : Pl E) : ∃ i : GL (Fin (2 * n + 1)) (Fv E w) →* SimpleTraceFormula.GF E (2 * n + 1), Continuous i ∧
    (∀ g, SimpleTraceFormula.cp w (i g) = g) ∧ ∀ u, u ≠ w → ∀ g, SimpleTraceFormula.cp u (i g) = 1 := by
  obtain ⟨es, hes⟩ := so.spl {w}
  let w0 : ({w} : Finset (Pl E)) := ⟨w, Finset.mem_singleton_self w⟩
  let p : GL (Fin (2 * n + 1)) (Fv E w) →* SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ (2 * n + 1) {w} × ∀ v : ({w} : Finset (Pl E)), GLv (Fin (2 * n + 1)) v.1 :=
    (MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun v : ({w} : Finset (Pl E)) => GLv (Fin (2 * n + 1)) v.1) w0)
  refine ⟨es.symm.toMulEquiv.toMonoidHom.comp p, ?_, fun g => ?_, fun u hu g => ?_⟩
  · show Continuous fun g => es.symm (1, Pi.mulSingle w0 g)
    exact (map_continuous es.symm).comp (continuous_const.prodMk
      (continuous_mulSingle (A := fun v : ({w} : Finset (Pl E)) => GLv (Fin (2 * n + 1)) v.1) w0))
  · have := (hes (es.symm (p g))).1 w0
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    show SimpleTraceFormula.cp (w0 : Pl E) (es.symm (p g)) = g
    rw [← this]
    show Pi.mulSingle (M := fun v : ({w} : Finset (Pl E)) => GLv (Fin (2 * n + 1)) v.1) w0 g w0 = g
    exact Pi.mulSingle_eq_same _ _
  · have := (hes (es.symm (p g))).2 u (by simpa using hu)
    rw [ContinuousMulEquiv.apply_symm_apply] at this
    show SimpleTraceFormula.cp u (es.symm (p g)) = 1
    rw [← this]
    show SimpleTraceFormula.cp u (1 : SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ (2 * n + 1) {w}).1 = 1
    exact map_one _

def localUnitsInclusionMatrix (w : Pl E) : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ →* FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) :=
  (eH n).symm.toMulEquiv.toMonoidHom.comp ((inc_ex so w).choose.comp (localUnitsEquivGL n w).toMulEquiv.toMonoidHom)

theorem continuous_localUnitsInclusionMatrix (w : Pl E) : Continuous (localUnitsInclusionMatrix so w) :=
  (eH n).symm.continuous.comp ((inc_ex so w).choose_spec.1.comp (localUnitsEquivGL n w).continuous)

theorem prW_localUnitsInclusionMatrix_self (w : Pl E) (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) : prW w (localUnitsInclusionMatrix so w y) = y := (localUnitsEquivGL n w).injective (by
  rw [cpe]; show SimpleTraceFormula.cp w ((eH n) ((eH n).symm _)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]; exact (inc_ex so w).choose_spec.2.1 _)

theorem prW_localUnitsInclusionMatrix_of_ne (w : Pl E) (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) (u : Pl E) (hu : u ≠ w) : prW u (localUnitsInclusionMatrix so w y) = 1 :=
  (localUnitsEquivGL n u).injective (by
    rw [cpe, map_one]; show SimpleTraceFormula.cp u ((eH n) ((eH n).symm _)) = _
    rw [ContinuousMulEquiv.apply_symm_apply]; exact (inc_ex so w).choose_spec.2.2 u hu _)

theorem nhd' (X : Set (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))) (hX : X ∈ 𝓝 (1 : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))) :
    ∃ (S : Finset (Pl E)) (Y : ∀ w : Pl E, Set (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ), (∀ w, Y w ∈ 𝓝 1) ∧
      ∀ x, (∀ w ∈ S, prW w x ∈ Y w) → (∀ w, prW w x ∈ Kw n w) → x ∈ X := by
  have hX' : (eH n).symm ⁻¹' X ∈ 𝓝 (1 : SimpleTraceFormula.GF E (2 * n + 1)) :=
    (map_continuous (eH n).symm).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hX)
  obtain ⟨S, V, hV, hS⟩ := so.nhd _ hX'
  refine ⟨S, fun w => localUnitsEquivGL n w ⁻¹' V w, fun w => (map_continuous (localUnitsEquivGL n w)).continuousAt.preimage_mem_nhds
    (by rw [map_one]; exact hV w), fun x h1 h2 => ?_⟩
  have := hS (eH n x) (fun v hv => by rw [← cpe]; exact h1 v hv) (fun v _ => by rw [← cpe]; exact h2 v)
  simpa using this

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (so : SimpleTraceFormula.Soft E (2 * n + 1))
include so

theorem lev' (J : ∀ w : Pl E, Subgroup (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) (hJ : ∀ w, IsOpen (J w : Set (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) ∧ J w ≤ Kw n w)
    (hae : ∀ᶠ w in cofinite, J w = Kw n w) :
    IsOpen {x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) | ∀ w, prW w x ∈ J w} ∧ IsCompact {x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) | ∀ w, prW w x ∈ J w} := by
  let Q : ∀ w : Pl E, Set (GLv (Fin (2 * n + 1)) w) := fun w => localUnitsEquivGL n w '' J w
  have hmem : ∀ w (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ), localUnitsEquivGL n w y ∈ Q w ↔ y ∈ J w := fun w y => (localUnitsEquivGL n w).injective.mem_set_image
  have hset : {x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) | ∀ w, prW w x ∈ J w} = eH n ⁻¹' {g | ∀ w, SimpleTraceFormula.cp w g ∈ Q w} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← cpe, hmem]
  have hQK : ∀ w, Q w ⊆ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := by
    rintro w _ ⟨y, hy, rfl⟩; exact (mem_Kw_iff_mem_integralGL y).1 ((hJ w).2 hy)
  have hQe : ∀ w, J w = Kw n w → Q w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := fun w h =>
    Set.Subset.antisymm (hQK w) fun g hg => ⟨(localUnitsEquivGL n w).symm g, by
      rw [h, SetLike.mem_coe, mem_Kw_iff_mem_integralGL, ContinuousMulEquiv.apply_symm_apply]; exact hg, ContinuousMulEquiv.apply_symm_apply _ _⟩
  have hQo : ∀ w, IsOpen (Q w) := fun w => (localUnitsEquivGL n w).toHomeomorph.isOpenMap _ (hJ w).1
  have hQc : ∀ w, IsCompact (Q w) := fun w => by
    have := (so.hasCompactOpenSubgroupBasis_local w).toIsTopologicalGroup
    let H : Subgroup (GLv (Fin (2 * n + 1)) w) := (J w).map (localUnitsEquivGL n w).toMulEquiv.toMonoidHom
    have hH : (H : Set (GLv (Fin (2 * n + 1)) w)) = Q w := Subgroup.coe_map _ _
    have hc : IsClosed (Q w) := hH ▸ Subgroup.isClosed_of_isOpen H (hH ▸ hQo w)
    exact (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin (2 * n + 1))).of_isClosed_subset hc (hQK w)
  let S := (eventually_cofinite.1 hae).toFinset
  have hS : ∀ w ∉ S, Q w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := fun w hw => hQe w (by simpa [S] using hw)
  constructor
  · rw [hset]
    refine IsOpen.preimage (map_continuous (eH n)) ?_
    obtain ⟨es, hes⟩ := so.spl S
    have e2 : {g | ∀ w, SimpleTraceFormula.cp w g ∈ Q w} =
        es ⁻¹' ({y | SimpleTraceFormula.one S y = 1} ×ˢ Set.pi Set.univ fun v : S => Q v.1) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      have h1 : SimpleTraceFormula.one S (es g).1 = 1 ↔ ∀ w, SimpleTraceFormula.cp w (es g).1.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) := by
        unfold SimpleTraceFormula.one; split_ifs with h <;> simp [h]
      rw [h1]
      constructor
      · intro h
        refine ⟨fun w => ?_, fun v => ?_⟩
        · by_cases hw : w ∈ S
          · have hk := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (es g).1.2 w) hw
            rw [MonoidHom.mem_ker.1 hk]; exact one_mem _
          · rw [(hes g).2 w hw]; have := h w; rw [hS w hw] at this; exact this
        · rw [(hes g).1 v]; exact h v.1
      · rintro ⟨h1, h2⟩ w
        by_cases hw : w ∈ S
        · rw [← (hes g).1 ⟨w, hw⟩]; exact h2 ⟨w, hw⟩
        · rw [← (hes g).2 w hw, hS w hw]; exact h1 w
    rw [e2]
    exact (map_continuous es).isOpen_preimage _
      (((so.one_locConstCompact S).1.isOpen_fiber 1).prod (isOpen_set_pi Set.finite_univ fun v _ => hQo v.1))
  · rw [hset]
    exact (eH n).toHomeomorph.isCompact_preimage.2 (so.cptS S Q hQc fun v hv => (hS v hv).le)

variable (n) in
def frM : Fr E n (MatrixAlgebraWithInvolution₂ n E) where
  SB := ∅
  Conj_ne_and_conj_mem := by simp
  div := by simp
  ψ w _ := ψw n w
  K := Kw n
  K_spl _ _ _ := Iff.rfl
  K_div := by simp
  K_open w := (localUnitsEquivGL n w).toHomeomorph.isOpen_preimage.2 (SymplecticTransfer.integralGLSubgroup_open (v := w) (ι := Fin (2 * n + 1)))
  K_cpt w := (localUnitsEquivGL n w).toHomeomorph.isCompact_preimage.2 (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin (2 * n + 1)))
  pr v _ := prv n v
  projectionStar v _ x := prv_map_star v x
  pr_eq v _ w x := reindex_prv_map_evO v w x
  K_star w x h := K_star' w x h
  star_loc := star_loc'
  cont := cont' so
  ext := ext' so
  ae := ae' so
  glue := glue' so
  inc := localUnitsInclusionMatrix so
  inc_cont := continuous_localUnitsInclusionMatrix so
  inc_self := prW_localUnitsInclusionMatrix_self so
  inc_ne := prW_localUnitsInclusionMatrix_of_ne so
  lev := lev' so
  nhd := nhd' so

theorem matrixFrame_SB_eq_empty : (frM n so).SB = ∅ := rfl
theorem matrixFrame_pr_val (v : V E) (hv) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    ((frM n so).pr v hv x).val.m = (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v) := rfl
theorem matrixFrame_gl_prW (w : Pl E) (hw : w ∉ (frM n so).SB) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    (frM n so).gl hw (prW w x) = SimpleTraceFormula.cp w (eH n x) := cpe w x

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open NumberField Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex EvenUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

def r2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem r2_sq : r2 * r2 + r2 * r2 = 1 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [r2, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← mul_inv, h]
  norm_num

theorem r2_star : star r2 = r2 := Complex.conj_ofReal _

variable (n) in
def cG : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ := fromBlocks (fromBlocks (r2 • 1) (r2 • 1) (r2 • 1) (-(r2 • 1))) 0 0 1

theorem cG_sq : cG n * cG n = 1 := by
  simp only [cG, fromBlocks_multiply, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← add_smul, ← sub_eq_add_neg,
    sub_self, zero_smul, r2_sq, one_smul, fromBlocks_one]

theorem cG_star : (cG n)ᴴ = cG n := by
  simp [cG, fromBlocks_conjTranspose, conjTranspose_smul, r2_star]

variable (n) in
def sgI : OddUnitaryIndex n → ℤˣ
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr _ => 1

theorem cG_mul_SG_mul_cG_eq_diagonal : cG n * OddFormMatrix n ℂ * cG n = diagonal fun a => ((sgI n a : ℤ) : ℂ) := by
  have h1 : (fun a : OddUnitaryIndex n => ((sgI n a : ℤ) : ℂ)) =
      Sum.elim (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1)) (fun _ => 1) := by
    funext a; rcases a with (a | a) | a <;> simp [sgI]
  have h2 : (diagonal fun _ : Fin n => (-1 : ℂ)) = -1 := by rw [← diagonal_one, diagonal_neg]
  rw [h1, ← fromBlocks_diagonal, ← fromBlocks_diagonal, diagonal_one, h2]
  simp only [cG, OddFormMatrix, UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    smul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg, Matrix.neg_mul,
    Matrix.mul_neg, ← add_smul, r2_sq, one_smul, add_neg_cancel, neg_add_cancel, ← neg_add, diagonal_one]

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open NumberField Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex EvenUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable (n) in
def Rx (A : Type) [CommRing A] : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A ≃ₐ[A] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) A :=
  Matrix.reindexAlgEquiv A A (ixE n)

variable (n) in
def cF : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := Rx n ℂ (cG n)

theorem cF_mul_self : cF n * cF n = 1 := by rw [cF, ← map_mul, cG_sq, map_one]

theorem cF_conjTranspose : (cF n)ᴴ = cF n := by
  rw [cF, Rx, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex, cG_star]

theorem cc (X : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) : cF n * (cF n * X) = X := by
  rw [← Matrix.mul_assoc, cF_mul_self, Matrix.one_mul]

variable (n) in
def sgF (k : Fin (2 * n + 1)) : ℤˣ := sgI n ((ixE n).symm k)

theorem cF_mul_SG_mul_cF_eq_diagonal : cF n * Rx n ℂ (OddFormMatrix n ℂ) * cF n = diagonal fun k => ((sgF n k : ℤ) : ℂ) := by
  rw [cF, ← map_mul, ← map_mul, cG_mul_SG_mul_cG_eq_diagonal, Rx, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]; rfl

variable (n) in
def ψA (φ : E →+* ℂ) : MatrixAlgebraWithInvolution₂ n E →+* Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ where
  toFun b := cF n * Rx n ℂ (b.m.map φ) * cF n
  map_one' := by
    show cF n * Rx n ℂ ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E).map φ) * cF n = 1
    rw [Matrix.map_one _ (map_zero φ) (map_one φ), map_one, Matrix.mul_one, cF_mul_self]
  map_mul' a b := by
    show cF n * Rx n ℂ ((a.m * b.m).map φ) * cF n =
      cF n * Rx n ℂ (a.m.map φ) * cF n * (cF n * Rx n ℂ (b.m.map φ) * cF n)
    rw [Matrix.map_mul, map_mul]
    simp only [Matrix.mul_assoc, cc]
  map_zero' := by
    show cF n * Rx n ℂ ((0 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E).map φ) * cF n = 0
    rw [Matrix.map_zero _ (map_zero φ), map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by
    show cF n * Rx n ℂ ((a.m + b.m).map φ) * cF n = cF n * Rx n ℂ (a.m.map φ) * cF n + cF n * Rx n ℂ (b.m.map φ) * cF n
    rw [Matrix.map_add _ (map_add φ), map_add, Matrix.mul_add, Matrix.add_mul]

theorem ψA_apply (φ : E →+* ℂ) (b : MatrixAlgebraWithInvolution₂ n E) : ψA n φ b = cF n * Rx n ℂ (b.m.map φ) * cF n := rfl

theorem card_index_eq_two_mul_add_one : Fintype.card (OddUnitaryIndex n) = 2 * n + 1 := by simp [OddUnitaryIndex, EvenUnitaryIndex]; ring

variable (n) in
def matrixArchimedeanData : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1) where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := ⟨fun i j h => Subtype.ext (by
      have := congrArg id h; simpa [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding] using this),
    fun w => ⟨⟨w, (inferInstance : IsTotallyComplex E).isComplex w⟩, by simp [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]⟩⟩
  ψ i := ψA n (AutomorphicRepresentationsGL.coE i)
  scal i a := by
    rw [ψA_apply]
    show cF n * Rx n ℂ ((algebraMap E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E) a).map (AutomorphicRepresentationsGL.coE i)) * cF n = _
    rw [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.diagonal_map (map_zero _), Rx, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    rw [show diagonal ((fun _ => AutomorphicRepresentationsGL.coE i a) ∘ ⇑(ixE n).symm) = scalar (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.coE i a) from rfl,
      Matrix.mul_assoc, (Matrix.scalar_commute _ (fun _ => Commute.all _ _) (cF n)).eq, cc]
  sg _ := sgF n
  adj i b := by
    rw [ψA_apply, ψA_apply, ← cF_mul_SG_mul_cF_eq_diagonal]
    show cF n * Rx n ℂ ((OddFormMatrix n E * b.mᴴ * OddFormMatrix n E).map (AutomorphicRepresentationsGL.coE i)) * cF n = _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.oddFormMatrix_map, Matrix.conjTranspose_map _ (fun x =>
      IsCMField.complexEmbedding_complexConj E (AutomorphicRepresentationsGL.coE i) x), map_mul, map_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, cF_conjTranspose, Rx]
    simp only [Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex, Matrix.mul_assoc, cc]
  central := inferInstanceAs (Algebra.IsCentral E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E))
  simple := inferInstanceAs (IsSimpleRing (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E))
  dim := by
    show Module.finrank E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E) = _
    rw [Module.finrank_matrix, Module.finrank_self, card_index_eq_two_mul_add_one]; ring

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex EvenUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.MatrixAlgebraFrames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable (n) in
def cFU : GL (Fin (2 * n + 1)) ℂ := ⟨cF n, cF n, cF_mul_self, cF_mul_self⟩

theorem matrixArchimedeanData_S (i : (matrixArchimedeanData (E := E) n).I) :
    (matrixArchimedeanData (E := E) n).S i = cF n * Rx n ℂ (OddFormMatrix n ℂ) * cF n := cF_mul_SG_mul_cF_eq_diagonal.symm

theorem matrixArchimedeanData_p (i : (matrixArchimedeanData (E := E) n).I) : (matrixArchimedeanData (E := E) n).p i = n + 1 := by
  show (Finset.univ.filter fun k => sgF n k = 1).card = n + 1
  rw [Finset.card_equiv (ixE n).symm (t := Finset.univ.filter fun a => sgI n a = 1) (fun k => by rw [Finset.mem_filter, Finset.mem_filter]; simp [sgF])]
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have : (-1 : ℤˣ) ≠ 1 := by decide
  simp [sgI, this]

variable (so : SimpleTraceFormula.Soft E (2 * n + 1))

variable (n) in
def matM : MatFr (matrixArchimedeanData (E := E) n) (frM n so) where
  SB := rfl
  e := eH n
  α := Rx n E
  rat_e b := by
    show Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.val)) =
      (Matrix.reindex (ixE n) (ixE n) b.val.m).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
    rw [tensorMatrixAlgEquiv_tmul₂, one_smul, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_map]
  g _ := 1
  g_mem _ := one_mem _
  loc w hw x := by rw [matrixFrame_gl_prW]; simp
  gi _ := cFU n
  gi_unit _ := by show (cF n)ᴴ * cF n = 1; rw [cF_conjTranspose, cF_mul_self]
  arc i b := by
    show cF n * Rx n ℂ (b.m.map (AutomorphicRepresentationsGL.coE (i : AutomorphicRepresentationsGL.CP E))) * cF n =
      cF n * (Matrix.reindex (ixE n) (ixE n) b.m).map (AutomorphicRepresentationsGL.coE (i : AutomorphicRepresentationsGL.CP E)) * cF n
    rw [Rx, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_map]

theorem matM_g_eq_one (w : Pl E) : (matM n so).g w = 1 := rfl
theorem matM_alpha_eq_reindex (b : MatrixAlgebraWithInvolution₂ n E) : (matM n so).α b = Matrix.reindex (ixE n) (ixE n) b.m := rfl
theorem matM_e_val_eq_reindex (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    ((matM n so).e x).val = Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val) := rfl

instance instIsModuleTopologyOverRing (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsModuleTopology A (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) :=
  inferInstanceAs (IsModuleTopology A (OddUnitaryIndex n → OddUnitaryIndex n → A))

omit so in
variable (n) in
def eG : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) ≃ₜ* GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := hU (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E))

omit so in
theorem form_conjTranspose_mul_eq_one_iff (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    OddFormMatrix n _ * Mᴴ * OddFormMatrix n _ * M = 1 ↔ M * OddFormMatrix n _ * Mᴴ = OddFormMatrix n _ := by
  constructor
  · intro h
    have h' := mul_eq_one_comm.1 h
    calc M * OddFormMatrix n _ * Mᴴ = M * (OddFormMatrix n _ * Mᴴ * OddFormMatrix n _) * OddFormMatrix n _ := by
          simp only [Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self, Matrix.mul_one]
      _ = OddFormMatrix n _ := by rw [h', Matrix.one_mul]
  · intro h
    refine mul_eq_one_comm.1 ?_
    calc M * (OddFormMatrix n _ * Mᴴ * OddFormMatrix n _) = (M * OddFormMatrix n _ * Mᴴ) * OddFormMatrix n _ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, UnitaryLift.oddFormMatrix_mul_self]

omit so in
theorem star_mul_self_eq_one_iff_mem_GG (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : star x * x = 1 ↔ eG n x ∈ UnitaryLift.GG n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  change _ ↔ (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val) * OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val)ᴴ = OddFormMatrix n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  rw [← form_conjTranspose_mul_eq_one_iff, ← tensorMatrixAlgEquiv_star₂, ← map_mul]
  have e : star x * x = 1 ↔ star x.val * x.val = 1 :=
    ⟨fun h => by show (star x * x).val = (1 : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)).val; rw [h], fun h => Units.ext h⟩
  rw [e]
  exact ⟨fun h => by rw [h, map_one], fun h => (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective (by rw [h, map_one])⟩

omit so in
variable (n) in
def eGF : FiniteAdelicUnitaryGroup₃ E (MatrixAlgebraWithInvolution₂ n E) ≃ₜ* UnitaryLift.GG n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  toFun x := ⟨eG n x.1, (star_mul_self_eq_one_iff_mem_GG x.1).1 x.2⟩
  invFun g := ⟨(eG n).symm g.1, (star_mul_self_eq_one_iff_mem_GG _).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv x := Subtype.ext ((eG n).symm_apply_apply x.1)
  right_inv g := Subtype.ext ((eG n).apply_symm_apply g.1)
  map_mul' x y := Subtype.ext (map_mul (eG n) x.1 y.1)
  continuous_toFun := ((map_continuous (eG n)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map_continuous (eG n).symm).comp continuous_subtype_val).subtype_mk _

end UnitaryBaseChange.MatrixAlgebraFrames
end
end
