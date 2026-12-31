import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
def MatrixWithAdjointInvolution (A : Type) : Type := Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A
section ms
variable {A : Type} [CommRing A] [StarRing A]
instance : Ring (MatrixWithAdjointInvolution A) := inferInstanceAs (Ring (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A))
instance {R : Type} [CommRing R] [Algebra R A] : Algebra R (MatrixWithAdjointInvolution A) := inferInstanceAs (Algebra R (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A))
abbrev MatrixWithAdjointInvolution.m (x : MatrixWithAdjointInvolution A) : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A := x
instance : StarRing (MatrixWithAdjointInvolution A) where
  star x := EvenFormMatrix 2 A * x.mᴴ * EvenFormMatrix 2 A
  star_involutive x := by
    show EvenFormMatrix 2 A * (EvenFormMatrix 2 A * x.mᴴ * EvenFormMatrix 2 A)ᴴ * EvenFormMatrix 2 A = x.m
    simp only [Matrix.conjTranspose_mul, UnitaryLift.evenFormMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  star_mul x y := by
    show EvenFormMatrix 2 A * (x.m * y.m)ᴴ * EvenFormMatrix 2 A = EvenFormMatrix 2 A * y.mᴴ * EvenFormMatrix 2 A * (EvenFormMatrix 2 A * x.mᴴ * EvenFormMatrix 2 A)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (EvenFormMatrix 2 A) (EvenFormMatrix 2 A), UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  star_add x y := by
    show EvenFormMatrix 2 A * (x.m + y.m)ᴴ * EvenFormMatrix 2 A = EvenFormMatrix 2 A * x.mᴴ * EvenFormMatrix 2 A + EvenFormMatrix 2 A * y.mᴴ * EvenFormMatrix 2 A
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
end ms
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance : StarModule E (MatrixWithAdjointInvolution E) := ⟨fun r x => by
  show EvenFormMatrix 2 E * (r • x.m)ᴴ * EvenFormMatrix 2 E = star r • (EvenFormMatrix 2 E * x.mᴴ * EvenFormMatrix 2 E)
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]⟩
instance : FiniteDimensional E (MatrixWithAdjointInvolution E) := inferInstanceAs (FiniteDimensional E (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E))
def TensorMatrixAlgEquiv₃ (A : Type) [CommRing A] [Algebra E A] : A ⊗[E] MatrixWithAdjointInvolution E ≃ₐ[A] Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (EvenUnitaryIndex 2) E A).symm.toRingEquiv) fun a => by
    show (matrixEquivTensor (EvenUnitaryIndex 2) E A).symm (a ⊗ₜ 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_eq_smul_one]
theorem tensorMatrixAlgEquiv_tmul₃ (A : Type) [CommRing A] [Algebra E A] (a : A) (m : MatrixWithAdjointInvolution E) :
    TensorMatrixAlgEquiv₃ A (a ⊗ₜ m) = a • m.m.map (algebraMap E A) := rfl
instance instIsModuleTopologyAdelic : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) := ⟨rfl⟩
instance instIsModuleTopologyOverRing (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsModuleTopology A (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A) :=
  inferInstanceAs (IsModuleTopology A (EvenUnitaryIndex 2 → EvenUnitaryIndex 2 → A))
theorem tensorMatrixAlgEquiv_star₃ (x : FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) : TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = EvenFormMatrix 2 _ * (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ * EvenFormMatrix 2 _ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a m =>
    rw [TensorProduct.star_tmul, tensorMatrixAlgEquiv_tmul₃, tensorMatrixAlgEquiv_tmul₃]
    show star a • (EvenFormMatrix 2 E * m.mᴴ * EvenFormMatrix 2 E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) =
      EvenFormMatrix 2 _ * (a • m.m.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ * EvenFormMatrix 2 _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.evenFormMatrix_map, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_map _ MatrixAlgebraFrames.alg_star]
def eG : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E) ≃ₜ* GL (EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := MatrixAlgebraFrames.hU (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
theorem adjoint_mul_eq_one_iff_preserves_hyperbolic {A : Type} [CommRing A] [StarRing A] (M : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A) :
    EvenFormMatrix 2 _ * Mᴴ * EvenFormMatrix 2 _ * M = 1 ↔ M * EvenFormMatrix 2 _ * Mᴴ = EvenFormMatrix 2 _ := by
  constructor
  · intro h
    have h' := mul_eq_one_comm.1 h
    calc M * EvenFormMatrix 2 _ * Mᴴ = M * (EvenFormMatrix 2 _ * Mᴴ * EvenFormMatrix 2 _) * EvenFormMatrix 2 _ := by
          simp only [Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
      _ = EvenFormMatrix 2 _ := by rw [h', Matrix.one_mul]
  · intro h
    refine mul_eq_one_comm.1 ?_
    calc M * (EvenFormMatrix 2 _ * Mᴴ * EvenFormMatrix 2 _) = (M * EvenFormMatrix 2 _ * Mᴴ) * EvenFormMatrix 2 _ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, UnitaryLift.evenFormMatrix_mul_self]
theorem star_mul_self_eq_one_iff_mem_unitary₂ (x : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)) : star x * x = 1 ↔ eG x ∈ UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  change _ ↔ (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val) * EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val)ᴴ = EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  rw [← adjoint_mul_eq_one_iff_preserves_hyperbolic, ← tensorMatrixAlgEquiv_star₃, ← map_mul]
  have e : star x * x = 1 ↔ star x.val * x.val = 1 :=
    ⟨fun h => by show (star x * x).val = (1 : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)).val; rw [h], fun h => Units.ext h⟩
  rw [e]
  exact ⟨fun h => by rw [h, map_one], fun h => (TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective (by rw [h, map_one])⟩
def eGF : FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E) ≃ₜ* UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  toFun x := ⟨eG x.1, (star_mul_self_eq_one_iff_mem_unitary₂ x.1).1 x.2⟩
  invFun g := ⟨eG.symm g.1, (star_mul_self_eq_one_iff_mem_unitary₂ _).2 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv x := Subtype.ext (eG.symm_apply_apply x.1)
  right_inv g := Subtype.ext (eG.apply_symm_apply g.1)
  map_mul' x y := Subtype.ext (map_mul eG x.1 y.1)
  continuous_toFun := ((map_continuous eG).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map_continuous eG.symm).comp continuous_subtype_val).subtype_mk _
theorem finiteAdelicUnitaryEquiv_val₂ (x : FiniteAdelicUnitaryGroup₃ E (MatrixWithAdjointInvolution E)) : (eGF x).1.val = TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val := rfl
theorem mem_unitary_matrixWithAdjointInvolution_iff (b : (MatrixWithAdjointInvolution E)ˣ) : b ∈ UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E) ↔ (show GL (EvenUnitaryIndex 2) E from b) ∈ UnitaryLift.UG (EvenFormMatrix 2 E) := by
  set M : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E := b.val with hM
  have e : b ∈ UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E) ↔ EvenFormMatrix 2 E * Mᴴ * EvenFormMatrix 2 E * M = 1 :=
    ⟨fun h => by have := congrArg Units.val (show star b * b = 1 from h); exact this,
      fun h => show star b * b = 1 from Units.ext h⟩
  rw [e, adjoint_mul_eq_one_iff_preserves_hyperbolic]
  rfl
def eQ : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E) ≃* UnitaryLift.EvenUnitaryGroup 2 E where
  toFun b := ⟨(b.1 : GL (EvenUnitaryIndex 2) E), (mem_unitary_matrixWithAdjointInvolution_iff _).1 b.2⟩
  invFun b := ⟨(b.1 : (MatrixWithAdjointInvolution E)ˣ), (mem_unitary_matrixWithAdjointInvolution_iff _).2 b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem eQ_val (b : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E)) : (eQ b).1.val = b.1.val := rfl
theorem finiteAdelicUnitaryEquiv_rational₂ (b : UnitarySubgroupOfUnits (MatrixWithAdjointInvolution E)) : eGF (rationalUnitaryInclusion b) = ArithmeticGroupCohomology.unitaryRationalToAdelic E (eQ b) := by
  refine Subtype.ext (Units.ext ?_)
  rw [finiteAdelicUnitaryEquiv_val₂]
  show TensorMatrixAlgEquiv₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.1.val) = (b.1.val : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  rw [tensorMatrixAlgEquiv_tmul₃, one_smul]
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix cP orb chosenPlaceAbove₂ cL conjPlace_conjPlace₆)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def sel (u : Pl E) : Pl E := (chosenPlaceAbove₂ (orb u)).1
theorem orbit_conjPlace₃ (u : Pl E) : orb (cP u) = orb u :=
  Subtype.ext (by simp only [orb, conjPlace_conjPlace₆]; exact Finset.pair_comm _ _)
theorem selectPlace_conjPlace (u : Pl E) : sel (cP u) = sel u := by rw [sel, sel, orbit_conjPlace₃]
theorem selectPlace_eq_or_eq_conjPlace (u : Pl E) : sel u = u ∨ sel u = cP u := by
  have h : sel u ∈ ({u, cP u} : Finset (Pl E)) := (chosenPlaceAbove₂ (orb u)).2
  simpa using h
theorem star_ev {w u : Pl E} (h : cP w = u) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev u (star x) = cL h (AutomorphicRepresentationsGL.ev w x) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h x
theorem cL_alg {w u : Pl E} (h : cP w = u) (x : E) :
    cL h (AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)) = AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x)) := by
  rw [← star_ev h, ArithmeticGroupCohomology.alg_star]
theorem ex_t (hU : UnitaryLift.Unr E) (u : Pl E) (h : cP u = u) : ∃ x : E, star x + x = 1 ∧ u.valuation E x ≤ 1 := by
  obtain ⟨b, hb⟩ := hU u h
  have h0 : star (b : E) - b ≠ 0 := fun e => by rw [e, map_zero] at hb; exact zero_ne_one hb
  have hs : star (star (b : E) - b) = -(star (b : E) - b) := by simp
  refine ⟨-((b : E) / (star (b : E) - b)), ?_, ?_⟩
  · rw [star_neg, star_div₀, hs]
    field_simp
    ring
  · rw [Valuation.map_neg, map_div₀, hb, div_one]
    exact HeightOneSpectrum.valuation_le_one u b
theorem nrm_alg (u : Pl E) (x : E) (h : u.valuation E x ≤ 1) : ‖AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  show Valued.v (x : u.adicCompletion E) ≤ 1
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
def tE (hU : UnitaryLift.Unr E) (u : Pl E) : E := if h : cP u = u then (ex_t hU u h).choose else 0
theorem traceOne_global_spec₂ (hU : UnitaryLift.Unr E) {u : Pl E} (h : cP u = u) : star (tE hU u) + tE hU u = 1 ∧ u.valuation E (tE hU u) ≤ 1 := by
  rw [tE, dif_pos h]; exact (ex_t hU u h).choose_spec
def localTraceOne (hU : UnitaryLift.Unr E) (u : Pl E) : Fv E u :=
  if cP u = u then AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tE hU u)) else if u = sel u then 1 else 0
theorem norm_localTraceOne_le_one (hU : UnitaryLift.Unr E) (u : Pl E) : ‖localTraceOne hU u‖ ≤ 1 := by
  rw [localTraceOne]; split_ifs with h h'
  · exact nrm_alg u _ (traceOne_global_spec₂ hU h).2
  · simp
  · simp
def tA (hU : UnitaryLift.Unr E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (localTraceOne hU) (.of_forall (norm_localTraceOne_le_one hU))
theorem conj_localTraceOne_add (hU : UnitaryLift.Unr E) {w u : Pl E} (h : cP w = u) : cL h (localTraceOne hU w) + localTraceOne hU u = 1 := by
  by_cases i : cP w = w
  · obtain rfl : w = u := i.symm.trans h
    have e1 : localTraceOne hU w = AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tE hU w)) := if_pos i
    rw [e1, cL_alg, ← map_add, ← map_add, (traceOne_global_spec₂ hU i).1, map_one, map_one]
  · subst h
    have i' : ¬ cP (cP w) = cP w := by rw [conjPlace_conjPlace₆]; exact fun e => i e.symm
    have e1 : localTraceOne hU w = if w = sel w then 1 else 0 := if_neg i
    have e2 : localTraceOne hU (cP w) = if cP w = sel w then 1 else 0 := by rw [localTraceOne, if_neg i', selectPlace_conjPlace]
    rw [e1, e2]
    rcases selectPlace_eq_or_eq_conjPlace w with e | e
    · rw [e, if_pos rfl, if_neg i]; simp
    · rw [e, if_neg (fun c => i c.symm), if_pos rfl]; simp
theorem star_adelicTraceOne_add (hU : UnitaryLift.Unr E) : star (tA hU) + tA hU = 1 := AutomorphicRepresentationsGL.ext_ev fun u => by
  rw [map_add, star_ev (conjPlace_conjPlace₆ u), map_one]
  exact conj_localTraceOne_add hU (conjPlace_conjPlace₆ u)
theorem adelicTraceOne_mem_Ohat (hU : UnitaryLift.Unr E) : tA hU ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := norm_localTraceOne_le_one hU
def eL (k : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (u : Pl E) : Fv E u :=
  if cP u = u then AutomorphicRepresentationsGL.ev u k else if u = sel u then -1 else 1
theorem conj_localNormNegOne_mul {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) {w u : Pl E} (h : cP w = u) : cL h (eL k w) * eL k u = -1 := by
  by_cases i : cP w = w
  · obtain rfl : w = u := i.symm.trans h
    have e1 : eL k w = AutomorphicRepresentationsGL.ev w k := if_pos i
    rw [e1, ← star_ev, ← map_mul, hk, map_neg, map_one]
  · subst h
    have i' : ¬ cP (cP w) = cP w := by rw [conjPlace_conjPlace₆]; exact fun e => i e.symm
    have e1 : eL k w = if w = sel w then -1 else 1 := if_neg i
    have e2 : eL k (cP w) = if cP w = sel w then -1 else 1 := by rw [eL, if_neg i', selectPlace_conjPlace]
    rw [e1, e2]
    rcases selectPlace_eq_or_eq_conjPlace w with e | e
    · rw [e, if_pos rfl, if_neg i]; simp
    · rw [e, if_neg (fun c => i c.symm), if_pos rfl]; simp
theorem norm_localNormNegOne_le_one {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) (u : Pl E) : ‖eL k u‖ ≤ 1 := by
  by_cases i : cP u = u
  · have h := conj_localNormNegOne_mul hk i
    have h2 := congrArg norm h
    rw [norm_mul, UnitaryLift.norm_cL, norm_neg, norm_one] at h2
    nlinarith [norm_nonneg (eL k u)]
  · have e1 : eL k u = if u = sel u then -1 else 1 := if_neg i
    rw [e1]; split_ifs <;> simp
def eA {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : AutomorphicRepresentationsGL.FiniteAdeles₄ E := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (eL k) (.of_forall (norm_localNormNegOne_le_one hk))
theorem star_adelicNormNegOne_mul {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : star (eA hk) * eA hk = -1 := AutomorphicRepresentationsGL.ext_ev fun u => by
  rw [map_mul, star_ev (conjPlace_conjPlace₆ u), map_neg, map_one]
  exact conj_localNormNegOne_mul hk (conjPlace_conjPlace₆ u)
theorem adelicNormNegOne_mem_Ohat {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : eA hk ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := norm_localNormNegOne_le_one hk
theorem star_O {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : star x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun u => by
  rw [star_ev (conjPlace_conjPlace₆ u), UnitaryLift.norm_cL]; exact h _
theorem exists_integral_trace_one_norm_neg_one (hU : UnitaryLift.Unr E) : ∃ t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E, t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ∧ e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ∧ star t + t = 1 ∧ star e * e = -1 := by
  obtain ⟨k, hk⟩ := UnitaryTraceFormula.HermitianFormFrame.ex_eps hU
  exact ⟨tA hU, eA hk, adelicTraceOne_mem_Ohat hU, adelicNormNegOne_mem_Ohat hk, star_adelicTraceOne_add hU, star_adelicNormNegOne_mul hk⟩
section mat
variable {R : Type} [CommRing R] [StarRing R]
def ScalarBlock₃ (a : R) : Matrix (Fin 2) (Fin 2) R := a • 1
theorem scalarBlock_mul₂ (a b : R) : ScalarBlock₃ a * ScalarBlock₃ b = ScalarBlock₃ (a * b) := by simp [ScalarBlock₃, smul_smul, mul_comm]
theorem scalarBlock_add₂ (a b : R) : ScalarBlock₃ a + ScalarBlock₃ b = ScalarBlock₃ (a + b) := by simp [ScalarBlock₃, add_smul]
theorem scalarBlock_conjTranspose (a : R) : (ScalarBlock₃ a)ᴴ = ScalarBlock₃ (star a) := by simp [ScalarBlock₃, conjTranspose_smul]
theorem scalarBlock_one₂ : ScalarBlock₃ (1 : R) = 1 := by simp [ScalarBlock₃]
theorem scalarBlock_zero₂ : ScalarBlock₃ (0 : R) = 0 := by simp [ScalarBlock₃]
def HermitianChangeOfBasis (t e : R) : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) R := fromBlocks (ScalarBlock₃ 1) (ScalarBlock₃ (star t)) (ScalarBlock₃ e) (ScalarBlock₃ (-(e * t)))
theorem hermitianChangeOfBasis_conjTranspose_mul_self {t e : R} (ht : star t + t = 1) (he : star e * e = -1) : (HermitianChangeOfBasis t e)ᴴ * HermitianChangeOfBasis t e = EvenFormMatrix 2 R := by
  rw [HermitianChangeOfBasis, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [scalarBlock_conjTranspose, scalarBlock_mul₂, scalarBlock_add₂, star_one, star_star, star_neg, star_mul']
  have e1 : 1 * 1 + star e * e = (0 : R) := by rw [he]; ring
  have e2 : 1 * star t + star e * -(e * t) = (1 : R) := by linear_combination ht - t * he
  have e3 : t * 1 + -(star e * star t) * e = (1 : R) := by linear_combination ht - star t * he
  have e4 : t * star t + -(star e * star t) * -(e * t) = (0 : R) := by linear_combination t * star t * he
  rw [e1, e2, e3, e4, scalarBlock_zero₂, scalarBlock_one₂]
  rfl
def X0 {t e : R} (ht : star t + t = 1) (he : star e * e = -1) : GL (EvenUnitaryIndex 2) R :=
  ⟨HermitianChangeOfBasis t e, EvenFormMatrix 2 R * (HermitianChangeOfBasis t e)ᴴ, mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, hermitianChangeOfBasis_conjTranspose_mul_self ht he, UnitaryLift.evenFormMatrix_mul_self]),
    by rw [Matrix.mul_assoc, hermitianChangeOfBasis_conjTranspose_mul_self ht he, UnitaryLift.evenFormMatrix_mul_self]⟩
end mat
def R4 (A : Type) [CommRing A] : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A ≃ₐ[A] Matrix (Fin 4) (Fin 4) A :=
  Matrix.reindexAlgEquiv A A ArithmeticGroupCohomology.ix4
theorem reindexFour_conjTranspose {A : Type} [CommRing A] [StarRing A] (M : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A) : (R4 A M)ᴴ = R4 A Mᴴ := by
  simp only [R4, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex]
theorem reindexGL_val₇ {A : Type} [CommRing A] (g : GL (EvenUnitaryIndex 2) A) : (ArithmeticGroupCohomology.reindexGLFour g).val = R4 A g.val := rfl
theorem reindexGL_inv_val₂ {A : Type} [CommRing A] (g : GL (EvenUnitaryIndex 2) A) : ((ArithmeticGroupCohomology.reindexGLFour g)⁻¹).val = R4 A (g⁻¹).val := rfl
theorem scalarBlock_mem_Ohat {c : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : c ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (i j) : ScalarBlock₃ c i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  simp only [ScalarBlock₃, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · simpa using h
  · simpa using (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
theorem hermitianChangeOfBasis_mem_Ohat {t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (ht : t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (he : e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (a b) : HermitianChangeOfBasis t e a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rcases a with a | a <;> rcases b with b | b
  · exact scalarBlock_mem_Ohat (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem a b
  · exact scalarBlock_mem_Ohat (star_O ht) a b
  · exact scalarBlock_mem_Ohat he a b
  · exact scalarBlock_mem_Ohat ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).neg_mem ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem he ht)) a b
theorem hyperbolicForm_mem_Ohat (a b) : EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [EvenFormMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply]
  · exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
  · split_ifs; exacts [(AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem, (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem]
  · split_ifs; exacts [(AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem, (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem]
  · exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
theorem Xi_O {t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (ht : t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (he : e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (a b) :
    (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (HermitianChangeOfBasis t e)ᴴ) a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rw [Matrix.mul_apply]
  exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).sum_mem fun c _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem (hyperbolicForm_mem_Ohat a c) (star_O (hermitianChangeOfBasis_mem_Ohat ht he b c))
theorem ex_x0 (hU : UnitaryLift.Unr E) : ∃ x : GL (Fin 4) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), x.valᴴ * x.val = R4 _ (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ∧
    ∀ w, SimpleTraceFormula.cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := by
  obtain ⟨t, e, tO, eO, ht, he⟩ := exists_integral_trace_one_norm_neg_one hU
  refine ⟨ArithmeticGroupCohomology.reindexGLFour (X0 ht he), ?_, fun w => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · rw [reindexGL_val₇, reindexFour_conjTranspose, ← map_mul]
    exact congrArg _ (hermitianChangeOfBasis_conjTranspose_mul_self ht he)
  · exact hermitianChangeOfBasis_mem_Ohat tO eO _ _ w
  · exact Xi_O tO eO _ _ w
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def cH : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) ℂ := fromBlocks (r2 • 1) (r2 • 1) (r2 • 1) (-(r2 • 1))
theorem diagonalizer_mul_self₂ : cH * cH = 1 := by
  simp only [cH, fromBlocks_multiply, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, ← add_smul, ← sub_eq_add_neg, sub_self, zero_smul, r2_sq, one_smul, fromBlocks_one]
theorem diagonalizer_conjTranspose : cHᴴ = cH := by
  simp [cH, fromBlocks_conjTranspose, conjTranspose_smul, r2_star]
def sgH : EvenUnitaryIndex 2 → ℤˣ
  | .inl _ => 1
  | .inr _ => -1
theorem diagonalizer_conj_hyperbolicForm : cH * EvenFormMatrix 2 ℂ * cH = diagonal fun a => ((sgH a : ℤ) : ℂ) := by
  have h1 : (fun a : EvenUnitaryIndex 2 => ((sgH a : ℤ) : ℂ)) = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) := by
    funext a; rcases a with a | a <;> simp [sgH]
  have h2 : (diagonal fun _ : Fin 2 => (-1 : ℂ)) = -1 := by rw [← diagonal_one, diagonal_neg]
  rw [h1, ← fromBlocks_diagonal, diagonal_one, h2]
  simp only [cH, UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    smul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg, Matrix.neg_mul,
    Matrix.mul_neg, ← add_smul, r2_sq, one_smul, add_neg_cancel, neg_add_cancel, ← neg_add]
def cF : Matrix (Fin 4) (Fin 4) ℂ := R4 ℂ cH
theorem diagonalizerFour_mul_self : cF * cF = 1 := by rw [cF, ← map_mul, diagonalizer_mul_self₂, map_one]
theorem diagonalizerFour_conjTranspose : cFᴴ = cF := by rw [cF, reindexFour_conjTranspose, diagonalizer_conjTranspose]
theorem cc (X : Matrix (Fin 4) (Fin 4) ℂ) : cF * (cF * X) = X := by rw [← Matrix.mul_assoc, diagonalizerFour_mul_self, Matrix.one_mul]
def sgF (k : Fin 4) : ℤˣ := sgH (ArithmeticGroupCohomology.ix4.symm k)
theorem diagonalizerFour_conj_hyperbolicForm : cF * R4 ℂ (EvenFormMatrix 2 ℂ) * cF = diagonal fun k => ((sgF k : ℤ) : ℂ) := by
  rw [cF, ← map_mul, ← map_mul, diagonalizer_conj_hyperbolicForm, R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]; rfl
theorem reindexFour_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) A) :
    (R4 A M).map f = R4 B (M.map f) := by
  simp only [R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_map]
def ψA (φ : E →+* ℂ) : MatrixWithAdjointInvolution E →+* Matrix (Fin 4) (Fin 4) ℂ where
  toFun b := cF * R4 ℂ (b.m.map φ) * cF
  map_one' := by
    show cF * R4 ℂ ((1 : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E).map φ) * cF = 1
    rw [Matrix.map_one _ (map_zero φ) (map_one φ), map_one, Matrix.mul_one, diagonalizerFour_mul_self]
  map_mul' a b := by
    show cF * R4 ℂ ((a.m * b.m).map φ) * cF = cF * R4 ℂ (a.m.map φ) * cF * (cF * R4 ℂ (b.m.map φ) * cF)
    rw [Matrix.map_mul, map_mul]
    simp only [Matrix.mul_assoc, cc]
  map_zero' := by
    show cF * R4 ℂ ((0 : Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E).map φ) * cF = 0
    rw [Matrix.map_zero _ (map_zero φ), map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by
    show cF * R4 ℂ ((a.m + b.m).map φ) * cF = cF * R4 ℂ (a.m.map φ) * cF + cF * R4 ℂ (b.m.map φ) * cF
    rw [Matrix.map_add _ (map_add φ), map_add, Matrix.mul_add, Matrix.add_mul]
theorem ψA_apply (φ : E →+* ℂ) (b : MatrixWithAdjointInvolution E) : ψA φ b = cF * R4 ℂ (b.m.map φ) * cF := rfl
theorem card_IH : Fintype.card (EvenUnitaryIndex 2) = 4 := by simp [EvenUnitaryIndex]
variable (E) in
def archimedeanDataTwoTwo : Arc (E := E) (MatrixWithAdjointInvolution E) 4 where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := ⟨fun i j h => Subtype.ext (by
      have := congrArg id h; simpa [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding] using this),
    fun w => ⟨⟨w, (inferInstance : IsTotallyComplex E).isComplex w⟩, by simp [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]⟩⟩
  ψ i := ψA (AutomorphicRepresentationsGL.coE i)
  scal i a := by
    rw [ψA_apply]
    show cF * R4 ℂ ((algebraMap E (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E) a).map (AutomorphicRepresentationsGL.coE i)) * cF = _
    rw [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.diagonal_map (map_zero _), R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    rw [show diagonal ((fun _ => AutomorphicRepresentationsGL.coE i a) ∘ ⇑ArithmeticGroupCohomology.ix4.symm) = scalar (Fin 4) (AutomorphicRepresentationsGL.coE i a) from rfl,
      Matrix.mul_assoc, (Matrix.scalar_commute _ (fun _ => Commute.all _ _) cF).eq, cc]
  sg _ := sgF
  adj i b := by
    rw [ψA_apply, ψA_apply, ← diagonalizerFour_conj_hyperbolicForm]
    show cF * R4 ℂ ((EvenFormMatrix 2 E * b.mᴴ * EvenFormMatrix 2 E).map (AutomorphicRepresentationsGL.coE i)) * cF = _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.evenFormMatrix_map, Matrix.conjTranspose_map _ (fun x =>
      IsCMField.complexEmbedding_complexConj E (AutomorphicRepresentationsGL.coE i) x), map_mul, map_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, diagonalizerFour_conjTranspose, reindexFour_conjTranspose]
    simp only [Matrix.mul_assoc, cc, reindexFour_conjTranspose, UnitaryLift.evenFormMatrix_conjTranspose]
  central := inferInstanceAs (Algebra.IsCentral E (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E))
  simple := inferInstanceAs (IsSimpleRing (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E))
  dim := by
    show Module.finrank E (Matrix (EvenUnitaryIndex 2) (EvenUnitaryIndex 2) E) = _
    rw [Module.finrank_matrix, Module.finrank_self, card_IH]; rfl
def cFU : GL (Fin 4) ℂ := ⟨cF, cF, diagonalizerFour_mul_self, diagonalizerFour_mul_self⟩
theorem diagonalizerUnit_inv_val : (cFU⁻¹).val = cF := rfl
theorem archimedeanDataTwoTwo_S (i : (archimedeanDataTwoTwo E).I) : (archimedeanDataTwoTwo E).S i = cF * R4 ℂ (EvenFormMatrix 2 ℂ) * cF := diagonalizerFour_conj_hyperbolicForm.symm
theorem archimedeanDataTwoTwo_p (i : (archimedeanDataTwoTwo E).I) : (archimedeanDataTwoTwo E).p i = 2 := by
  show (Finset.univ.filter fun k => sgF k = 1).card = 2
  decide
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdelicUnitaryGroupFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def alH : MatrixWithAdjointInvolution E ≃ₐ[E] Matrix (Fin 4) (Fin 4) E := R4 E
theorem toMatrixFour_apply (b : MatrixWithAdjointInvolution E) : alH b = R4 E b.m := rfl
def TensorMatrixFourAlgEquiv (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] MatrixWithAdjointInvolution E ≃ₐ[R] Matrix (Fin 4) (Fin 4) R := (TensorMatrixAlgEquiv₃ R).trans (R4 R)
theorem tensorMatrixFourAlgEquiv_apply (R : Type) [CommRing R] [Algebra E R] (x : R ⊗[E] MatrixWithAdjointInvolution E) : TensorMatrixFourAlgEquiv R x = R4 R (TensorMatrixAlgEquiv₃ R x) := rfl
theorem tensorMatrixFourAlgEquiv_eq (R : Type) [CommRing R] [Algebra E R] (t : R ⊗[E] MatrixWithAdjointInvolution E) : TensorMatrixFourAlgEquiv R t = MatrixLatticeDatum.BaseChangeMatrixAlgHom alH R t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [MatrixLatticeDatum.Ph_tmul_eq_smul_map, tensorMatrixFourAlgEquiv_apply, tensorMatrixAlgEquiv_tmul₃, map_smul, toMatrixFour_apply, reindexFour_map]
theorem J_sq (A : Type) [CommRing A] [StarRing A] : R4 A (EvenFormMatrix 2 A) * R4 A (EvenFormMatrix 2 A) = 1 := by rw [← map_mul, UnitaryLift.evenFormMatrix_mul_self, map_one]
def HermitianFormGL4 : GL (Fin 4) E := ⟨R4 E (EvenFormMatrix 2 E), R4 E (EvenFormMatrix 2 E), J_sq E, J_sq E⟩
theorem hermitianFormGL4_map (A : Type) [CommRing A] [StarRing A] (f : E →+* A) : (HermitianFormGL4 (E := E)).val.map f = R4 A (EvenFormMatrix 2 A) := by
  show (R4 E (EvenFormMatrix 2 E)).map f = _
  rw [reindexFour_map, UnitaryLift.evenFormMatrix_map]
instance imM4 : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (Matrix (Fin 4) (Fin 4) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := MatrixAlgebraFrames.imM _ 4
def eX (X : SimpleTraceFormula.GF E 4) : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E) ≃ₜ* SimpleTraceFormula.GF E 4 := (MatrixAlgebraFrames.hU (TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).trans (UnitaryTraceFormula.HermitianFormFrame.cjT X)
theorem eX_val (X : SimpleTraceFormula.GF E 4) (x : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)) : (eX X x).val = X.val * TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val * (X⁻¹).val := rfl
theorem tensorMatrixFourAlgEquiv_star (x : FiniteAdelicAlgebra E (MatrixWithAdjointInvolution E)) : TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) =
    R4 _ (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ * R4 _ (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  rw [tensorMatrixFourAlgEquiv_apply, tensorMatrixFourAlgEquiv_apply, tensorMatrixAlgEquiv_star₃, map_mul, map_mul, reindexFour_conjTranspose]
theorem eX_star (X : SimpleTraceFormula.GF E 4) (hX : X.valᴴ * X.val = R4 _ (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (x : FiniteAdelicUnits₃ E (MatrixWithAdjointInvolution E)) :
    eX X (star x) = star (eX X x) := by
  refine Units.ext ?_
  set Y := (X⁻¹).val with hY
  set J := R4 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) with hJ
  have xy : X.val * Y = 1 := by rw [hY, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have yx : Y * X.val = 1 := by rw [hY, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hi : J = Y * Yᴴ := by
    have e : J * (Y * Yᴴ) = 1 := by
      rw [← hX, Matrix.mul_assoc, ← Matrix.mul_assoc X.val, xy, Matrix.one_mul, ← Matrix.conjTranspose_mul, yx,
        Matrix.conjTranspose_one]
    calc J = J * (J * (Y * Yᴴ)) := by rw [e, Matrix.mul_one]
      _ = Y * Yᴴ := by rw [← Matrix.mul_assoc, hJ, J_sq, Matrix.one_mul]
  show (eX X (star x)).val = star (eX X x).val
  rw [eX_val, eX_val, Matrix.star_eq_conjTranspose, show (star x).val = star x.val from rfl, tensorMatrixFourAlgEquiv_star, ← hJ]
  set M := TensorMatrixFourAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val
  have e : J * Mᴴ * J = (Y * Yᴴ) * Mᴴ * (X.valᴴ * X.val) := by rw [hX, ← hi]
  rw [e]
  simp only [Matrix.conjTranspose_mul]
  calc X.val * (Y * Yᴴ * Mᴴ * (X.valᴴ * X.val)) * Y = (X.val * Y) * (Yᴴ * (Mᴴ * X.valᴴ)) * (X.val * Y) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [xy, Matrix.one_mul, Matrix.mul_one]
def mfH (X : SimpleTraceFormula.GF E 4) (hX : X.valᴴ * X.val = R4 _ (EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : UnitaryTraceFormula.HermitianMatrixFrame (archimedeanDataTwoTwo E) where
  α := alH
  D := HermitianFormGL4
  x₀ := X
  e := eX X
  gi _ := cFU
  herm := by show (R4 E (EvenFormMatrix 2 E))ᴴ = R4 E (EvenFormMatrix 2 E); rw [reindexFour_conjTranspose, UnitaryLift.evenFormMatrix_conjTranspose]
  adj b := by
    show R4 E (EvenFormMatrix 2 E * b.mᴴ * EvenFormMatrix 2 E) = R4 E (EvenFormMatrix 2 E) * (R4 E b.m)ᴴ * R4 E (EvenFormMatrix 2 E)
    rw [map_mul, map_mul, reindexFour_conjTranspose]
  nrm := hX.trans (hermitianFormGL4_map _ _).symm
  e_val x := by rw [eX_val, tensorMatrixFourAlgEquiv_eq]
  e_star := eX_star X hX
  arc i b := by
    show cF * R4 ℂ (b.m.map (AutomorphicRepresentationsGL.coE i)) * cF = cF * (R4 E b.m).map (AutomorphicRepresentationsGL.coE i) * cF
    rw [reindexFour_map]
  sgn i := by
    show cFᴴ * (archimedeanDataTwoTwo E).S i * cF = (HermitianFormGL4 (E := E)).val.map (AutomorphicRepresentationsGL.coE i)
    rw [archimedeanDataTwoTwo_S, diagonalizerFour_conjTranspose, hermitianFormGL4_map]
    simp only [Matrix.mul_assoc, cc, diagonalizerFour_mul_self, Matrix.mul_one]
end LocallySymmetricDeRham.AdelicUnitaryGroupFour
end
end
