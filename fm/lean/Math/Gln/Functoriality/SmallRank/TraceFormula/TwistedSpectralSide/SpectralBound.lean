import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspFormInvariance
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Centrality
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBoundHypotheses
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
def IsLevelInvariantL2 (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (v : (L2A d).E) : Prop :=
  ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → (L2f d).ρ ((e0 E (n + 1)).symm j) v = v
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
def IsKInvariantAtPlace (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (i : (A0 E n).I) (c : GlobalCochainSpace d δ) : Prop :=
  ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA (w i) g (p i) q •
    (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p
theorem kInvariantAtPlace_cwL {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {i : (A0 E n).I} {T : (L2A d).E →L[ℂ] (L2A d).E}
    (h : ∀ g v, T ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (T v)) {c : GlobalCochainSpace d δ} (hc : IsKInvariantAtPlace d w i c) :
    IsKInvariantAtPlace d w i (cwL (IxC E n δ) T c) := fun g hg p => by
  have e := congrArg T (hc g hg p)
  simp only [map_sum, map_smul, h] at e
  exact e
def placeCompactActionMatrix (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (j : (A0 E n).I) (g : GC (n + 1)) :
    CochainIndex (n + 1) (δ j) → CochainIndex (n + 1) (δ j) → (L2A d).E →L[ℂ] (L2A d).E := fun P Q =>
  kA (w j) g P Q • ((L2A d).ρ (jP d j g)).toLinearIsometry.toContinuousLinearMap
theorem isKInvariantAtPlace_iff {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {j : (A0 E n).I} {c : GlobalCochainSpace d δ} : IsKInvariantAtPlace d w j c ↔
    ∀ g ∈ (SymmetricComplexGL (n + 1)).K, PI.PlaceMatrixOperator (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) j (placeCompactActionMatrix d w j g) c = c := by
  refine forall₂_congr fun g hg => ?_
  constructor
  · intro h
    ext1 p
    rw [PI.Bop_ap]
    exact h p
  · intro h p
    have := congrArg (fun z : GlobalCochainSpace d δ => z p) h
    simp only [PI.Bop_ap] at this
    exact this
abbrev CwG (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (i : (A0 E n).I) (Z : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : Prop :=
  PI.IsCoordinatewiseIntertwiner (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) (jP d) i (continuous_jP d i) Z
theorem cwG_cwL_of_commute {i : (A0 E n).I} {T : (L2A d).E →L[ℂ] (L2A d).E}
    (h : ∀ g v, T ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (T v)) : CwG d δ i (cwL (IxC E n δ) T) :=
  PI.isCoordinatewiseIntertwiner_isCoordinatewiseIntertwiner h
theorem CwG_Bop_of_comm {i j : (A0 E n).I} (hj : j ≠ i) {M : CochainIndex (n + 1) (δ j) → CochainIndex (n + 1) (δ j) → (L2A d).E →L[ℂ] (L2A d).E}
    (h : ∀ P Q g v, M P Q ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (M P Q v)) :
    CwG d δ i (PI.PlaceMatrixOperator (D := fun j => CochainIndex (n + 1) (δ j)) (L2A d) j M) :=
  PI.isCoordinatewiseIntertwiner_B hj h
theorem kM_comm_rho_jP (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) {i j : (A0 E n).I} (hj : j ≠ i) (g : GC (n + 1)) (P Q) (g' : GC (n + 1)) (v : (L2A d).E) :
    placeCompactActionMatrix d w j g P Q ((L2A d).ρ (jP d i g') v) = (L2A d).ρ (jP d i g') (placeCompactActionMatrix d w j g P Q v) := by
  show kA (w j) g P Q • (L2A d).ρ (jP d j g) ((L2A d).ρ (jP d i g') v) =
    (L2A d).ρ (jP d i g') (kA (w j) g P Q • (L2A d).ρ (jP d j g) v)
  exact (congrArg (fun u => kA (w j) g P Q • u) (CochainOperators.rho_comm (L2A d) (jP_comm_of_ne d hj g g') v)).trans (map_smul _ _ _).symm
abbrev FiniteAdelicUnitary (b : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) : (L2A d).E →L[ℂ] (L2A d).E := ((L2f d).ρ b).toLinearIsometry.toContinuousLinearMap
theorem Ub_comm_rho_jP (b : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (i : (A0 E n).I) (g : GC (n + 1)) (v : (L2A d).E) :
    FiniteAdelicUnitary d b ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (FiniteAdelicUnitary d b v) :=
  CochainOperators.rho_comm (L2A d) (j2_comm d b _) v
variable {l : AlgebraicWeight₂ (A0 E n)} {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)}
theorem cc_iff {x : GlobalCochainSpace d (dl l)} : x ∈ NoncuspidalInvariantCochains d l J ↔ (∀ i, IsKInvariantAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i x) ∧
    (∀ p, IsLevelInvariantL2 d J (x p)) ∧ ∀ p, CuspidalProjection d (x p) = 0 := by
  exact ⟨fun h => ⟨h.1.1, fun p j hj => h.1.2 j hj p, (mem_orth d).1 h.2⟩,
    fun h => ⟨⟨h.1, fun j hj p => h.2.1 p j hj⟩, (mem_orth d).2 h.2.2⟩⟩
theorem cwL_mem_noncuspidalInvariantCochains {T : (L2A d).E →L[ℂ] (L2A d).E}
    (h1 : ∀ i g v, T ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (T v))
    (h2 : ∀ v, CuspidalProjection d (T v) = T (CuspidalProjection d v)) (h3 : ∀ v, IsLevelInvariantL2 d J v → IsLevelInvariantL2 d J (T v)) {x : GlobalCochainSpace d (dl l)} (hx : x ∈ NoncuspidalInvariantCochains d l J) :
    cwL (IxC E n (dl l)) T x ∈ NoncuspidalInvariantCochains d l J := by
  obtain ⟨a, b, c⟩ := (cc_iff d).1 hx
  refine (cc_iff d).2 ⟨fun i => kInvariantAtPlace_cwL d (h1 i) (a i), fun p => ?_, fun p => ?_⟩
  · exact h3 _ (b p)
  · exact (h2 _).trans ((congrArg T (c p)).trans (map_zero T))
theorem cc_pres {i : (A0 E n).I} {Z : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l)} (hZ : ∀ Y, CwG d (dl l) i Y → ∀ c, Z (Y c) = Y (Z c))
    (hi : ∀ c, IsKInvariantAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i c → IsKInvariantAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i (Z c))
    {x : GlobalCochainSpace d (dl l)} (hx : x ∈ NoncuspidalInvariantCochains d l J) : Z x ∈ NoncuspidalInvariantCochains d l J := by
  obtain ⟨a, b, c⟩ := (cc_iff d).1 hx
  refine (cc_iff d).2 ⟨fun j => ?_, fun p j hj => ?_, fun p => ?_⟩
  · by_cases e : j = i
    · subst e; exact hi x (a j)
    · refine (isKInvariantAtPlace_iff d).2 fun g hg => ?_
      exact (hZ _ (CwG_Bop_of_comm d e (kM_comm_rho_jP d _ e g)) x).symm.trans (congrArg Z ((isKInvariantAtPlace_iff d).1 (a j) g hg))
  · have e : cwL (IxC E n (dl l)) (FiniteAdelicUnitary d ((e0 E (n + 1)).symm j)) x = x := by
      ext1 p; exact b p j hj
    have := hZ _ (cwG_cwL_of_commute d (Ub_comm_rho_jP d ((e0 E (n + 1)).symm j) i)) x
    exact (congrArg (fun z : GlobalCochainSpace d (dl l) => z p) ((congrArg Z e).symm.trans this)).symm
  · have e : cwL (IxC E n (dl l)) (CuspidalProjection d) x = 0 := by
      ext1 p; exact c p
    have := hZ _ (cwG_cwL_of_commute d (T := CuspidalProjection d) (fun g v => Qc_comm d _ v)) x
    exact (congrArg (fun z : GlobalCochainSpace d (dl l) => z p) (((congrArg Z e).symm.trans this).symm.trans (map_zero Z)))
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
section conj
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (e : X ≃ₗᵢ[ℂ] Y)
def cjE : (Y →L[ℂ] Y) ≃⋆ₐ[ℂ] (X →L[ℂ] X) where
  toFun T := e.symm.toLinearIsometry.toContinuousLinearMap.comp (T.comp e.toLinearIsometry.toContinuousLinearMap)
  invFun T := e.toLinearIsometry.toContinuousLinearMap.comp (T.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  left_inv T := by ext x; simp
  right_inv T := by ext x; simp
  map_add' A B := by ext x; simp
  map_mul' A B := by ext x; simp
  map_smul' c A := by ext x; simp
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_left,
      ← LinearIsometryEquiv.inner_map_eq_flip]
    rfl
theorem cjE_apply₂ (T : Y →L[ℂ] Y) (x : X) : cjE e T x = e.symm (T (e x)) := rfl
theorem apply_cjE (T : Y →L[ℂ] Y) (x : X) : e (cjE e T x) = T (e x) := by simp [cjE_apply₂]
theorem continuous_cjE : Continuous (cjE e) := by
  have : (cjE e : (Y →L[ℂ] Y) → (X →L[ℂ] X)) = fun T =>
      e.symm.toLinearIsometry.toContinuousLinearMap.comp (T.comp e.toLinearIsometry.toContinuousLinearMap) := rfl
  rw [this]
  fun_prop
set_option synthInstance.maxHeartbeats 200000 in
theorem cjE_cfc_of_isSelfAdjoint (g : ℝ → ℝ) (hg : Continuous g) {T : Y →L[ℂ] Y} (hT : IsSelfAdjoint T) :
    cjE e (cfc g T) = cfc g (cjE e T) :=
  haveI : StarHomClass ((Y →L[ℂ] Y) ≃⋆ₐ[ℂ] (X →L[ℂ] X)) (Y →L[ℂ] Y) (X →L[ℂ] X) := ⟨fun f a => f.map_star' a⟩
  StarAlgHomClass.map_cfc (cjE e) g T hg.continuousOn (continuous_cjE e) hT (hT.map (cjE e))
theorem cjE_commute_of_commute {R' C : Y →L[ℂ] Y} {Z : X →L[ℂ] X} (hZ : ∀ c, e (Z c) = C (e c)) (h : ∀ y, R' (C y) = C (R' y)) (c : X) :
    cjE e R' (Z c) = Z (cjE e R' c) := by
  refine e.injective ?_
  rw [apply_cjE, hZ, hZ, apply_cjE, h]
theorem cjE_comm_of_comm {A B : Y →L[ℂ] Y} {c : X} (h : A (B (e c)) = B (A (e c))) : cjE e A (cjE e B c) = cjE e B (cjE e A c) := by
  refine e.injective ?_
  rw [apply_cjE, apply_cjE, apply_cjE, apply_cjE, h]
theorem norm_cjE_cfc_le {A T : Y →L[ℂ] Y} (hT : IsSelfAdjoint T) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (x : X)
    (h : ‖A (cfc g T (e x))‖ ≤ C * ‖cfc g T (e x)‖) : ‖cjE e A (cfc g (cjE e T) x)‖ ≤ C * ‖cfc g (cjE e T) x‖ := by
  have e1 : e (cfc g (cjE e T) x) = cfc g T (e x) := by rw [← cjE_cfc_of_isSelfAdjoint _ g hg hT, apply_cjE]
  rw [← e.norm_map (cjE e A _), apply_cjE, e1, ← e.norm_map (cfc g (cjE e T) x), e1]
  exact h
end conj
section arch
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1)))
abbrev Rc (i : (A0 E n).I) (R' : CH (piP d δ i) (δ i) →L[ℂ] CH (piP d δ i) (δ i)) : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ :=
  cjE (eP d δ i) R'
variable {d w μ}
theorem placeOperator_resolvent_commute_of_cwG (hμ : μ.IsHaarMeasure) {i : (A0 E n).I} {R' : CH (piP d δ i) (δ i) →L[ℂ] CH (piP d δ i) (δ i)}
    (hR : IsCentralResolvent (w i) μ (piP d δ i) R') {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : CwG d δ i Y) (c : GlobalCochainSpace d δ) :
    Rc d i R' (Y c) = Y (Rc d i R' c) := by
  obtain ⟨A, hA, hY⟩ := hY
  exact cjE_commute_of_commute (eP d δ i) hY (fun y => DFunLike.congr_fun (resComm (n + 1) (δ i) (w i) μ hμ (piP d δ i) R' hR A hA) y) c
theorem cwG_placeOperator_resolvent_of_ne (hμ : μ.IsHaarMeasure) {i j : (A0 E n).I} (hij : j ≠ i)
    {R' : CH (piP d δ j) (δ j) →L[ℂ] CH (piP d δ j) (δ j)} (hR : IsCentralResolvent (w j) μ (piP d δ j) R') :
    CwG d δ i (Rc d j R') := by
  rcases isEmpty_or_nonempty (CochainIndex (n + 1) (δ i)) with h | h
  · exact ⟨0, fun g v => by simp, fun c => by ext1 a; exact (h.false a).elim⟩
  · refine PI.isCoordinatewiseIntertwiner_of_comm _ (fun a a' c => placeOperator_resolvent_commute_of_cwG hμ hR (CwG_Bop_of_comm d hij.symm ?_) c) (fun g c => placeOperator_resolvent_commute_of_cwG hμ hR (CwG_Bop_of_comm d hij.symm ?_) c)
    · intro P Q g v
      by_cases e : P = a ∧ Q = a'
      · simp [PI.PlaceMatrixUnit, e]
      · simp [PI.PlaceMatrixUnit, e]
    · intro P Q g' v
      by_cases e : P = Q
      · simp only [PI.DiagonalGroupAction, e, if_true]
        exact CochainOperators.rho_comm (L2A d) (jP_comm_of_ne d hij.symm g g') v
      · simp [PI.DiagonalGroupAction, e]
theorem opA_commute_cwL {N : ℕ} {D : Type} [Fintype D] [DecidableEq D] {w' : (SymmetricComplexGL N).CoefficientSystem D} {μ' : Measure (GC N)} [μ'.IsHaarMeasure]
    {π : UnitaryContinuousRep (GC N)} {k : GC N → CochainMatrix N D} (hk : Ker w' k) {A : π.E →L[ℂ] π.E} (hA : ∀ g v, A (π.ρ g v) = π.ρ g (A v))
    (c : CH π D) : BumpSmoothing.opA π μ' hk (cwL (CochainIndex N D) A c) = cwL (CochainIndex N D) A (BumpSmoothing.opA π μ' hk c) := by
  ext1 p
  have e : ∀ (a : GC N → ℂ) (ha : Integrable a μ') v, π.op μ' ha v = SimpleTraceFormula.Op π μ' a v := fun a ha v =>
    (CochainOperators.op_ap π μ' ha v).symm
  show BumpSmoothing.opA π μ' hk (cwL (CochainIndex N D) A c) p = A (BumpSmoothing.opA π μ' hk c p)
  rw [BumpSmoothing.opA_apply_eq_sum, BumpSmoothing.opA_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e, e]
  exact (CochainOperators.integratedOperator_comm_of_commute π μ' A _ _ fun x => hA x _).symm
theorem placeOperator_opA_commute [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k)
    {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : CwG d δ i Y) (c : GlobalCochainSpace d δ) :
    Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) (Y c) = Y (Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) c) := by
  obtain ⟨A, hA, hY⟩ := hY
  exact cjE_commute_of_commute (eP d δ i) hY (fun y => opA_commute_cwL hk hA y) c
end arch
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem star_cwL {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [Fintype ι] (A : X →L[ℂ] X) :
    star (cwL ι A) = cwL ι (star A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [PiLp.inner_apply, RC.coordinatewise_apply, ContinuousLinearMap.adjoint_inner_left]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem op_commute_jP (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (i : (A0 E n).I) (g : GC (n + 1)) (v : (L2A d).E) :
    SimpleTraceFormula.Op (L2f d) d.μf φ ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (SimpleTraceFormula.Op (L2f d) d.μf φ v) :=
  PI.op_comm (L2A d) (Glob.j2 d.g) _ d.μf φ (jP d i g) (fun x => j2_comm d x _) v
theorem star_op_commute_jP (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (i : (A0 E n).I) (g : GC (n + 1)) (v : (L2A d).E) :
    star (SimpleTraceFormula.Op (L2f d) d.μf φ) ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (star (SimpleTraceFormula.Op (L2f d) d.μf φ) v) :=
  CochainOperators.ad_comm (L2A d) _ (jP d i g) (fun v => by rw [← map_inv]; exact op_commute_jP d φ i g⁻¹ v) v
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem cwG_opFin (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (i : (A0 E n).I) : CwG d δ i (opFin d δ φ) := cwG_cwL_of_commute d (op_commute_jP d φ i)
abbrev FiniteConvolutionOperatorL2 (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : (L2A d).E →L[ℂ] (L2A d).E := SimpleTraceFormula.Op (L2f d) d.μf φ
theorem fin_eq (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : opFin d δ φ = cwL (IxC E n δ) (FiniteConvolutionOperatorL2 d φ) := rfl
theorem star_opFin_eq_cwL (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) : star (opFin d δ φ) = cwL (IxC E n δ) (star (FiniteConvolutionOperatorL2 d φ)) :=
  star_cwL (ι := IxC E n δ) (X := (L2A d).E) (FiniteConvolutionOperatorL2 d φ)
theorem cwG_star_opFin (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (i : (A0 E n).I) : CwG d δ i (star (opFin d δ φ)) := by
  rw [star_opFin_eq_cwL]
  exact cwG_cwL_of_commute d (star_op_commute_jP d φ i)
variable {d} {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem kInvariantAtPlace_placeOperator_resolvent {i : (A0 E n).I} {R' : CH (piP d δ i) (δ i) →L[ℂ] CH (piP d δ i) (δ i)}
    (hR : IsCentralResolvent (w i) μ (piP d δ i) R') {c : GlobalCochainSpace d δ} (h : IsKInvariantAtPlace d w i c) : IsKInvariantAtPlace d w i (Rc d i R' c) :=
  (c2 d δ i (w i) _).2 (by rw [apply_cjE]; exact hR.inv _ ((c2 d δ i (w i) c).1 h))
theorem kInvariantAtPlace_placeOperator_opA [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) :
    IsKInvariantAtPlace d w i (Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) c) :=
  (c2 d δ i (w i) _).2 (by rw [apply_cjE, BumpSmoothing.opA_eq_opF]; exact BumpSmoothing.opF_mem_CoK _ _ hk _)
theorem placeKernelOperator_eq_placeOperator_opA [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) :
    placeKernelOperator d μ i k c = Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) c := by
  refine (eP d δ i).injective ?_
  rw [apply_cjE, BumpSmoothing.opA_eq_opF]
  exact c1 d δ i μ k (BumpSmoothing.ker_int μ hk) c
theorem lc_res [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k)
    {R' : CH (piP d δ i) (δ i) →L[ℂ] CH (piP d δ i) (δ i)} (hR : IsCentralResolvent (w i) μ (piP d δ i) R') {c : GlobalCochainSpace d δ}
    (h : IsKInvariantAtPlace d w i c) : Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) (Rc d i R' c) = Rc d i R' (Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) c) := by
  refine cjE_comm_of_comm (eP d δ i) ?_
  exact (BumpSmoothing.opA_eq_opF _ μ hk _).trans ((hR.comm k hk _ ((c2 d δ i (w i) c).1 h)).symm.trans
    (congrArg R' (BumpSmoothing.opA_eq_opF _ μ hk _).symm))
theorem lc_norm [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) :
    ‖Rc d i (BumpSmoothing.opA (piP d δ i) μ hk) c‖ = ‖opF μ (piP d δ i) k (eP d δ i c)‖ := by
  rw [← (eP d δ i).norm_map, apply_cjE, BumpSmoothing.opA_eq_opF]
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w))
  {R' : ∀ i, CH (piP d (dl l) i) (dl l i) →L[ℂ] CH (piP d (dl l) i) (dl l i)}
  (hR' : ∀ i, IsCentralResolvent (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (piP d (dl l) i) (R' i))
include hμ hR'
theorem CwG_Rc_of_ne (i j) (h : j ≠ i) : CwG d (dl l) i (Rc d j (R' j)) :=
  cwG_placeOperator_resolvent_of_ne (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hμ h (hR' j)
theorem placeOperator_commute_of_cwG (i) {Y} (hY : CwG d (dl l) i Y) (c) : Rc d i (R' i) (Y c) = Y (Rc d i (R' i) c) :=
  placeOperator_resolvent_commute_of_cwG (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hμ (hR' i) hY c
theorem placeOperator_mem_noncuspidalInvariantCochains (i) {x} (hx : x ∈ NoncuspidalInvariantCochains d l J) : Rc d i (R' i) x ∈ NoncuspidalInvariantCochains d l J :=
  cc_pres d (fun Y hY c => placeOperator_commute_of_cwG d l hμ hR' i hY c) (fun c hc => kInvariantAtPlace_placeOperator_resolvent (hR' i) hc) hx
theorem placeOperator_comm (i j) (x) : Rc d i (R' i) (Rc d j (R' j) x) = Rc d j (R' j) (Rc d i (R' i) x) := by
  by_cases e : j = i
  · subst e; rfl
  · exact placeOperator_commute_of_cwG d l hμ hR' i (CwG_Rc_of_ne d l hμ hR' i j e) x
theorem placeOperator_commute_heckeOperator (V : Finset (Pl E)) (i) (p) (x) : Rc d i (R' i) (Th d l J V p x) = Th d l J V p (Rc d i (R' i) x) ∧
    Rc d i (R' i) (star (Th d l J V p) x) = star (Th d l J V p) (Rc d i (R' i) x) :=
  ⟨placeOperator_commute_of_cwG d l hμ hR' i (Y := Th d l J V p) (cwG_opFin d _ i) x,
    placeOperator_commute_of_cwG d l hμ hR' i (Y := star (Th d l J V p)) (cwG_star_opFin d _ i) x⟩
omit hR' in
theorem placeOperator_opA_commute_of_cwG [μ.IsHaarMeasure] {i} {k : GC (n + 1) → CochainMatrix (n + 1) (dl l i)} (hk : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) k) {Y}
    (hY : CwG d (dl l) i Y) (c) : Rc d i (BumpSmoothing.opA (piP d (dl l) i) μ hk) (Y c) = Y (Rc d i (BumpSmoothing.opA (piP d (dl l) i) μ hk) c) :=
  placeOperator_opA_commute (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hk hY c
theorem norm_apply_cfc_placeOperator_le [μ.IsHaarMeasure] (c : ℝ) {i} {k : GC (n + 1) → CochainMatrix (n + 1) (dl l i)} {η : ℝ} (hS : SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c k η) :
    ∃ L : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l),
      (∀ x ∈ NoncuspidalInvariantCochains d l J, placeKernelOperator d μ i k x = L x) ∧ (∀ x ∈ NoncuspidalInvariantCochains d l J, L x ∈ NoncuspidalInvariantCochains d l J) ∧
      (∀ j, ∀ x ∈ NoncuspidalInvariantCochains d l J, L (Rc d j (R' j) x) = Rc d j (R' j) (L x)) ∧
      (∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
        ∀ p, ∀ x ∈ NoncuspidalInvariantCochains d l J, L (Th d l J V p x) = Th d l J V p (L x) ∧
          L (star (Th d l J V p) x) = star (Th d l J V p) (L x)) ∧
      (∀ x ∈ NoncuspidalInvariantCochains d l J, ‖L x‖ ≤ ‖x‖) ∧
      ∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ∀ x ∈ NoncuspidalInvariantCochains d l J, ‖L (cfc g (Rc d i (R' i)) x)‖ ≤ (1 - η) * ‖cfc g (Rc d i (R' i)) x‖ := by
  have hk : Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) k := hS.2.1.1
  have he : ∀ x ∈ NoncuspidalInvariantCochains d l J, eP d (dl l) i x ∈ CoK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (piP d (dl l) i) := fun x hx =>
    (c2 d (dl l) i (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) x).1 (((cc_iff d).1 hx).1 i)
  refine ⟨Rc d i (BumpSmoothing.opA (piP d (dl l) i) μ hk), fun x hx => placeKernelOperator_eq_placeOperator_opA (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hk x,
    fun x hx => cc_pres d (fun Y hY c => placeOperator_opA_commute_of_cwG d l hμ hk hY c)
      (fun c _ => kInvariantAtPlace_placeOperator_opA (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hk c) hx, ?_, ?_, ?_, ?_⟩
  · intro j x hx
    by_cases e : j = i
    · subst e
      exact lc_res (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hk (hR' j) (((cc_iff d).1 hx).1 j)
    · exact placeOperator_opA_commute_of_cwG d l hμ hk (CwG_Rc_of_ne d l hμ hR' i j e) x
  · intro V _ _ p x hx
    exact ⟨placeOperator_opA_commute_of_cwG d l hμ hk (Y := Th d l J V p) (cwG_opFin d _ i) x,
      placeOperator_opA_commute_of_cwG d l hμ hk (Y := star (Th d l J V p)) (cwG_star_opFin d _ i) x⟩
  · intro x hx
    have := (hS.2.2.2 _ _ (hR' i) _ (he x hx)).1
    exact (lc_norm (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) hk x).trans_le (this.trans_eq ((eP d (dl l) i).norm_map x))
  · intro g hg hgt x hx
    have h2 := (hS.2.2.2 _ _ (hR' i) _ (he x hx)).2.1 g hg hgt
    exact norm_cjE_cfc_le (eP d (dl l) i) (hR' i).sa hg x
      ((congrArg norm (BumpSmoothing.opA_eq_opF _ μ hk _)).trans_le h2)
end
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem isSelfAdjoint_cjE {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (e : X ≃ₗᵢ[ℂ] Y) {T : Y →L[ℂ] Y}
    (h : IsSelfAdjoint T) : IsSelfAdjoint (cjE e T) :=
  haveI : StarHomClass ((Y →L[ℂ] Y) ≃⋆ₐ[ℂ] (X →L[ℂ] X)) (Y →L[ℂ] Y) (X →L[ℂ] X) := ⟨fun f a => f.map_star' a⟩
  h.map (cjE e)
theorem GRes_Rc_of_ResY {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
    [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1))) (i : (A0 E n).I)
    {R' : CH (piP d δ i) (δ i) →L[ℂ] CH (piP d δ i) (δ i)} (hR : IsCentralResolvent (w i) μ (piP d δ i) R') : IsGlobalResolventAtPlace d w μ i (Rc d i R') :=
  ⟨piP d δ i, eP d δ i, R', fun B hB c => c1 d δ i μ B hB c, fun c => c2 d δ i (w i) c, hR, fun c => rfl⟩
theorem archGlue : ArchGlue := by
  intro E _ _ n d l μ hμ hU J hJ
  have := hμ
  have hex : ∀ i, ∃ R, IsCentralResolvent (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (piP d (dl l) i) R := fun i => resYEx (n + 1) (dl l i) _ μ hμ _
  choose R' hR' using hex
  refine ⟨fun i => Rc d i (R' i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => GRes_Rc_of_ResY d _ μ i (hR' i)
  · intro i
    exact isSelfAdjoint_cjE _ (hR' i).sa
  · exact fun i x hx => placeOperator_mem_noncuspidalInvariantCochains d l hμ J hR' i hx
  · exact fun i j x _ => placeOperator_comm d l hμ hR' i j x
  · exact fun V _ _ i p x _ => placeOperator_commute_heckeOperator d l hμ J hR' V i p x
  · exact fun c S ηS hS i => norm_apply_cfc_placeOperator_le d l hμ J hR' c (hS i)
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder

set_option maxHeartbeats 1000000 in
theorem specBd2_of (hHN : HeckeN) (hHP : HeckeP) (hAG : ArchGlue) (hJ : TwistedTraceFormula.S.JointFunctionalCalculusExists) (hPB : TwistedTraceFormula.S.PartBd)
    (hSL : SpecLoc) : SpecBd2 := by
  intro E _ _ n d l μ hμ hU J hJl
  obtain ⟨R, hRg, hRsa, hRK, hRR, hRT, hS⟩ := hAG E n d l μ hμ hU J hJl
  obtain ⟨𝒟, hAdm, hloc⟩ := hSL E n d l μ hμ hU J hJl
  refine ⟨𝒟, hAdm, fun V hV hVJ P hP η hη => ?_⟩
  let z : AutomorphicTensorProduct.Isob E → (V × Fin (n + 1) → ℂ) := fun B p => ev p.1.1 (n + 1) (p.2 + 1) (AutomorphicTensorProduct.satI B p.1.1)
  have hcont : ∀ B, ∃ εB > 0, ∀ t : V × Fin (n + 1) → ℂ, (∀ p, ‖t p - z B p‖ ≤ εB) →
      ‖MvPolynomial.eval t P - MvPolynomial.eval (z B) P‖ < η := by
    intro B
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 (MvPolynomial.continuous_eval P) (z B) η hη
    refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
    have h0 : dist t (z B) ≤ δ / 2 := (dist_pi_le_iff (r := δ / 2) (by positivity)).2 fun p => by
      rw [dist_eq_norm]; exact ht p
    have h1 : dist t (z B) < δ := lt_of_le_of_lt h0 (by linarith)
    have := hδ' t h1
    rwa [dist_eq_norm] at this
  choose εf hεf0 hεf using hcont
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le 𝒟 εf (fun B _ => hεf0 B)
  obtain ⟨r₁, δ₀, hr₁, hδ₀, hSLk⟩ := hloc V hV hVJ R hRg ε hε
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (1 + max r₁ 0) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by have := le_max_right r₁ 0; rw [hθdef]; linarith
  have hθ1 : θ < 1 := by have : max r₁ 0 < 1 := max_lt hr₁ one_pos; rw [hθdef]; linarith
  have hrθ : r₁ < θ := by have := le_max_left r₁ 0; rw [hθdef]; linarith
  refine ⟨1 / θ - 1, by rw [sub_pos, lt_div_iff₀ hθ0]; linarith, fun S ηS hSpK => ?_⟩
  have hθc : 1 / (1 + (1 / θ - 1)) = θ := by rw [add_sub_cancel, one_div_one_div]
  obtain ⟨η', hη'0, hη'⟩ := exists_pos_le Finset.univ ηS (fun i _ => (hSpK i).1)
  choose L hL using hS (1 / θ - 1) S ηS hSpK
  have hRK' : ∀ i, ∀ x ∈ NoncuspidalCochainSubmodule d l J, R i x ∈ NoncuspidalCochainSubmodule d l J := hRK
  have hTN := hHN E n d l hU J hJl V hV hVJ
  have hTP := hHP E n d l hU J hJl V hV hVJ
  have hloc' : ∀ u ∈ NoncuspidalCochainSubmodule d l J, ‖u‖ = 1 → ∀ (r : (A0 E n).I → ℝ) (t : V × Fin (n + 1) → ℂ), (∀ i, r₁ ≤ r i) →
      ∑ i, ‖R i u - (r i : ℂ) • u‖ + ∑ q, ‖Th d l J V q u - t q • u‖ ≤ δ₀ → ‖MvPolynomial.eval t P‖ < η := by
    intro u hu hu1 r t hr hs
    obtain ⟨B, hB, hBt⟩ := hSLk u r t hu.1.1 hu.1.2 hu.2 hu1 hr hs
    have := hεf B t (fun p => (hBt p).trans (hεle B hB))
    have hz : MvPolynomial.eval (z B) P = 0 := hP B hB
    rwa [hz, sub_zero] at this
  obtain ⟨a, hTK, ha⟩ := OperatorRestriction.absMain hJ hPB (NoncuspidalCochainSubmodule d l J) R (Th d l J V) hRsa hRK' (fun q x hx => (hTN q q x hx).1)
    (fun q x hx => (hTN q q x hx).2.1) hRR (hRT V hV hVJ) (fun p q x hx => (hTN p q x hx).2.2)
    (fun P => opFin d (dl l) (hkP d J V P)) (fun q => rfl) (fun P Q x hx => (hTP P Q x hx).1)
    (fun P Q x hx => (hTP P Q x hx).2.1) (fun a x hx => (hTP 0 0 x hx).2.2 a) P hδ₀ hη hrθ
    (le_max_left 0 (1 - η')) (max_lt one_pos (by linarith)) hloc' L (fun i => (hL i).2.1)
    (fun i => (hL i).2.2.1) (fun i => (hL i).2.2.2.1 V hV hVJ) (fun i => (hL i).2.2.2.2.1)
    (fun i g hg hgθ x hx => by
      have h1 := (hL i).2.2.2.2.2 g hg (by rw [hθc]; exact hgθ) x hx
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := hη' i (Finset.mem_univ i)
      exact (by linarith : 1 - ηS i ≤ 1 - η').trans (le_max_right _ _))
  refine ⟨a, 1, fun m x hx1 hx2 hx3 => ?_⟩
  have hxK : x ∈ NoncuspidalCochainSubmodule d l J := ⟨⟨hx1, hx2⟩, hx3⟩
  have hl : ∀ i : (A0 E n).I, i ∈ (Finset.univ : Finset (A0 E n).I).sort (· ≤ ·) := fun i =>
    (Finset.mem_sort _).2 (Finset.mem_univ i)
  have hU1 : ∀ y ∈ NoncuspidalCochainSubmodule d l J, Uop d μ S a (opFin d _ (hkP d J V P)) y =
      ((Finset.univ.sort (· ≤ ·)).map fun i => L i ^ a).prod (opFin d (dl l) (hkP d J V P) y) := by
    intro y hy
    unfold Uop
    exact foldr_eq (fun i => placeKernelOperator d μ i (S i)) L (fun i => (hL i).2.1) (fun i => (hL i).1) a _ _ (hTK y hy)
  have hstep : ∀ y ∈ (NoncuspidalCochainSubmodule d l J : Set (GlobalCochainSpace d (dl l))), Uop d μ S a (opFin d _ (hkP d J V P)) y ∈ NoncuspidalCochainSubmodule d l J ∧
      ‖Uop d μ S a (opFin d _ (hkP d J V P)) y‖ ≤ η * ‖y‖ := fun y hy => by
    rw [hU1 y hy]; exact ha _ hl y hy
  rw [one_mul]
  exact (iter_bound _ hη.le hstep m x hxK).2

theorem specBd2 (hHN : HeckeN) (hHP : HeckeP) (hSL : SpecLoc) : SpecBd2 :=
  specBd2_of hHN hHP TwistedTraceFormula.S.archGlue TwistedTraceFormula.S.jointFunctionalCalculusExists_holds TwistedTraceFormula.S.partBd hSL
end S
end TwistedTraceFormula
end
end
