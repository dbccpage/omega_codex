import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.SplittingComparison

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem coe_inertia_mem_arith_subgroup {X : Ctx p} (A : Arith X.toBase) (τ : X.H0) : ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ A.G1 :=
  (A.mem τ).1 τ.2

theorem conj_mem_inertia_subgroup {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (τ : X.H0) : inertiaConjHom p (σ : padicAbsGaloisGroup p) τ ∈ X.H0 :=
  (A.mem _).2 (A.G1.mul_mem (A.G1.mul_mem σ.2 (coe_inertia_mem_arith_subgroup A τ)) (A.G1.inv_mem σ.2))

theorem rho_eq_arith_rho_restrict {X : Ctx p} (A : Arith X.toBase) (τ : X.H0) : X.ρ τ = A.ρ1 ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩ :=
  (A.res τ ⟨_, coe_inertia_mem_arith_subgroup A τ⟩ rfl).symm

theorem rho_conj_eq_cocycle_conj {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (τ : X.H0) (y : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ y =
      (A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹)⁻¹ * ((A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.ρ1 σ⁻¹ y)) * A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) * A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹ := by
  let t1 : A.G1 := ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩
  let k1 : X.H0 := ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩
  have e : ((σ * t1 * σ⁻¹ : A.G1) : padicAbsGaloisGroup p) = ((k1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    simp [t1, k1, inertiaConjHom]
  have h1 : A.ρ1 (σ * t1 * σ⁻¹) = X.ρ k1 := A.res k1 (σ * t1 * σ⁻¹) e
  have h2 : X.ρ τ = A.ρ1 t1 := rho_eq_arith_rho_restrict A τ
  show X.ρ k1 y = _
  rw [← h1, A.ρ_mul', A.ρ_mul', ← h2]

def conjTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) (τ : X.H0) : X.F :=
  A.ρ1 σ⁻¹ ((A.co σ σ⁻¹)⁻¹ * (v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v *
    (A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩)⁻¹) * A.co σ σ⁻¹) *
      X.ρ τ (A.co σ⁻¹ σ)

theorem conjTwist_one {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) : conjTwist A σ v 1 = 1 := by
  have e1 : (⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) ((1 : X.H0) : padicInertiaSubgroup p), conj_mem_inertia_subgroup A σ 1⟩ : X.H0) = 1 :=
    Subtype.ext (map_one _)
  have e2 : (⟨(((1 : X.H0) : padicInertiaSubgroup p) : padicAbsGaloisGroup p), coe_inertia_mem_arith_subgroup A 1⟩ : A.G1) = 1 := rfl
  have e3 : A.ρ1 σ⁻¹ (A.co σ σ⁻¹) = A.co σ⁻¹ σ := by simpa using A.ρ_co_inv σ⁻¹
  have e4 : X.ρ 1 = 1 := map_one _
  unfold conjTwist
  rw [e1, e2, e4, MulAut.one_apply, MulAut.one_apply, mul_one, A.co_one_right, inv_one, mul_one,
    inv_mul_cancel, one_mul, inv_mul_cancel_right, map_inv, e3, inv_mul_cancel]

theorem continuous_conjTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) :
    Continuous (conjTwist A σ v) := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  have hk : Continuous fun τ : X.H0 => (⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ : X.H0) :=
    ((continuous_kH p _).comp continuous_subtype_val).subtype_mk _
  have ht : Continuous fun τ : X.H0 => (⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), coe_inertia_mem_arith_subgroup A τ⟩ : A.G1) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hρk : Continuous fun τ : X.H0 => X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v :=
    hA.comp (hk.prodMk continuous_const)
  have ha : Continuous fun τ : X.H0 => A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹ :=
    A.co_cont.comp ((continuous_const.mul ht).prodMk continuous_const)
  have hb : Continuous fun τ : X.H0 => A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩ :=
    A.co_cont.comp (continuous_const.prodMk ht)
  have hin : Continuous fun τ : X.H0 => (A.co σ σ⁻¹)⁻¹ * (v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v *
      (A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩)⁻¹) * A.co σ σ⁻¹ :=
    (continuous_const.mul (((continuous_const.mul hρk).mul ha.inv).mul hb.inv)).mul continuous_const
  exact (A.cont.comp (continuous_const.prodMk hin)).mul (hA.comp (continuous_id.prodMk continuous_const))

theorem rho_conj_arithConj_eq_conjTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) (τ : X.H0) (w : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      v * A.ρ1 σ (conjTwist A σ v τ * X.ρ τ w * (conjTwist A σ v τ)⁻¹) * v⁻¹ := by
  have L1 : A.ρ1 σ (conjTwist A σ v τ) = v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v *
      (A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)) := by
    simp only [conjTwist, map_mul, map_inv, A.ρ_ρ_inv]
    group
  have L2 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (A.ρ1 σ w) =
      (A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)) * A.ρ1 σ (X.ρ τ w) * (A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)))⁻¹ *
          A.co σ ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩ * A.co (σ * ⟨τ, coe_inertia_mem_arith_subgroup A τ⟩) σ⁻¹ := by
    rw [rho_conj_eq_cocycle_conj, A.ρ_inv_ρ]
    simp only [map_mul, map_inv]
    group
  have e1 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v *
        X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (A.ρ1 σ w) *
          (X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ v)⁻¹ := by
    simp only [map_mul, map_inv]
  have e2 : A.ρ1 σ (conjTwist A σ v τ * X.ρ τ w * (conjTwist A σ v τ)⁻¹) =
      A.ρ1 σ (conjTwist A σ v τ) * A.ρ1 σ (X.ρ τ w) * (A.ρ1 σ (conjTwist A σ v τ))⁻¹ := by
    simp only [map_mul, map_inv]
  rw [e1, e2, L1, L2]
  group

theorem exists_open_subgroup_conjTwist_mem (X : Ctx p) (M : Mod X) (A : Arith X.toBase) (σ : A.G1) (v : X.F) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → conjTwist A σ v τ ∈ M.V := by
  have hU : IsOpen (conjTwist A σ v ⁻¹' (M.V : Set X.F)) := M.ex.1.preimage (continuous_conjTwist A σ v)
  have h1 : (1 : X.H0) ∈ conjTwist A σ v ⁻¹' (M.V : Set X.F) := by
    rw [Set.mem_preimage, conjTwist_one]; exact M.V.one_mem
  have hV : IsOpen (Subtype.val '' (conjTwist A σ v ⁻¹' (M.V : Set X.F))) :=
    X.hyp.1.2.1.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h1, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen', fun σ' hσ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨τ', -, rfl⟩ := hH hσ
    exact τ'.2
  · obtain ⟨τ', hτ', h⟩ := hH hτ
    rwa [← Subtype.ext h]

def twistOpenSubgroup (X : Ctx p) (M : Mod X) (A : Arith X.toBase) (σ : A.G1) (v : X.F) : Subgroup (padicInertiaSubgroup p) :=
  Classical.choose (exists_open_subgroup_conjTwist_mem X M A σ v)

theorem isOpen_twistOpenSubgroup (X : Ctx p) (M : Mod X) (A : Arith X.toBase) (σ : A.G1) (v : X.F) :
    IsOpen (twistOpenSubgroup X M A σ v : Set (padicInertiaSubgroup p)) := (Classical.choose_spec (exists_open_subgroup_conjTwist_mem X M A σ v)).1

theorem twistOpenSubgroup_le (X : Ctx p) (M : Mod X) (A : Arith X.toBase) (σ : A.G1) (v : X.F) :
    twistOpenSubgroup X M A σ v ≤ X.H0 := (Classical.choose_spec (exists_open_subgroup_conjTwist_mem X M A σ v)).2.1

theorem conjTwist_mem_of_mem_twistOpenSubgroup (X : Ctx p) (M : Mod X) (A : Arith X.toBase) (σ : A.G1) (v : X.F) (τ : X.H0)
    (h : (τ : padicInertiaSubgroup p) ∈ twistOpenSubgroup X M A σ v) : conjTwist A σ v τ ∈ M.V :=
  (Classical.choose_spec (exists_open_subgroup_conjTwist_mem X M A σ v)).2.2 τ h

open Classical in
def inertiaTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) : padicInertiaSubgroup p → X.F :=
  fun τ => if h : τ ∈ X.H0 then conjTwist A σ v ⟨τ, h⟩ else 1

theorem inertiaTwist_eq_conjTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) (τ : X.H0) :
    inertiaTwist A σ v τ = conjTwist A σ v τ := by
  simp [inertiaTwist]

theorem continuousOn_inertiaTwist {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) : ContinuousOn (inertiaTwist A σ v) X.H0 := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (inertiaTwist A σ v) = conjTwist A σ v := by
    funext τ
    exact inertiaTwist_eq_conjTwist A σ v τ
  rw [he]
  exact continuous_conjTwist A σ v

theorem arithConj_left_inverse {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v w : X.F) :
    (A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ (v * A.ρ1 σ w * v⁻¹) *
      ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹)⁻¹ = w := by
  simp only [map_mul, map_inv, A.ρ_inv_ρ]
  group

theorem arithConj_right_inverse {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v w : X.F) :
    v * A.ρ1 σ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ w * ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹)⁻¹) * v⁻¹ = w := by
  simp only [map_mul, map_inv, A.ρ_ρ_inv, A.ρ_co_inv]
  group

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def arithConj {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) (w : X.F) : X.F := v * A.ρ1 σ w * v⁻¹

theorem arithConj_mul {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v a b : X.F) :
    arithConj A σ v (a * b) = arithConj A σ v a * arithConj A σ v b := by
  simp only [arithConj, map_mul]
  group

theorem arithConj_inv {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v a : X.F) :
    arithConj A σ v a⁻¹ = (arithConj A σ v a)⁻¹ := by
  simp only [arithConj, map_inv]
  group

theorem continuous_arithConj {X : Ctx p} (A : Arith X.toBase) (σ : A.G1) (v : X.F) : Continuous (arithConj A σ v) :=
  (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const

theorem inv_smul_comp_arithConj_mem_weightHoms_one (X : Ctx p) (M : Mod X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (A : Arith X.toBase) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ arithConj A σ v w ∈ M.V) (φ : M.V → ℂ_[p])
    (hφ : φ ∈ HomsOfWeight₂ p X.ρ M.V 1) :
    (fun w : M.V => (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithConj A σ v w, (hN w).1 w.2⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
  simp only [HomsOfWeight₂, isCyclotomicEigenHom, isContinuousHomToCp, Set.mem_setOf_eq] at hφ ⊢
  obtain ⟨H, hHo, hHle, ⟨hc, hadd⟩, hE⟩ := hφ
  refine ⟨twistOpenSubgroup X M A σ v ⊓ H.comap (inertiaConjHom p (σ : padicAbsGaloisGroup p)), ?_,
    inf_le_left.trans (twistOpenSubgroup_le X M A σ v), ⟨?_, fun a b => ?_⟩, fun τ hτ u hu => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (isOpen_twistOpenSubgroup X M A σ v).inter (hHo.preimage (continuous_kH p _))
  · exact (continuous_const_smul _).comp
      (hc.comp ((continuous_arithConj A σ v).comp continuous_subtype_val |>.subtype_mk _))
  · have hab : (⟨arithConj A σ v (a * b), (hN _).1 (a * b).2⟩ : M.V) =
        ⟨arithConj A σ v a, (hN _).1 a.2⟩ * ⟨arithConj A σ v b, (hN _).1 b.2⟩ :=
      Subtype.ext (arithConj_mul A σ v a b)
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithConj A σ v (a * b), _⟩ =
      (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithConj A σ v a, _⟩ + (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithConj A σ v b, _⟩
    rw [hab, hadd]
    exact smul_add _ _ _
  · obtain ⟨hV, hk⟩ := Subgroup.mem_inf.1 hτ
    rw [Subgroup.mem_comap] at hk
    set ut := conjTwist A σ v τ with hut
    have hutV : ut ∈ M.V := conjTwist_mem_of_mem_twistOpenSubgroup X M A σ v τ hV
    have htw := rho_conj_arithConj_eq_conjTwist A σ v τ u
    have hm1 : arithConj A σ v ut ∈ M.V := (hN _).1 hutV
    have hm2 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (arithConj A σ v u) ∈ M.V := by
      show X.ρ _ (v * A.ρ1 σ u * v⁻¹) ∈ M.V
      rw [htw]
      exact (hN _).1 (M.V.mul_mem (M.V.mul_mem hutV hu) (M.V.inv_mem hutV))
    have e : arithConj A σ v (X.ρ τ u) = (arithConj A σ v ut)⁻¹ *
        X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ (arithConj A σ v u) * arithConj A σ v ut := by
      show _ = _ * X.ρ _ (v * A.ρ1 σ u * v⁻¹) * _
      rw [htw]
      show _ = _ * arithConj A σ v (ut * X.ρ τ u * ut⁻¹) * _
      rw [arithConj_mul, arithConj_mul, arithConj_inv]
      group
    have e' : (⟨arithConj A σ v (X.ρ τ u), (hN _).1 hu⟩ : M.V) =
        (⟨_, hm1⟩ : M.V)⁻¹ * ⟨_, hm2⟩ * ⟨_, hm1⟩ := Subtype.ext e
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨arithConj A σ v (X.ρ τ u), (hN _).1 hu⟩ = _
    rw [e', additive_apply_inv_mul_mul p hadd, hE ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, conj_mem_inertia_subgroup A σ τ⟩ hk ⟨_, (hN u).1 u.2⟩ hm2]
    have hch := inertiaCyclotomicChar_inertiaConjHom (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p).2
    simp only [Subtype.coe_eta] at hch
    rw [hch]
    exact smul_key (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ _

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.TransportRankOne.Pair
end
