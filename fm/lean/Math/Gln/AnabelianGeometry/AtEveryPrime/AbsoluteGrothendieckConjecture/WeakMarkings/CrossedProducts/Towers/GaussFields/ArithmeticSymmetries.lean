import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.ArithmeticSymmetries
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.WeakMarkings.U.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem inertia_mem_arithmetic_galois_subgroup_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (τ : X.H0) : ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ A.G1 :=
  (A.mem τ).1 τ.2

theorem galois_conj_mem_inertia_subgroup_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (τ : X.H0) : inertiaConjHom p (σ : padicAbsGaloisGroup p) τ ∈ X.H0 :=
  (A.mem _).2 (A.G1.mul_mem (A.G1.mul_mem σ.2 (inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ)) (A.G1.inv_mem σ.2))

theorem inertia_action_eq_arithmetic_action_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (τ : X.H0) : X.ρ τ = A.ρ1 ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩ :=
  (A.res τ ⟨_, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩ rfl).symm

theorem inertia_action_conj_eq_cocycle_conj_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (τ : X.H0) (y : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ y =
      (A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹)⁻¹ * ((A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.ρ1 σ⁻¹ y)) * A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) * A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹ := by
  let t1 : A.G1 := ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩
  let k1 : X.H0 := ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩
  have e : ((σ * t1 * σ⁻¹ : A.G1) : padicAbsGaloisGroup p) = ((k1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
    simp [t1, k1, inertiaConjHom]
  have h1 : A.ρ1 (σ * t1 * σ⁻¹) = X.ρ k1 := A.res k1 (σ * t1 * σ⁻¹) e
  have h2 : X.ρ τ = A.ρ1 t1 := inertia_action_eq_arithmetic_action_atEveryPrime A τ
  show X.ρ k1 y = _
  rw [← h1, A.ρ_mul', A.ρ_mul', ← h2]

def arithmeticTwistAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (τ : X.H0) : X.F :=
  A.ρ1 σ⁻¹ ((A.co σ σ⁻¹)⁻¹ * (v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v *
    (A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩)⁻¹) * A.co σ σ⁻¹) *
      X.ρ τ (A.co σ⁻¹ σ)

theorem arithmeticTwist_one_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : arithmeticTwistAtEveryPrime A σ v 1 = 1 := by
  have e1 : (⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) ((1 : X.H0) : padicInertiaSubgroup p), galois_conj_mem_inertia_subgroup_atEveryPrime A σ 1⟩ : X.H0) = 1 :=
    Subtype.ext (map_one _)
  have e2 : (⟨(((1 : X.H0) : padicInertiaSubgroup p) : padicAbsGaloisGroup p), inertia_mem_arithmetic_galois_subgroup_atEveryPrime A 1⟩ : A.G1) = 1 := rfl
  have e3 : A.ρ1 σ⁻¹ (A.co σ σ⁻¹) = A.co σ⁻¹ σ := by simpa using A.ρ_co_inv σ⁻¹
  have e4 : X.ρ 1 = 1 := map_one _
  unfold arithmeticTwistAtEveryPrime
  rw [e1, e2, e4, MulAut.one_apply, MulAut.one_apply, mul_one, A.co_one_right, inv_one, mul_one,
    inv_mul_cancel, one_mul, inv_mul_cancel_right, map_inv, e3, inv_mul_cancel]

theorem continuous_arithmeticTwist_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) :
    Continuous (arithmeticTwistAtEveryPrime A σ v) := by
  have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
  have hk : Continuous fun τ : X.H0 => (⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ : X.H0) :=
    ((continuous_kH p _).comp continuous_subtype_val).subtype_mk _
  have ht : Continuous fun τ : X.H0 => (⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩ : A.G1) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hρk : Continuous fun τ : X.H0 => X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v :=
    hA.comp (hk.prodMk continuous_const)
  have ha : Continuous fun τ : X.H0 => A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹ :=
    A.co_cont.comp ((continuous_const.mul ht).prodMk continuous_const)
  have hb : Continuous fun τ : X.H0 => A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩ :=
    A.co_cont.comp (continuous_const.prodMk ht)
  have hin : Continuous fun τ : X.H0 => (A.co σ σ⁻¹)⁻¹ * (v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v *
      (A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩)⁻¹) * A.co σ σ⁻¹ :=
    (continuous_const.mul (((continuous_const.mul hρk).mul ha.inv).mul hb.inv)).mul continuous_const
  exact (A.cont.comp (continuous_const.prodMk hin)).mul (hA.comp (continuous_id.prodMk continuous_const))

theorem action_conj_eq_conj_arithmeticTwist_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (τ : X.H0) (w : X.F) :
    X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      v * A.ρ1 σ (arithmeticTwistAtEveryPrime A σ v τ * X.ρ τ w * (arithmeticTwistAtEveryPrime A σ v τ)⁻¹) * v⁻¹ := by
  have L1 : A.ρ1 σ (arithmeticTwistAtEveryPrime A σ v τ) = v⁻¹ * X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v *
      (A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)) := by
    simp only [arithmeticTwistAtEveryPrime, map_mul, map_inv, A.ρ_ρ_inv]
    group
  have L2 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (A.ρ1 σ w) =
      (A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹)⁻¹ * (A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩)⁻¹ *
        A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)) * A.ρ1 σ (X.ρ τ w) * (A.ρ1 σ (X.ρ τ (A.co σ⁻¹ σ)))⁻¹ *
          A.co σ ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩ * A.co (σ * ⟨τ, inertia_mem_arithmetic_galois_subgroup_atEveryPrime A τ⟩) σ⁻¹ := by
    rw [inertia_action_conj_eq_cocycle_conj_atEveryPrime, A.ρ_inv_ρ]
    simp only [map_mul, map_inv]
    group
  have e1 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (v * A.ρ1 σ w * v⁻¹) =
      X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v *
        X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (A.ρ1 σ w) *
          (X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ v)⁻¹ := by
    simp only [map_mul, map_inv]
  have e2 : A.ρ1 σ (arithmeticTwistAtEveryPrime A σ v τ * X.ρ τ w * (arithmeticTwistAtEveryPrime A σ v τ)⁻¹) =
      A.ρ1 σ (arithmeticTwistAtEveryPrime A σ v τ) * A.ρ1 σ (X.ρ τ w) * (A.ρ1 σ (arithmeticTwistAtEveryPrime A σ v τ))⁻¹ := by
    simp only [map_mul, map_inv]
  rw [e1, e2, L1, L2]
  group

theorem exists_open_subgroup_arithmeticTwist_mem_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧
      ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → arithmeticTwistAtEveryPrime A σ v τ ∈ M.V := by
  have hU : IsOpen (arithmeticTwistAtEveryPrime A σ v ⁻¹' (M.V : Set X.F)) := M.ex.1.preimage (continuous_arithmeticTwist_atEveryPrime A σ v)
  have h1 : (1 : X.H0) ∈ arithmeticTwistAtEveryPrime A σ v ⁻¹' (M.V : Set X.F) := by
    rw [Set.mem_preimage, arithmeticTwist_one_atEveryPrime]; exact M.V.one_mem
  have hV : IsOpen (Subtype.val '' (arithmeticTwistAtEveryPrime A σ v ⁻¹' (M.V : Set X.F))) :=
    X.hyp.1.2.1.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ⟨1, h1, rfl⟩
  refine ⟨H.toSubgroup, H.isOpen', fun σ' hσ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨τ', -, rfl⟩ := hH hσ
    exact τ'.2
  · obtain ⟨τ', hτ', h⟩ := hH hτ
    rwa [← Subtype.ext h]

def twistOpenSubgroup₂AtEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : Subgroup (padicInertiaSubgroup p) :=
  Classical.choose (exists_open_subgroup_arithmeticTwist_mem_atEveryPrime X M A σ v)

theorem isOpen_twistOpenSubgroup₂_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) :
    IsOpen (twistOpenSubgroup₂AtEveryPrime X M A σ v : Set (padicInertiaSubgroup p)) := (Classical.choose_spec (exists_open_subgroup_arithmeticTwist_mem_atEveryPrime X M A σ v)).1

theorem twistOpenSubgroup_le₂_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) :
    twistOpenSubgroup₂AtEveryPrime X M A σ v ≤ X.H0 := (Classical.choose_spec (exists_open_subgroup_arithmeticTwist_mem_atEveryPrime X M A σ v)).2.1

theorem arithmeticTwist_mem_of_mem_twistOpenSubgroup_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (τ : X.H0)
    (h : (τ : padicInertiaSubgroup p) ∈ twistOpenSubgroup₂AtEveryPrime X M A σ v) : arithmeticTwistAtEveryPrime A σ v τ ∈ M.V :=
  (Classical.choose_spec (exists_open_subgroup_arithmeticTwist_mem_atEveryPrime X M A σ v)).2.2 τ h

open Classical in
def extendedArithmeticTwistAtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : padicInertiaSubgroup p → X.F :=
  fun τ => if h : τ ∈ X.H0 then arithmeticTwistAtEveryPrime A σ v ⟨τ, h⟩ else 1

theorem extendedArithmeticTwist_coe_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (τ : X.H0) :
    extendedArithmeticTwistAtEveryPrime A σ v τ = arithmeticTwistAtEveryPrime A σ v τ := by
  simp [extendedArithmeticTwistAtEveryPrime]

theorem continuousOn_extendedArithmeticTwist_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : ContinuousOn (extendedArithmeticTwistAtEveryPrime A σ v) X.H0 := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p)) (extendedArithmeticTwistAtEveryPrime A σ v) = arithmeticTwistAtEveryPrime A σ v := by
    funext τ
    exact extendedArithmeticTwist_coe_atEveryPrime A σ v τ
  rw [he]
  exact continuous_arithmeticTwist_atEveryPrime A σ v

theorem twistedConjugation_left_inverse_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v w : X.F) :
    (A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ (v * A.ρ1 σ w * v⁻¹) *
      ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹)⁻¹ = w := by
  simp only [map_mul, map_inv, A.ρ_inv_ρ]
  group

theorem twistedConjugation_right_inverse_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v w : X.F) :
    v * A.ρ1 σ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹ * A.ρ1 σ⁻¹ w * ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹)⁻¹) * v⁻¹ = w := by
  simp only [map_mul, map_inv, A.ρ_ρ_inv, A.ρ_co_inv]
  group

end

end AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.WeakMarkings.U.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def twistedConjugation₂AtEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (w : X.F) : X.F := v * A.ρ1 σ w * v⁻¹

theorem twistedConjugation_mul_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v a b : X.F) :
    twistedConjugation₂AtEveryPrime A σ v (a * b) = twistedConjugation₂AtEveryPrime A σ v a * twistedConjugation₂AtEveryPrime A σ v b := by
  simp only [twistedConjugation₂AtEveryPrime, map_mul]
  group

theorem twistedConjugation_inv_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v a : X.F) :
    twistedConjugation₂AtEveryPrime A σ v a⁻¹ = (twistedConjugation₂AtEveryPrime A σ v a)⁻¹ := by
  simp only [twistedConjugation₂AtEveryPrime, map_inv]
  group

theorem continuous_twistedConjugation_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) : Continuous (twistedConjugation₂AtEveryPrime A σ v) :=
  (continuous_const.mul (A.cont.comp (continuous_const.prodMk continuous_id))).mul continuous_const

theorem weight_one_comp_twistedConjugation_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ v w ∈ M.V) (φ : M.V → ℂ_[p])
    (hφ : φ ∈ HomsOfWeight₂ p X.ρ M.V 1) :
    (fun w : M.V => (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨twistedConjugation₂AtEveryPrime A σ v w, (hN w).1 w.2⟩) ∈ HomsOfWeight₂ p X.ρ M.V 1 := by
  simp only [HomsOfWeight₂, isCyclotomicEigenHom, isContinuousHomToCp, Set.mem_setOf_eq] at hφ ⊢
  obtain ⟨H, hHo, hHle, ⟨hc, hadd⟩, hE⟩ := hφ
  refine ⟨twistOpenSubgroup₂AtEveryPrime X M A σ v ⊓ H.comap (inertiaConjHom p (σ : padicAbsGaloisGroup p)), ?_,
    inf_le_left.trans (twistOpenSubgroup_le₂_atEveryPrime X M A σ v), ⟨?_, fun a b => ?_⟩, fun τ hτ u hu => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (isOpen_twistOpenSubgroup₂_atEveryPrime X M A σ v).inter (hHo.preimage (continuous_kH p _))
  · exact (continuous_const_smul _).comp
      (hc.comp ((continuous_twistedConjugation_atEveryPrime A σ v).comp continuous_subtype_val |>.subtype_mk _))
  · have hab : (⟨twistedConjugation₂AtEveryPrime A σ v (a * b), (hN _).1 (a * b).2⟩ : M.V) =
        ⟨twistedConjugation₂AtEveryPrime A σ v a, (hN _).1 a.2⟩ * ⟨twistedConjugation₂AtEveryPrime A σ v b, (hN _).1 b.2⟩ :=
      Subtype.ext (twistedConjugation_mul_atEveryPrime A σ v a b)
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨twistedConjugation₂AtEveryPrime A σ v (a * b), _⟩ =
      (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨twistedConjugation₂AtEveryPrime A σ v a, _⟩ + (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨twistedConjugation₂AtEveryPrime A σ v b, _⟩
    rw [hab, hadd]
    exact smul_add _ _ _
  · obtain ⟨hV, hk⟩ := Subgroup.mem_inf.1 hτ
    rw [Subgroup.mem_comap] at hk
    set ut := arithmeticTwistAtEveryPrime A σ v τ with hut
    have hutV : ut ∈ M.V := arithmeticTwist_mem_of_mem_twistOpenSubgroup_atEveryPrime X M A σ v τ hV
    have htw := action_conj_eq_conj_arithmeticTwist_atEveryPrime A σ v τ u
    have hm1 : twistedConjugation₂AtEveryPrime A σ v ut ∈ M.V := (hN _).1 hutV
    have hm2 : X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (twistedConjugation₂AtEveryPrime A σ v u) ∈ M.V := by
      show X.ρ _ (v * A.ρ1 σ u * v⁻¹) ∈ M.V
      rw [htw]
      exact (hN _).1 (M.V.mul_mem (M.V.mul_mem hutV hu) (M.V.inv_mem hutV))
    have e : twistedConjugation₂AtEveryPrime A σ v (X.ρ τ u) = (twistedConjugation₂AtEveryPrime A σ v ut)⁻¹ *
        X.ρ ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ (twistedConjugation₂AtEveryPrime A σ v u) * twistedConjugation₂AtEveryPrime A σ v ut := by
      show _ = _ * X.ρ _ (v * A.ρ1 σ u * v⁻¹) * _
      rw [htw]
      show _ = _ * twistedConjugation₂AtEveryPrime A σ v (ut * X.ρ τ u * ut⁻¹) * _
      rw [twistedConjugation_mul_atEveryPrime, twistedConjugation_mul_atEveryPrime, twistedConjugation_inv_atEveryPrime]
      group
    have e' : (⟨twistedConjugation₂AtEveryPrime A σ v (X.ρ τ u), (hN _).1 hu⟩ : M.V) =
        (⟨_, hm1⟩ : M.V)⁻¹ * ⟨_, hm2⟩ * ⟨_, hm1⟩ := Subtype.ext e
    show (σ : padicAbsGaloisGroup p)⁻¹ • φ ⟨twistedConjugation₂AtEveryPrime A σ v (X.ρ τ u), (hN _).1 hu⟩ = _
    rw [e', additive_apply_inv_mul_mul p hadd, hE ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩ hk ⟨_, (hN u).1 u.2⟩ hm2]
    have hch := inertiaCyclotomicChar_inertiaConjHom (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p).2
    simp only [Subtype.coe_eta] at hch
    rw [hch]
    exact smul_key (σ : padicAbsGaloisGroup p) ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ _

end

end AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.WeakMarkings.U.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_twistedConjugation_eq_zero_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ v w ∈ M.V)
    {w : X.F} (hw : w ∈ M.V) (h0 : M.ab w = 0) : M.ab (twistedConjugation₂AtEveryPrime A σ v w) = 0 :=
  (hF ⟨_, (hN w).1 hw⟩).2 fun φ hφ => (smul_eq_zero_iff_eq ((σ : padicAbsGaloisGroup p)⁻¹)).1
    ((hF ⟨w, hw⟩).1 h0 _ (weight_one_comp_twistedConjugation_atEveryPrime X M act hP A σ v hN φ hφ))

theorem ab_twistedConjugation_congr_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ v w ∈ M.V)
    {w w' : X.F} (hw : w ∈ M.V) (hw' : w' ∈ M.V) (he : M.ab w = M.ab w') :
    M.ab (twistedConjugation₂AtEveryPrime A σ v w) = M.ab (twistedConjugation₂AtEveryPrime A σ v w') := by
  have hm : w'⁻¹ * w ∈ M.V := M.V.mul_mem (M.V.inv_mem hw') hw
  have h0 : M.ab (w'⁻¹ * w) = 0 := by
    rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw') hw, markedPair_ab_inv_atEveryPrime p M act hP hw', he, neg_add_cancel]
  calc M.ab (twistedConjugation₂AtEveryPrime A σ v w) = M.ab (twistedConjugation₂AtEveryPrime A σ v (w' * (w'⁻¹ * w))) := by rw [mul_inv_cancel_left]
    _ = M.ab (twistedConjugation₂AtEveryPrime A σ v w') + M.ab (twistedConjugation₂AtEveryPrime A σ v (w'⁻¹ * w)) := by
      rw [twistedConjugation_mul_atEveryPrime, markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 hw') ((hN _).1 hm)]
    _ = M.ab (twistedConjugation₂AtEveryPrime A σ v w') := by rw [ab_twistedConjugation_eq_zero_atEveryPrime X M act hP hF A σ v hN hm h0, add_zero]

theorem exists_linearMap_ab_twistedConjugation_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : SenSplittingMarkedGroup.Pair p X.ρ M.V act M.ab)
    (hF : M.IsFull) (A : ArithAtEveryPrime X) (σ : A.G1) (v : X.F) (hN : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ v w ∈ M.V) :
    ∃ f : M.B →ₗ[ℤ_[p]] M.B, ∀ w ∈ M.V, f (M.ab w) = M.ab (twistedConjugation₂AtEveryPrime A σ v w) := by
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  choose wa hwa hwa' using hs
  let f : M.B → M.B := fun a => M.ab (twistedConjugation₂AtEveryPrime A σ v (wa a))
  have hf : ∀ w ∈ M.V, f (M.ab w) = M.ab (twistedConjugation₂AtEveryPrime A σ v w) := fun w hw =>
    ab_twistedConjugation_congr_atEveryPrime X M act hP hF A σ v hN (hwa _) hw (hwa' _)
  have hadd : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    have hab : M.ab (wa a * wa b) = a + b := by
      rw [markedPair_ab_mul_atEveryPrime p M act hP (hwa a) (hwa b), hwa', hwa']
    calc f (a + b) = f (M.ab (wa a * wa b)) := by rw [hab]
      _ = M.ab (twistedConjugation₂AtEveryPrime A σ v (wa a * wa b)) := hf _ (M.V.mul_mem (hwa a) (hwa b))
      _ = M.ab (twistedConjugation₂AtEveryPrime A σ v (wa a) * twistedConjugation₂AtEveryPrime A σ v (wa b)) := by rw [twistedConjugation_mul_atEveryPrime]
      _ = f a + f b := markedPair_ab_mul_atEveryPrime p M act hP ((hN _).1 (hwa a)) ((hN _).1 (hwa b))
  have : CompactSpace M.V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen M.V M.ex.1).isCompact
  have hg : Continuous fun w : M.V => M.ab w :=
    continuous_pi fun i => continuousOn_iff_continuous_domRestrict.1 (hP.2.2.1 i).1
  have hq : IsQuotientMap (fun w : M.V => M.ab w) :=
    IsClosedMap.isQuotientMap hg.isClosedMap hg (fun a => ⟨⟨wa a, hwa a⟩, hwa' a⟩)
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have e : f ∘ (fun w : M.V => M.ab w) = fun w : M.V => M.ab (twistedConjugation₂AtEveryPrime A σ v w) :=
      funext fun w => hf w w.2
    rw [e]
    exact hg.comp (Continuous.subtype_mk ((continuous_twistedConjugation_atEveryPrime A σ v).comp continuous_subtype_val)
      fun w => (hN w).1 w.2)
  have hsmul : ∀ (c : ℤ_[p]) (a : M.B), f (c • a) = c • f a := by
    intro c a
    have hz : ∀ n : ℤ, f ((n : ℤ_[p]) • a) = (n : ℤ_[p]) • f a := by
      intro n
      have h1 := map_zsmul (AddMonoidHom.mk' f hadd) n a
      simp only [AddMonoidHom.mk'_apply] at h1
      simp only [Int.cast_smul_eq_zsmul]
      exact h1
    have h1 : Continuous fun c : ℤ_[p] => f (c • a) := hfc.comp (continuous_id.smul continuous_const)
    have h2 : Continuous fun c : ℤ_[p] => c • f a := continuous_id.smul continuous_const
    exact congrFun (PadicInt.denseRange_intCast.equalizer h1 h2 (funext hz)) c
  exact ⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul }, hf⟩

theorem exists_symmetry_of_twistedConjugation_atEveryPrime (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (A : ArithAtEveryPrime X) (v : X.F) (σ : A.G1) (hF : M.IsFull)
    (hN : ∀ w, w ∈ M.V ↔ v * A.ρ1 σ w * v⁻¹ ∈ M.V) :
    ∃ y : SymAtEveryPrime M M, y.σ = σ ∧ ∀ w ∈ M.V, y.φ w = v * A.ρ1 σ w * v⁻¹ := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  have hN1 : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ v w ∈ M.V := hN
  have hb1 : ∀ w, twistedConjugation₂AtEveryPrime A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹) (twistedConjugation₂AtEveryPrime A σ v w) = w := twistedConjugation_left_inverse_atEveryPrime A σ v
  have hb2 : ∀ w, twistedConjugation₂AtEveryPrime A σ v (twistedConjugation₂AtEveryPrime A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹) w) = w := twistedConjugation_right_inverse_atEveryPrime A σ v
  have hN2 : ∀ w, w ∈ M.V ↔ twistedConjugation₂AtEveryPrime A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹) w ∈ M.V := fun w => by
    rw [hN1 (twistedConjugation₂AtEveryPrime A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹) w), hb2]
  obtain ⟨f, hf⟩ := exists_linearMap_ab_twistedConjugation_atEveryPrime X M act hP hF A σ v hN1
  obtain ⟨g, hg⟩ := exists_linearMap_ab_twistedConjugation_atEveryPrime X M act hP hF A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹) hN2
  have hs : ∀ a : M.B, ∃ w ∈ M.V, M.ab w = a := hP.2.2.2.1
  have hfg : f.comp g = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hg w hw, hf _ ((hN2 w).1 hw), hb2, LinearMap.id_apply]
  have hgf : g.comp f = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨w, hw, rfl⟩ := hs a
    rw [LinearMap.comp_apply, hf w hw, hg _ ((hN1 w).1 hw), hb1, LinearMap.id_apply]
  refine ⟨⟨twistedConjugation₂AtEveryPrime A σ v, ⟨fun w hw => (hN1 w).1 hw, fun a _ b _ h => ?_,
      fun w hw => ⟨_, (hN2 w).1 hw, hb2 w⟩⟩,
    fun a _ b _ => twistedConjugation_mul_atEveryPrime A σ v a b, (continuous_twistedConjugation_atEveryPrime A σ v).continuousOn,
    σ, extendedArithmeticTwistAtEveryPrime A σ v, ⟨twistOpenSubgroup₂AtEveryPrime X M A σ v, isOpen_twistOpenSubgroup₂_atEveryPrime X M A σ v,
      twistOpenSubgroup_le₂_atEveryPrime X M A σ v, (continuousOn_extendedArithmeticTwist_atEveryPrime A σ v).mono (twistOpenSubgroup_le₂_atEveryPrime X M A σ v), fun τ hτ => ?_⟩,
    LinearEquiv.ofLinear f g hfg hgf, fun w hw => (hf w hw).symm⟩, rfl, fun w _ => rfl⟩
  · have h2 := congrArg (twistedConjugation₂AtEveryPrime A σ⁻¹ ((A.co σ⁻¹ σ)⁻¹ * A.ρ1 σ⁻¹ v⁻¹)) h
    rwa [hb1, hb1] at h2
  · refine ⟨by rw [extendedArithmeticTwist_coe_atEveryPrime]; exact arithmeticTwist_mem_of_mem_twistOpenSubgroup_atEveryPrime X M A σ v τ hτ,
      ⟨inertiaConjHom p (σ : padicAbsGaloisGroup p) τ, galois_conj_mem_inertia_subgroup_atEveryPrime A σ τ⟩, rfl, fun w _ => by rw [extendedArithmeticTwist_coe_atEveryPrime]; exact action_conj_eq_conj_arithmeticTwist_atEveryPrime A σ v τ w⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.TransportRankOne.Pair

end
