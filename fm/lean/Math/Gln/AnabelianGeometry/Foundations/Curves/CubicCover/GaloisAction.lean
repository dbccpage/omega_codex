import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CubicCover.AutomorphismExtension
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ExG1CurveD

open B ExG1CurveA ExG1CurveB ExG1CurveC Polynomial HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

theorem tT_alg (θ : HE.Cl K ≃+* HE.Cl K) (p : Polynomial (HE.Cl K)) :
    tT θ (algebraMap _ (RatFunc (HE.Cl K)) p) = algebraMap _ (RatFunc (HE.Cl K)) (p.map θ.toRingHom) := by
  unfold tT
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem coeffAction_apply_branchFunction (θ : HE.Cl K ≃+* HE.Cl K) : tT θ (fx (HE.Cl K)) = fx (HE.Cl K) := by
  rw [fx, map_mul, map_sub, tT_X, tT_C, map_one]

def mA (g : HE.GK K) : Lc (HE.Cl K) ≃+* Lc (HE.Cl K) := eT (tT g.toRingEquiv) (coeffAction_apply_branchFunction _)

theorem mA_adjoinRoot_mk (g : HE.GK K) (q : Polynomial (RatFunc (HE.Cl K))) :
    mA g (AdjoinRoot.mk (CubicCoverPolynomial _) q) = AdjoinRoot.mk (CubicCoverPolynomial _) (q.map (tT g.toRingEquiv).toRingHom) :=
  eT_mk _ _ q

theorem tT_mul (g₁ g₂ : HE.GK K) (r : RatFunc (HE.Cl K)) :
    tT (g₁ * g₂).toRingEquiv r = tT g₁.toRingEquiv (tT g₂.toRingEquiv r) := by
  have h : (tT (g₁ * g₂).toRingEquiv).toRingHom =
      (tT g₁.toRingEquiv).toRingHom.comp (tT g₂.toRingEquiv).toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (HE.Cl K))) (RingHom.ext fun p => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, tT_alg,
      Polynomial.map_map]
    congr 2
  exact RingHom.congr_fun h r

theorem cubicCoverAction_mul (g₁ g₂ : HE.GK K) (x : Lc (HE.Cl K)) : mA (g₁ * g₂) x = mA g₁ (mA g₂ x) := by
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [mA_adjoinRoot_mk, mA_adjoinRoot_mk, mA_adjoinRoot_mk, Polynomial.map_map]
    congr 2
    ext r
    simp [tT_mul]

theorem mA_algebraMap (g : HE.GK K) (c : HE.Cl K) :
    mA g (algebraMap (HE.Cl K) (Lc (HE.Cl K)) c) = algebraMap (HE.Cl K) (Lc (HE.Cl K)) (g c) := by
  rw [IsScalarTower.algebraMap_apply (HE.Cl K) (RatFunc (HE.Cl K)) (Lc (HE.Cl K)),
    IsScalarTower.algebraMap_apply (HE.Cl K) (RatFunc (HE.Cl K)) (Lc (HE.Cl K)) (g c),
    AdjoinRoot.algebraMap_eq, mA, eT_of, tT_C]
  rfl

open Classical in
def cf (q : Polynomial (RatFunc (HE.Cl K))) : Finset (HE.Cl K) :=
  q.support.biUnion fun n => (q.coeff n).num.coeffs ∪ (q.coeff n).denom.coeffs

theorem map_fix (θ : HE.Cl K ≃+* HE.Cl K) (p : Polynomial (HE.Cl K)) (h : ∀ c ∈ p.coeffs, θ c = c) :
    p.map θ.toRingHom = p := by
  ext n
  rw [Polynomial.coeff_map]
  by_cases h0 : p.coeff n = 0
  · rw [h0, map_zero]
  · exact h _ (Polynomial.coeff_mem_coeffs h0)

theorem tT_fix (θ : HE.Cl K ≃+* HE.Cl K) (r : RatFunc (HE.Cl K)) (h1 : ∀ c ∈ r.num.coeffs, θ c = c)
    (h2 : ∀ c ∈ r.denom.coeffs, θ c = c) : tT θ r = r := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, tT_alg, tT_alg, map_fix θ _ h1, map_fix θ _ h2, RatFunc.num_div_denom]

open Classical in
theorem cubicCoverAction_mk_eq_of_fixes_coeffs (g : HE.GK K) (q : Polynomial (RatFunc (HE.Cl K))) (h : ∀ c ∈ cf q, g c = c) :
    mA g (AdjoinRoot.mk (CubicCoverPolynomial _) q) = AdjoinRoot.mk (CubicCoverPolynomial _) q := by
  rw [mA_adjoinRoot_mk]
  congr 1
  ext n
  rw [Polynomial.coeff_map]
  by_cases hn : n ∈ q.support
  · apply tT_fix
    · intro c hc
      exact h c (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_left _ hc⟩)
    · intro c hc
      exact h c (Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_right _ hc⟩)
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

open Classical in
theorem isOpen_stabilizer_mA (x : Lc (HE.Cl K)) : IsOpen {g : HE.GK K | mA g x = x} := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  let U : Set (HE.GK K) := ⋂ c ∈ cf q, (MulAction.stabilizer (HE.GK K) c : Set (HE.GK K))
  have hU : IsOpen U :=
    isOpen_biInter_finset fun c _ => stabilizer_isOpen_of_isIntegral c
  have hU1 : (1 : HE.GK K) ∈ U := by
    simp only [U, Set.mem_iInter]
    intro c _
    exact one_smul _ c
  have hUf : ∀ h ∈ U, mA h (AdjoinRoot.mk (CubicCoverPolynomial _) q) = AdjoinRoot.mk (CubicCoverPolynomial _) q := by
    intro h hh
    apply cubicCoverAction_mk_eq_of_fixes_coeffs
    intro c hc
    have := Set.mem_iInter₂.1 hh c hc
    exact this
  rw [isOpen_iff_mem_nhds]
  intro g0 hg0
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (isOpenMap_mul_left g0 U hU) ⟨1, hU1, mul_one g0⟩) ?_
  rintro _ ⟨h, hh, rfl⟩
  show mA (g0 * h) _ = _
  rw [cubicCoverAction_mul, hUf h hh]
  exact hg0

end ExG1CurveD
end G
end PadicSections
