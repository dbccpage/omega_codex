import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.CoordinateChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ExtendedTower

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_int_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨h1, h2, -⟩ := hGal X A T ⊤ isOpen_univ
  have : Algebra.IsIntegral (RatFunc (Qb p)) (T.M ⊤) := Algebra.IsIntegral.of_finite _ _
  exact isIntegral_trans (A := T.M ⊤) z (Algebra.IsIntegral.isIntegral z)

theorem map_mem_constants_of_map_x_mem_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : io T.x ∈ G.C') (z : T.KK) : io z ∈ G.C' := by
  have hC := G.C'_alg
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ G.C' := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this, hio]; exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ G.C' := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int_atEveryPrime hGal T z
  have hi : IsIntegral G.C' (io z) := by
    refine ⟨q.map (j.codRestrict G.C' hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one G.C' _
    (IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi))
  rw [← ha]; exact a.2
variable {T : PreAtEveryPrime A} {ac : ArithSemidirectProduct₂AtEveryPrime A →* RingAut T.KK} {φ : RatFunc (Qb p) →ₐ[Qb p] T.KK}

theorem om_mul_deriv_of_om_extendedActionTower_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hPnt : Pnt_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hφ : e3_Crd_atEveryPrime T ac φ)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {V : Subgroup X.F} {w : X.F → ℂ_[p]} {g : T.KK}
    (hg : (extendedActionTowerAtEveryPrime h hφ).IsFormOfHomomorphism V w g) : T.IsFormOfHomomorphism V w (g * Dx (φ RatFunc.X)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {φ RatFunc.X}
  have hyL : io (φ RatFunc.X) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((hPnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  have hyC : io (φ RatFunc.X) ∉ G.C' := fun k => hxC (map_mem_constants_of_map_x_mem_atEveryPrime hGal (extendedActionTowerAtEveryPrime h hφ) G io hio k T.x)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io q L' x1 F' hL' D' hio hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨⟨trivial, a1.2⟩, fun z => ?_⟩
    rw [e3_new_a_atEveryPrime, ← towerAction_eq_extended_action_inl_atEveryPrime h a1.1]; exact a2 z⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (φ RatFunc.X)) = io (Dx (φ RatFunc.X)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (φ RatFunc.X)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  ring

theorem e3_tower_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (hPnt : Pnt_Cut_atEveryPrime p) (hGi : AbsoluteGrothendieck.DeterminantFactorization.SurfaceSubgroupFirstProperty p)
    (hC : Cus_Cut_atEveryPrime p) (h : e3_Ext_atEveryPrime T ac) (hb : e3_B_atEveryPrime T) (hφ : e3_Crd_atEveryPrime T ac φ) (hT : T.Tower) :
    (e3_new_atEveryPrime hGi hC h hb hφ).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  refine ⟨V, hV, ?_⟩
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  obtain ⟨Dx, hDx, -⟩ := (hOm X A T V hV).2
  have key : ∀ g ∈ T.Frm V, ∃ g0 : T.KK, g0 ∈ (extendedActionTowerAtEveryPrime h hφ).Frm V ∧ g = g0 * Dx (φ RatFunc.X) := by
    rintro g ⟨w, hw, hg⟩
    have k := om_formOfWeightFunction_atEveryPrime hGal hOm (e3_new_atEveryPrime hGi hC h hb hφ) hV hw
    refine ⟨_, ⟨w, hw, k⟩, ?_⟩
    rw [← formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T hV hw hg]
    exact formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T hV hw (om_mul_deriv_of_om_extendedActionTower_atEveryPrime hGal hPnt h hφ Dx hDx k)
  have hle : T.CoverFunctionField V ≤ (extendedActionTowerAtEveryPrime h hφ).CoverFunctionField V := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨a, ha, rfl⟩ := key g hg
    obtain ⟨b, hb', rfl⟩ := key g' hg'
    by_cases hc : Dx (φ RatFunc.X) = 0
    · rw [hc, mul_zero, zero_div]; exact zero_mem _
    · rw [mul_div_mul_right _ _ hc]
      exact IntermediateField.subset_adjoin _ _ ⟨a, ha, b, hb', rfl⟩
  exact hle hz

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
