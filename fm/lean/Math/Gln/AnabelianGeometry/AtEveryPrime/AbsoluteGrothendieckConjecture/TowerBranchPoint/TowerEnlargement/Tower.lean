import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Tower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.CoordinateChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.EnlargedCoordinate


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem embedding_mem_algClosed_subfield_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (S : Subfield G.CC) (hS : IsAlgClosed S) (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) ∈ S)
    (hx : io T.x ∈ S) (z : T.KK) : io z ∈ S := by
  let j : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hp : ∀ q : Polynomial (Qb p), j (algebraMap _ (RatFunc (Qb p)) q) ∈ S := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      have : j (algebraMap _ (RatFunc (Qb p)) (Polynomial.C a)) = io (algebraMap (Qb p) T.KK a) := by
        rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]; rfl
      rw [this]; exact hio a
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial k a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      refine mul_mem ha ?_
      rw [RatFunc.algebraMap_X]; exact hx
  have hj : ∀ r, j r ∈ S := fun r => by
    rw [← RatFunc.num_div_denom r, map_div₀]; exact div_mem (hp _) (hp _)
  obtain ⟨q, hqm, hq⟩ := e3_int_atEveryPrime hGal T z
  have hi : IsIntegral S (io z) := by
    refine ⟨q.map (j.codRestrict S hj), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have := congrArg io hq
    rw [Polynomial.hom_eval₂, map_zero] at this
    exact this
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one S _
    (IsAlgClosed.degree_eq_one_of_irreducible S (minpoly.irreducible hi))
  rw [← ha]; exact a.2

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
  (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include H hT hV hMx

theorem om_mul_deriv_of_om_enlargement_atEveryPrime (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) {W : Subgroup X.F}
    {w : X.F → ℂ_[p]} {g : T.KK} (hg : (enlargedPreTower₂AtEveryPrime H T hT hV hMx).IsFormOfHomomorphism W w g) :
    T.IsFormOfHomomorphism W w (g * Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X)) := by
  classical
  obtain ⟨m, c, P, h1, h2, h3⟩ := hg
  refine ⟨m, c, P, h1, h2, ?_⟩
  intro n G io q L x0 F hL D hio hxC hxL hD hEv
  obtain ⟨-, hext, -, -⟩ := ((H.pnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L x0 F hL D hxL hD
  obtain ⟨L', x1, F', hL', D', hle, hB, hD', hag⟩ := hext {enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X}
  have hyL : io (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) ∈ L' := hB _ (Finset.mem_singleton_self _)
  obtain ⟨-, -, -, hder⟩ := ((H.pnt X A T.toPre0AtEveryPrime).2 n G io hio hxC).2 L' x1 F' hL' D' (hle hxL) hD'
  have hyC : io (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) ∉ G.C' := fun k =>
    hxC (map_mem_constants_of_map_x_mem_atEveryPrime H.gal (enlargedPreTower₂AtEveryPrime H T hT hV hMx) G io hio k T.x)
  obtain ⟨S, hS, hS2⟩ := hEv
  obtain ⟨k1, k2⟩ := h3 n G io q L' x1 F' hL' D' hio hyC hyL hD' ⟨S, hS, fun σ hσ => by
    obtain ⟨a1, a2⟩ := hS2 σ hσ
    refine ⟨⟨le_curveStabiliser_atEveryPrime H T hT a1.1, a1.2⟩, fun z => ?_⟩
    rw [enlargedPreTower_a_of_mem_D₂_atEveryPrime H T hT hV hMx a1.1]; exact a2 z⟩
  refine ⟨k1, fun k => (k2 k).trans ?_⟩
  have e : D' k (io (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X)) =
      io (Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X)) * D k (io T.x) := by
    rw [hder Dx hDx _ hyL k, hag k _ hxL]
  show _ * D' k (io (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X)) = _
  rw [e]
  simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_fin_one, map_mul]
  ring

theorem enlargement_tower_atEveryPrime : (enlargedTower₂AtEveryPrime H T hT hV hMx).Tower := by
  intro z
  obtain ⟨W, hW, hz⟩ := hT z
  refine ⟨W, hW, ?_⟩
  have := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime hW
  obtain ⟨Dx, hDx, -⟩ := (H.om X A T W hW).2
  have key : ∀ g ∈ T.Frm W, ∃ g0 : T.KK, g0 ∈ (enlargedPreTower₂AtEveryPrime H T hT hV hMx).Frm W ∧
      g = g0 * Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) := by
    rintro g ⟨w, hw, hg⟩
    have k := om_formOfWeightFunction_atEveryPrime H.gal H.om (enlargedTower₂AtEveryPrime H T hT hV hMx) hW hw
    refine ⟨_, ⟨w, hw, k⟩, ?_⟩
    rw [← formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hW hw hg]
    exact formOfWeightFunction_eq_of_om_atEveryPrime H.gal H.om T hW hw (om_mul_deriv_of_om_enlargement_atEveryPrime H T hT hV hMx Dx hDx k)
  have hle : T.CoverFunctionField W ≤ (enlargedPreTower₂AtEveryPrime H T hT hV hMx).CoverFunctionField W := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩
    obtain ⟨a, ha, rfl⟩ := key g hg
    obtain ⟨b, hb', rfl⟩ := key g' hg'
    by_cases hc : Dx (enlargedCoordinate₂AtEveryPrime H T hT hV hMx RatFunc.X) = 0
    · rw [hc, mul_zero, zero_div]; exact zero_mem _
    · rw [mul_div_mul_right _ _ hc]
      exact IntermediateField.subset_adjoin _ _ ⟨a, ha, b, hb', rfl⟩
  exact hle hz

end

end

end AbsoluteGrothendieck.W82.En
