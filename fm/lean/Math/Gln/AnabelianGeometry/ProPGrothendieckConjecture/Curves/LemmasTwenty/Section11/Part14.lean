import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Pointwise
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)

theorem smallSizesGiveTotalInertia_of (lu : SmoothLayersFormModPower) : SmallSizesGiveTotalInertia := by
  intro p hp Y T v D ζ U s hv hc hz hs N hN cN nN h u hu
  obtain ⟨⟨I, eI, cI, -⟩, -, sm, -⟩ := lu p Y T v D ζ U s hv hc hz hs
  have main : ∀ n, ∀ V ≤ U.toSubgroup, IsOpen (V : Set Y.Q) → I ⊓ U.toSubgroup ⊔ N ≤ V → V.index = n → V = U.toSubgroup := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hle hV hH hn
      refine hle.eq_or_lt.resolve_right fun hl => ?_
      obtain ⟨d, dO, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.A.P.exists_mem_normalizer_pow_mem_of_lt Y _ V hV hl
      have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
      have e0 := ih _ (hn ▸ Subgroup.index_strictAnti l) _ (sup_le (Subgroup.zpowers_le.2 dO) hle) (Subgroup.isOpen_mono l.le hV) (hH.trans l.le) rfl
      obtain ⟨θ, hθ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV dn dp dV
      have sV := (sm ⟨V, hV⟩ hle).2 fun c o => hH (Subgroup.mem_sup_left ⟨eI.ge o.1, o.2⟩)
      have yp : y ^ p ∈ fx (Qb p) T.af U.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun c o => by
        have e1 : T.af d (y ^ p) = y ^ p := by rw [map_pow, e, _root_.smul_pow, hθ.pow_eq_one, one_smul]
        rw [← e0] at o
        exact (sup_le (Subgroup.zpowers_le.2 e1) ((tower_mem_fixedField_iff T _ _).1 (pow_mem hy p)) : _ ≤ (MulAction.stabilizer (RingAut T.KK) (y ^ p)).comap T.af) o
      have yU := h y ((tower_mem_fixedField_iff T _ _).2 fun c o => (tower_mem_fixedField_iff T _ _).1 hy c (hH (Subgroup.mem_sup_right o))) yp (by
        rw [map_div₀, div_le_iff₀' (v.pos y0)]
        exact (sV.2.2.2.2 y hy).2)
      rw [(tower_mem_fixedField_iff T _ _).1 yU d dO, eq_comm, Algebra.smul_def, mul_eq_right₀ y0, map_eq_one_iff _ (algebraMap (Qb p) T.KK).injective] at e
      exact hθ.ne_one hp.out.one_lt e
  have eH : ((I ⊓ U.toSubgroup ⊔ N : Subgroup Y.Q) : Set Y.Q) = ((I ⊓ U.toSubgroup : Subgroup Y.Q) : Set Y.Q) * (N : Set Y.Q) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ (inf_le_right.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hN).1 nN))
  have cH : IsClosed ((I ⊓ U.toSubgroup ⊔ N : Subgroup Y.Q) : Set Y.Q) := by
    rw [eH]
    exact ((cI.inter U.isClosed).isCompact.mul cN.isCompact).isClosed
  obtain ⟨c, m, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 _ cH (T.af u) fun z o => by
    have := main _ (U.toSubgroup ⊓ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) inf_le_left (U.isOpen.inter (T.lin.2 z))
      (le_inf (sup_le inf_le_right hN) o) rfl
    rw [← this] at hu
    exact hu.2
  obtain rfl := T.inj e
  obtain ⟨d, m1, n, m2, rfl⟩ : c ∈ ((I ⊓ U.toSubgroup : Subgroup Y.Q) : Set Y.Q) * (N : Set Y.Q) := eH ▸ m
  exact ⟨d, eI ▸ m1.1, by simpa using m2⟩
end ProPGrothendieck.CurveTowers.T.K
