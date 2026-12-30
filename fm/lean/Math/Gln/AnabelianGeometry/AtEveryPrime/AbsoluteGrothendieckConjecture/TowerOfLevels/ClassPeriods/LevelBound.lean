import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.LevelBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Congruence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.Restriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.LevelBoundStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ClassPeriods.ClassStabiliser

namespace AbsoluteGrothendieck.W77.ClassPeriods
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ancestorEtaCloseToNegEta_of_orbitCount_atEveryPrime (hI : InAtEveryPrime p) (hnl : LevelMatricesCocycleAtEveryPrime p) (hpr : PairsPermuteClassesAtEveryPrime p) (hb0 : AncestorLimitsBaseLevelAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p)
    (hqw : TowerStabiliserGroupAtEveryPrime p) : AncestorEtaCloseToNegEta₄AtEveryPrime p := by
  intro X A hG Φ hB a T f τ q hT hP hQ l
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hg := gHom_ab_comp_cocycle₂_atEveryPrime hqw hG Φ a T f τ q hT hP hQ l
  obtain ⟨hfree, -, hW, -⟩ := hqw X A hG Φ a T f τ hT hP
  obtain ⟨W, hW1, hW2, hW3, hW4, -⟩ := hW q hQ l
  obtain ⟨m1, hm1⟩ := (hcnt X A hG Φ a).2.2 _ hP.2.2 hfree (l + 1)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n13, n14, -, n16, n17, n18, n19⟩ := hnl X A Φ.toApAtEveryPrime.toScAtEveryPrime l
  obtain ⟨π, hπ, hπW, hπP⟩ := gHom_restrict_and_hy_eq_atEveryPrime hI (Φ.z 0).G (Φ.z l).G (Φ.ι0 l) n16 (Φ.φ0 l) n17 n18 n19
  obtain ⟨hA, hsum, -⟩ := hb0 X A Φ
  refine ⟨max m1 (l + 1), fun n hn x hx => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = ppAAtEveryPrime Φ l n x := ⟨_, rfl⟩
  have ha : Φ.IsAncestor₆ x l x' := hx' ▸ anc_composite_ancestor_atEveryPrime l n x
  rw [← hx']
  have hR : l ≤ (Φ.M l).R := by
    have h1 := hsum l
    have h2 : Φ.m l x' ≤ ∑ u, Φ.m l u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x')
    have h3 := (hA l x').2.2.2.1
    have h4 : (Φ.M 0).R - 1 ≠ 0 := fun h => by rw [h] at n13; omega
    have h5 := Nat.le_mul_of_pos_right ((Φ.V l).relIndex (Φ.V 0)) (Nat.pos_of_ne_zero h4)
    omega
  filter_upwards [pow_dvd_factorial_mul_P_add_ab₃_atEveryPrime (q := q) hnl hpr hT hP l (l + n) (by omega) π hπ (hm1 _ (by omega)) x hx x' ha,
    (hA l x').2.2.2.2.1] with t ht hcl r b
  obtain ⟨s1, s2, s3, s4⟩ := class_stabiliser_index_le_and_P_add_atEveryPrime hI (Φ.zt t l) _ hcl
  obtain ⟨w1, w2⟩ := hπW W hW2
  obtain ⟨g1, g2⟩ := hπP _ _ hg
  obtain ⟨a1, a2⟩ := ((hI.hy _ _ (Φ.z l).G).2.1 ((Φ.zt t l).P (Φ.rep l x' t)) s3).2.2.1 _ g1
  obtain ⟨S, hS⟩ : ∃ S : Subgroup (Φ.z l).G.De, S = ppSAtEveryPrime (Φ.zt t l) (Φ.rep l x' t) := ⟨_, rfl⟩
  have s1' : (Φ.z l).G.HoldsOnOpenGaussSubgroup (· ∈ S) := hS ▸ s1
  have s2' : S.index ≤ (Φ.M l).R := hS ▸ s2
  have hev : (Φ.z l).G.HoldsOnOpenGaussSubgroup (· ∈ S ⊓ W.comap π) := by
    obtain ⟨U, u1, u2⟩ := PointsSpecialisationsForms.Dx.gaussField_ev_forall_fintype (Φ.z l).G (Q := fun (i : Bool) σ => σ ∈ if i then S else W.comap π)
      (fun i => by cases i; exacts [w1, s1'])
    exact ⟨U, u1, fun σ hσ => ⟨u2 σ hσ true, u2 σ hσ false⟩⟩
  have hb := norm_hy_le_of_pow_dvd_atEveryPrime hI (Φ.z l).G (S ⊓ W.comap π) _ (Φ.k l) (Φ.M 0).R.factorial (Nat.factorial_pos _) hev a1
    (fun σ hσ σ' hσ' => by
      subst hS
      have e1 := s4 σ hσ.1 σ' hσ'.1
      funext i
      have e2 := (isHom_ab_apply₄_atEveryPrime (Φ.M l) i).2 _ ((hW1 _).1 hσ.2).2 _ ((hW1 _).1 hσ'.2).2
      have e3 : (Φ.zt t l).P (Φ.rep l x' t) (σ * σ') i =
        (Φ.zt t l).P (Φ.rep l x' t) σ i + (Φ.zt t l).P (Φ.rep l x' t) σ' i := congrFun e1 i
      have e4 : (Φ.M l).ab (q (π (σ * σ'))) i = (Φ.M l).ab (q (π σ)) i + (Φ.M l).ab (q (π σ')) i := by
        rw [map_mul, hW4 _ hσ.2 _ hσ'.2]; exact e2
      exact (congrArg₂ (· + ·) e3 e4).trans (add_add_add_comm _ _ _ _))
    (fun σ hσ i => by
      subst hS
      exact ht σ ⟨hσ.1, (hW1 _).1 hσ.2⟩ i) r (Φ.ι0 l b)
  rw [a2, Pi.add_apply, Pi.add_apply, g2] at hb
  refine le_trans hb (Real.rpow_le_rpow_of_exponent_le hp.le ?_)
  have i1 : (S ⊓ W.comap π).index ≤ (Φ.M l).R ^ 2 :=
    Subgroup.index_inf_le.trans (by rw [sq]; exact Nat.mul_le_mul s2' (w2.trans hW3.le))
  have i2 : 9 * (Φ.M l).R ^ 2 + (Φ.M 0).R.factorial + (Φ.M l).R + 9 ≤ Φ.k l := hB l
  have i3 : 9 * (S ⊓ W.comap π).index + (Φ.M 0).R.factorial + l ≤ Φ.k l := by omega
  have i4 : (9 * (S ⊓ W.comap π).index + (Φ.M 0).R.factorial + l : ℝ) ≤ Φ.k l := by exact_mod_cast i3
  linarith

end

end AbsoluteGrothendieck.W77.ClassPeriods
