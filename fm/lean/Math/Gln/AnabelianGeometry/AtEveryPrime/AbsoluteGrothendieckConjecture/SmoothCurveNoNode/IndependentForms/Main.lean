import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IndependentForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.TowerForms.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IndependentForms.CuspCosets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Main

namespace AbsoluteGrothendieck.SmoothCurveNoNode.IndependentForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem exists_conj_branch_place_atEveryPrime {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {O : Place (Qb p) T.KK} {c : Fin X.n} {t d0 f : X.F} (hd : d0 ≠ 1)
    (hm : T.MapsPlaceTo₃ d0 O O) (hI : d0 ∈ Cyc (t * X.x c * t⁻¹)) (hf : f ∈ T.D) :
    ∃ O' : Place (Qb p) T.KK, T.MapsPlaceTo₃ (f * d0 * f⁻¹) O' O' ∧ f * d0 * f⁻¹ ∈ Cyc (f * t * X.x c * (f * t)⁻¹) ∧
      f * d0 * f⁻¹ ≠ 1 := by
  obtain ⟨O', h1⟩ := exists_movesPlace_to_atEveryPrime T (T.D.inv_mem hf) O
  have h2 := movesPlace_inv₂_atEveryPrime T h1
  rw [inv_inv] at h2
  have h4 := movesPlace_mul₂_atEveryPrime T (movesPlace_mul₂_atEveryPrime T h1 hm) h2
  rw [← mul_assoc] at h4
  refine ⟨O', h4, ?_, by rwa [Ne, conj_eq_one_iff]⟩
  have h5 := conj_mem_cyc_conj_of_mem₄ f hI
  have e : f * (t * X.x c * t⁻¹) * f⁻¹ = f * t * X.x c * (f * t)⁻¹ := by group
  rwa [e] at h5

theorem value_eq_zero_of_form_zero_atEveryPrime {A : ArithAtEveryPrime X} (ho : ConnectingDifferentialPropertiesAtEveryPrime p) (T : FinitelyRamifiedTowerAtEveryPrime A) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A N) (h : T.IsFormOfHomomorphism N w 0) {P : Place (Qb p) T.KK} {ν : X.F}
    (hν : T.Gen N P ν) : w ν = 0 := by
  have := (R.gal1AtEveryPrime p X A T.toPre0AtEveryPrime N hN).1
  obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime (R.gal1AtEveryPrime p) T.toPre0AtEveryPrime hN P
  obtain ⟨t, ht⟩ := exists_isUnif_thm b
  have h0 : T.IsFormOfHomomorphism N w ((0 : T.M N) : T.KK) := by simpa using h
  exact ((R.tower_form_value_at_generator_atEveryPrime (R.gal1AtEveryPrime p) ho T hN hw h0 hb hν ht).2.1).mpr (by rw [zero_div]; exact b.1.zero_mem)

theorem two_independent_forms_of_centreless_atEveryPrime (hz : ProPCurveIsomorphisms.Zen_Cut_atEveryPrime p) (hc : CentraliserPropertiesAtEveryPrime p) : Two_Cut_atEveryPrime p := by
  intro ho X A T hL hNd
  obtain ⟨O, c, t, d0, hd0, hm0, hI0⟩ := hL
  obtain ⟨O', d, hmd, hdC⟩ := hNd
  have hg := R.gal1AtEveryPrime p
  have hpow : PadicPowersAtEveryPrime p := AbsoluteGrothendieck.TowerFormsPoints.CU.padicPowers_proof_atEveryPrime
  have hdI : d ∉ Cyc (t * X.x c * t⁻¹) := fun h => hdC ⟨c, t, h⟩
  have hd2 := mul_self_not_mem_cusp_group_atEveryPrime hz hc c t d hdI
  have ha : d⁻¹ ∉ Cyc (t * X.x c * t⁻¹) := fun h => hdI (by simpa using (Cyc (t * X.x c * t⁻¹)).inv_mem h)
  have hb : (d * d)⁻¹ ∉ Cyc (t * X.x c * t⁻¹) := fun h => hd2 (by simpa using (Cyc (t * X.x c * t⁻¹)).inv_mem h)
  obtain ⟨N0, hN0o, hN0n, hN0⟩ := exists_open_normal_mul_not_mem_atEveryPrime _ (Subgroup.isClosed_topologicalClosure _) _ _ ha hb
  refine ⟨N0, hN0o, fun N hN hle => ?_⟩
  obtain ⟨-, K, c', t', hu, hy⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.openSubgroup_cusps_statement_atEveryPrime p X A N hN
  obtain ⟨i0, ⟨hc0, v0, hv0, s0, hs0, he0⟩, -⟩ := hu c (1 * t)
  obtain ⟨i1, ⟨hc1, v1, hv1, s1, hs1, he1⟩, -⟩ := hu c (d * t)
  obtain ⟨i2, ⟨hc2, v2, hv2, s2, hs2, he2⟩, -⟩ := hu c (d * d * t)
  have h01 : i0 ≠ i1 := by
    intro h
    rw [h] at he0
    obtain ⟨u, hu', hmem⟩ := exists_mul_mem_cusp_group_of_same_cusp_atEveryPrime hle hN0n hv0 hv1 hs0 hs1 he0 he1
    rw [mul_one] at hmem
    exact (hN0 u hu').1 hmem
  have h02 : i0 ≠ i2 := by
    intro h
    rw [h] at he0
    obtain ⟨u, hu', hmem⟩ := exists_mul_mem_cusp_group_of_same_cusp_atEveryPrime hle hN0n hv0 hv2 hs0 hs2 he0 he2
    rw [mul_one] at hmem
    exact (hN0 u hu').2 hmem
  have h12 : i1 ≠ i2 := by
    intro h
    rw [h] at he1
    obtain ⟨u, hu', hmem⟩ := exists_mul_mem_cusp_group_of_same_cusp_atEveryPrime hle hN0n hv1 hv2 hs1 hs2 he1 he2
    have e : (d * d)⁻¹ * d = d⁻¹ := by group
    rw [e] at hmem
    exact (hN0 u hu').1 hmem
  obtain ⟨y, hyd⟩ : ∃ y : Fin K → X.F, ∀ i, y i =
      (t' i * X.x (c' i) * (t' i)⁻¹) ^ N.relIndex (Cyc (t' i * X.x (c' i) * (t' i)⁻¹)) := ⟨_, fun i => rfl⟩
  obtain ⟨hcyc, -, hr⟩ := hy y hyd
  obtain ⟨r1, hr1⟩ : ∃ r : Fin K → ℤ_[p], ∀ i, r i = (if i = i0 then 1 else 0) - (if i = i1 then 1 else 0) :=
    ⟨_, fun i => rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : Fin K → ℤ_[p], ∀ i, r i = (if i = i2 then 1 else 0) - (if i = i1 then 1 else 0) :=
    ⟨_, fun i => rfl⟩
  obtain ⟨-, w1, hw1, hw1y⟩ := hr r1 (by simp only [hr1]; simp [Finset.sum_sub_distrib])
  obtain ⟨-, w2, hw2, hw2y⟩ := hr r2 (by simp only [hr2]; simp [Finset.sum_sub_distrib])
  obtain ⟨g1, hg1⟩ := R.exists_tower_form_atEveryPrime hg ho T hN hw1
  obtain ⟨g2, hg2⟩ := R.exists_tower_form_atEveryPrime hg ho T hN hw2
  obtain ⟨P0, hP0m, hP0c, hP0n⟩ := exists_conj_branch_place_atEveryPrime T.toPre0AtEveryPrime hd0 hm0 hI0 T.D.one_mem
  obtain ⟨ν0, hG0, hν0, hν0N, -, hν0c⟩ := R.exists_generator_at_branch_point_atEveryPrime hg hc T hN hP0n hP0m hP0c
  obtain ⟨P2, hP2m, hP2c, hP2n⟩ := exists_conj_branch_place_atEveryPrime T.toPre0AtEveryPrime hd0 hm0 hI0 (T.D.mul_mem hmd.1 hmd.1)
  obtain ⟨ν2, hG2, hν2, hν2N, -, hν2c⟩ := R.exists_generator_at_branch_point_atEveryPrime hg hc T hN hP2n hP2m hP2c
  have hq0 := hcyc i0
  rw [hc0] at hq0
  have hq2 := hcyc i2
  rw [hc2] at hq2
  obtain ⟨h0, h0ne, hval0⟩ := value_eq_mul_value_of_mem_cusp_group_atEveryPrime (A := A) hpow hN hv0 hs0 he0 hν0c hν0N hν0 hq0
  obtain ⟨h2, h2ne, hval2⟩ := value_eq_mul_value_of_mem_cusp_group_atEveryPrime (A := A) hpow hN hv2 hs2 he2 hν2c hν2N hν2 hq2
  have v10 : w1 ν0 = GaussFieldAbelConverse.zc p h0 := by rw [hval0 w1 hw1, hw1y i0, hr1]; simp [h01]
  have v20 : w2 ν0 = 0 := by rw [hval0 w2 hw2, hw2y i0, hr2]; simp [h01, h02]
  have v12 : w1 ν2 = 0 := by rw [hval2 w1 hw1, hw1y i2, hr1]; simp [h02.symm, h12.symm]
  have v22 : w2 ν2 = GaussFieldAbelConverse.zc p h2 := by rw [hval2 w2 hw2, hw2y i2, hr2]; simp [h12.symm]
  refine ⟨g1, ⟨w1, hw1, hg1⟩, g2, ⟨w2, hw2, hg2⟩, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a1 a2 hs
  obtain ⟨k1, k2⟩ := R.tower_form_smul_atEveryPrime hg ho T hN hw1 hg1 a1
  obtain ⟨k3, k4⟩ := R.tower_form_add_smul_atEveryPrime hg ho T hN k1 hw2 k2 hg2 a2
  have hzero : algebraMap (Qb p) T.KK a1 * g1 + algebraMap (Qb p) T.KK a2 * g2 = 0 := by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    exact hs
  rw [hzero] at k4
  have z0 := value_eq_zero_of_form_zero_atEveryPrime ho T hN k3 k4 hG0
  have z2 := value_eq_zero_of_form_zero_atEveryPrime ho T hN k3 k4 hG2
  simp only [v10, v20, v12, v22, mul_zero, add_zero, zero_add] at z0 z2
  have n0 := zc_ne_zero_of_ne_zero₂ h0ne
  have n2 := zc_ne_zero_of_ne_zero₂ h2ne
  constructor
  · simpa [n0] using z0
  · simpa [n2] using z2

end

end AbsoluteGrothendieck.SmoothCurveNoNode.IndependentForms
