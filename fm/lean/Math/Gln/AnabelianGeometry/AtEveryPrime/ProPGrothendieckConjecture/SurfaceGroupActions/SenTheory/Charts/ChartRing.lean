import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.ChartRing
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}

theorem exists_monic_with_conjugate_roots_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (hp : 2 ≤ p) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} (hS : t ∈ S) (y : X.Ω) :
    ∃ q : X.Ω[X], q.Monic ∧ y ∈ q.roots ∧ (∀ i, q.coeff i ∈ adjoin ℚ_[p] S) ∧ ∀ z ∈ q.roots, ∃ s ∈ X.PointwiseFixingSubgroup S, s y = z := by
  have m : t ∈ adjoin ℚ_[p] S := subset_adjoin _ _ hS
  have := isAlgebraic_intermediateField_of_mem_atEveryPrime ev hp ht m
  have i : IsIntegral (adjoin ℚ_[p] S) y := Algebra.IsIntegral.isIntegral y
  have k := (minpoly.monic i).map (algebraMap _ X.Ω)
  refine ⟨_, k, ?_, fun i => ?_, fun z hz => ?_⟩
  · rw [mem_roots k.ne_zero, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _
  · rw [coeff_map]; exact Subtype.property _
  · rw [mem_roots k.ne_zero, IsRoot, eval_map_algebraMap] at hz
    rw [← Fx_adjoin_eq]; exact exists_mem_Fx_apply_eq_of_aeval_minpoly_atEveryPrime ev hp ht m hz

theorem rr_of_ev_cy_ku_lp_gm_rra_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CyclotomicTowerNormsAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime → RRaAtEveryPrime → ChartRingPropertiesAtEveryPrime := by
  intro ev _ _ _ _ ra p _ X hp c
  have hR : ∀ f, f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯.toSubalgebra.toSubring ⊓ rr0_B c ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1 := fun f => Iff.rfl
  have mi := exists_monic_with_conjugate_roots_atEveryPrime ev hp c.tr (S := {X.c (X.ζ c.a), c.τ 0}) (by simp)
  have hG : X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0} ≤ c.G := Fx_le_Fx_of_subset (by simp)
  refine ⟨_, hR, (ra p X hp c _ hR).1, fun y => ⟨rr0_bd inf_le_right, fun h => ?_⟩, (ra p X hp c _ hR).2, fun W hW y hy => ?_⟩
  · obtain ⟨q, m, q1, q2, q3⟩ := mi y
    refine rr0_int _ m (fun i => (hR _).2 ⟨q2 i, rr0_coeff (rr0_B c) m (fun z hz => ?_) i⟩) (isRoot_of_mem_roots q1)
    obtain ⟨s, hs, rfl⟩ := q3 z hz
    exact Bd_apply_of_mem_G (hG hs) h
  obtain ⟨q, m, q1, q2, q3⟩ := mi y
  have qW : ∀ i, q.coeff i ∈ W := rr0_coeff W.toSubring m fun z hz => by
    obtain ⟨s, hs, rfl⟩ := q3 z hz
    exact hy s hs
  choose r r1 r2 r3 using fun i => rr0_den hW (q2 i) (qW i)
  obtain ⟨u, hu⟩ : ∃ u, u = ∏ i ∈ Finset.range q.natDegree, r i := ⟨_, rfl⟩
  have u1 : u ∈ rr0_B c := hu ▸ prod_mem fun i _ => r1 i
  have u2 : u * y ∈ rr0_B c := by
    refine rr0_bd le_rfl (rr0_int _ ((monic_scaleRoots_iff u).2 m) (fun i => ?_) (by rw [scaleRoots_eval_mul, (isRoot_of_mem_roots q1).eq_zero, mul_zero]))
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with l | rfl | l
    · obtain ⟨n, e⟩ : ∃ n, q.natDegree - i = n + 1 := ⟨q.natDegree - i - 1, by omega⟩
      have : q.coeff i * u ∈ rr0_B c := by
        rw [hu, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 l), ← mul_assoc, mul_comm _ (r i)]
        exact mul_mem (r2 i) (prod_mem fun i _ => r1 i)
      rw [e, pow_succ', ← mul_assoc]
      exact mul_mem this (pow_mem u1 n)
    · rw [m.coeff_natDegree, one_mul]; exact pow_mem u1 _
    · rw [coeff_eq_zero_of_natDegree_lt l, zero_mul]; exact zero_mem _
  have u3 : ∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, W.valuation (s u) = 1 := fun s hs => by
    rw [hu, map_prod, map_prod]; exact Finset.prod_eq_one fun i _ => r3 i s hs
  obtain ⟨g, n, g1, g2, g3⟩ := mi u
  have gB : ∀ z ∈ g.roots, z ∈ rr0_B c := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := g3 z hz
    exact Bd_apply_of_mem_G (hG hs) u1
  have e := (IsAlgClosed.splits g).coeff_zero_eq_prod_roots_of_monic n
  refine ⟨g.coeff 0, ⟨g2 0, rr0_coeff _ n gB 0⟩, ?_, ?_⟩
  · rw [e, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := g3 z hz
    exact u3 s hs
  · obtain ⟨o, ho⟩ := Multiset.exists_cons_of_mem g1
    change _ ∈ rr0_B c
    rw [e, ho, Multiset.prod_cons, mul_comm u, mul_assoc, mul_assoc]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (mul_mem (multiset_prod_mem _ fun z hz => gB z (ho ▸ Multiset.mem_cons_of_mem hz)) u2)

end ProPGrothendieck.SenTheoryCharts
