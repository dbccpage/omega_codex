import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.ProPTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LocalTheoremMarkedExtensions

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section

theorem localTheoremConverse_of_prime_atEveryPrime (p : ℕ) [Fact p.Prime] : LocalTheoremConverseAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x KK _ _ ac hΓ hπ hs h1 h3 hP hMk hAT
  suffices H : ∀ U : Subgroup π.ker, IsOpenNormalInExtension p π U → QuotientIsMarkedExtension p π x U by
    refine ⟨H, fun N hN => ?_⟩
    obtain ⟨U, u1, u2⟩ := exists_normal_le_of_isOpen N hN
    obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, g1, n1, α1, β1, y, cb, tb, a1, a2, a3, -, -, a6, a7⟩ := H U u2
    exact ⟨U, u1, u2, EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, n1, y,
      cb, tb, a1, a2, a3, a6, a7⟩
  intro U hN
  have := TowerChain.as_cpt p hπ
  have hK := malnormality_statement_closed p Γ E π n x hπ hMk
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hN.1).isCompact
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, ⟨n1, cb, tb0, hL0⟩, hT⟩ := openSubgroupProPQuotientType_holds p π.ker g n α β x U h1 h3 hP hN.1
  obtain ⟨hpro, g1, α1, β1, y, u, hL, hI, hM, hnum⟩ := hT F1 q n1 cb tb0 hq hL0
  generalize (fun b : Fin n1 => (u b : π.ker) * tb0 b) = tb at hL hI
  obtain ⟨-, hcl, -, u4, -⟩ := (largest_proL_quotient_holds p π.ker U hN.1).2 F1 q hq
  have hn : ∀ (e : E), ∀ f ∈ QuotientKernel q, MulAut.conjNormal e f ∈ QuotientKernel q := fun e f hf => by
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conjNormal e) (TowerChain.as_cont p π _) (TowerChain.as_iff p hN _)
    exact (mem_quotientKernel_iff_mulAut_mem _ κ (TowerChain.as_iff p hN _) hκ f).1 hf
  let v : Fin n1 → U := fun b => ⟨_, cu_mem_of_isOpen hN.1 (tb b) (x (cb b))⟩
  have hv : ∀ b : Fin n1, q (v b) = y b := fun b => hI b _ rfl
  obtain ⟨EU, ho, hm, hE⟩ := exists_open_subgroup_extension_cyc_conj_inj hN hq.1 y v fun b b' t ht => by
    rw [hv] at ht
    exact (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hpro hM b' b t 1 _ (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p hp hpro hM b).1 ht (by simpa using self_mem_procyclic _)).1
  obtain ⟨Γ1, E1, _, _, _, _, _, _, π1, Q, q1, hQ, hk⟩ := exists_quotient_extension_of_openSubgroup hΓ hπ hs hq hcl hn ho hm
  have hQ' := hQ
  obtain ⟨-, -, q3, q4, q5, -, q7, -, -, q10⟩ := hQ'
  have := TowerChain.as_cpt p q4
  have hker : ∀ w : U, q1 w = 1 ↔ q w = 1 := fun w => (q10.2.2 w).trans (hq.2.2 w).symm
  obtain ⟨φ, c1, c2, hφ⟩ := exists_continuous_mulEquiv_of_ker_eq q1 q q10.1 hq.1 q10.2.1 hq.2.1 hker
  have hM1 := markedSystem_map_symm p φ c1 c2 hM
  have hI1 : Img x q1 cb tb fun b : Fin n1 => φ.symm (y b) := fun b w hw => by
    show q1 w = φ.symm (y b)
    rw [← hI b w hw, ← hφ, φ.symm_apply_apply]
  have hNq : QuotientKernel q1 = QuotientKernel q := congrArg (Subgroup.map U.subtype) (Subgroup.ext hker : q1.ker = q.ker)
  obtain ⟨m1, -, m3⟩ := malnormality_holds_atEveryPrime p hp π.ker n x U π1.ker q1 g1 n1 _ _ _ cb tb hN.1 (TowerChain.as_normal p hN) q10 hL hI1 hM1
  rw [hNq] at m1
  obtain ⟨L, _, _, al, -, hA, -⟩ := larger_normal_subgroup_fixedField_holds p Γ E π g n x ⊥ (QuotientKernel q) KK ac hπ hAT bot_le hcl hn
  obtain ⟨af, g2, s1, s2, s3⟩ := openSubgroup_riemannHurwitz_holds (Qb p) π.ker g n x (QuotientKernel q) U π1.ker q1 n1 _ cb tb L _ hA.2.2 m1 hN.1 q10.1
    q10.2.1 hNq hL hI1
  obtain rfl : g2 = g1 := by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * g + n = r + 2 := ⟨2 * g + n - 2, by omega⟩
    have e1 : 2 * (g : ℤ) - 2 + n = r := by omega
    rw [hr, Nat.add_sub_cancel] at hnum
    rw [e1, ← Nat.cast_mul] at s3
    omega
  obtain ⟨a1, hA1⟩ := exists_quotient_action_on_tower hQ hk hA s1 s2
  have hK1 : ∀ e : E1, PreservesCuspClasses₂ (fun b : Fin n1 => φ.symm (y b)) (MulAut.conjNormal e) := fun e b => by
    obtain ⟨e, rfl⟩ := q7 e
    obtain ⟨b', t, ht⟩ := (m3 (MulAut.conjNormal (e : E)) (MulAut.conjNormal (Q e)) (TowerChain.as_cont p π _)
      (TowerChain.as_iff p hN _) (hK e) (quotient_map_conjNormal hQ e)).1 b
    obtain rfl : b' = b := by
      refine hE e e.2 b b' (φ t) ?_
      have h := (mulEquiv_mem_procyclic_iff φ c1 _ _).2 ((ht _).1 (self_mem_procyclic _))
      rw [← hI1 b (v b) rfl, ← quotient_map_conjNormal hQ e (v b) ⟨_, hN.2 e _ (v b).2⟩ rfl, hφ] at h
      simpa using h
    exact ⟨t, ht⟩
  have hC := proP_tower_is_curve_tower_atEveryPrime p hp Γ1 E1 π1 g2 n1 _ _ _ L a1 q3 q4 q5 ((largest_proL_quotient_holds p π.ker U hN.1).2 π1.ker q1 q10).1 hM1 hK1 hA1
  obtain ⟨-, -, k1, k2, k3⟩ := AbsoluteGrothendieck.LocalTheoremMarkedExtensions.le_conv_atEveryPrime p hp Γ1 E1 π1 g2 n1 _ q3 q4 q5 hM.1 hM.2.1 hC
  exact ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q1, g2, n1, _, _, _,
    cb, tb, hQ, hL, hI1, hM1, k1, k2, k3⟩

end

end AbsoluteGrothendieck.PuncturedLineGroup.Cv
