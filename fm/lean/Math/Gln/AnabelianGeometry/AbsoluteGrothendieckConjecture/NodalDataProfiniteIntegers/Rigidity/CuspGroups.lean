import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.ProfiniteGroupLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.PrescribedCuspOrders

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hyperbolic_cusp_groups : Cusp_Cut p := by
  intro hp F _ _ _ _ _ _ g n α β z hz h3
  refine ⟨fun c u u' w h h' => profiniteInt_eq_of_residue_modEq fun m => ?_, fun c c' d m hm hd => ?_⟩
  · obtain ⟨Q, _, _, a, a', ξ, hr, ho⟩ := ProfiniteNodalTheorem.VertexGroupPresentation₂.prescribedCuspOrders_statement g n m m.pos c.pos h3
    obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hz.2 Q a a' ξ hr
    have h0 : t (z c) ^ (m : ℕ) = 1 := by rw [t2, ← ho c, pow_orderOf_eq_one]
    have := (map_profinitePow_eq_pow_residue t t1 h m h0).symm.trans (map_profinitePow_eq_pow_residue t t1 h' m h0)
    rwa [t2, pow_eq_pow_iff_modEq, ho c] at this
  refine and_mem_of_forall_memSubgroupProduct (Subgroup.isClosed_topologicalClosure _) fun U hN hU => ?_
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, ⟨n1, cb, tb0, hL0⟩, hT⟩ := ProfiniteSurfaceGroupLocal.openSubgroupProPQuotientType_holds p F g n α β z U c.pos h3 hz hU
  obtain ⟨hP, g1, α1, β1, y, u0, hL, hI, hM, -⟩ := hT F1 q n1 cb tb0 hq hL0
  generalize (fun b : Fin n1 => (u0 b : F) * tb0 b) = tb at hL hI
  have hA := (ProfiniteSurfaceGroupLocal.malnormality_holds p hp F n z U F1 q g1 n1 α1 β1 y cb tb hU hN hq hL hI hM).2.1
  obtain ⟨b, ⟨rfl, u1, hu1, z1, hz1, e1⟩, -⟩ := hL c 1
  obtain ⟨b', ⟨rfl, u2, hu2, z2, hz2, e2⟩, -⟩ := hL c' d
  let a : U := ⟨_, ProfiniteSurfaceGroupLocal.Malnormality.cu_mem_of_isOpen hU (tb b) (z (cb b))⟩
  have ha : q a = y b := hI b a rfl
  let a1 : U := ⟨u1, hu1⟩
  let a2 : U := ⟨u2, hu2⟩
  have k1 := conj_cusp_element_pow_mem (U := U) hz1 e1 hd
  have k2 : q (a2⁻¹ * (a1 * a ^ m * a1⁻¹) * a2) ∈ Cyc (y b') := by
    refine (hA b' _).2 (Subgroup.mem_sup_left ((CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_))
    have := mul_mem (mul_mem hz2 k1) (inv_mem hz2)
    convert this using 1
    rw [e2]
    simp only [a, a1, a2, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
    group
  simp only [map_mul, map_inv, map_pow, ha] at k2
  have hy : y b ^ m ≠ 1 := pow_ne_one_of_proP_markSys hP hM (grp_cusp_max p hp hP hM b).1 hm
  obtain ⟨rfl, -⟩ := CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM b b' (q a1) (q a2) (q a1 * y b ^ m * (q a1)⁻¹)
    (by simpa using hy) (by rw [← conj_pow]; exact pow_mem (grp_self _) m) ((CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 k2)
  refine ⟨rfl, u2 * u1⁻¹, mul_mem hu2 (inv_mem hu1), z1⁻¹ * z2, mul_mem (inv_mem hz1) hz2, ?_⟩
  rw [e2, show z1⁻¹ = u1 * tb b from inv_eq_of_mul_eq_one_left e1.symm]
  group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
