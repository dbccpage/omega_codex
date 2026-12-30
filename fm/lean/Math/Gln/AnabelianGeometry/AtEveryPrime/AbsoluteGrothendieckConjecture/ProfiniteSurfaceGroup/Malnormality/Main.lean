import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP
variable (p : ℕ) [Fact p.Prime]

theorem malnormality_of_proL_quotient_atEveryPrime (hUp : Up_Cut) : CuspGroupsModuloProPKernelAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ n x U F1 _ _ _ _ _ _ q g1 n1 α1 β1 y cb tb hU hN hq hL hI hM
  obtain ⟨hP, hcl, -, u4, -⟩ := (hUp p F U hU).2 F1 q hq
  have hNn : (QuotientKernel q).Normal := ⟨fun m hm f => by
    have h1 : ∀ z : F, MulAut.conj f z ∈ U ↔ z ∈ U := fun z =>
      ⟨fun hz => by simpa [mul_assoc] using hN.conj_mem _ hz f⁻¹, fun hz => hN.conj_mem z hz f⟩
    obtain ⟨κ, -, hκ⟩ := u4 (MulAut.conj f) ((continuous_const.mul continuous_id).mul continuous_const) h1
    exact (mem_quotientKernel_iff_mulAut_mem _ κ h1 hκ m).1 hm⟩
  have hy : ∀ b : Fin n1, y b ≠ 1 := fun b => (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p hp hP hM b).1
  have hC : ∀ (c : Fin n) (f : F), ∃ v : U, (v : F) ∈ Cyc (f * x c * f⁻¹) ∧ q v ≠ 1 := fun c f => by
    obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    obtain ⟨v, hv⟩ := hq.2.1 (q ⟨u, hu⟩ * y b * (q ⟨u, hu⟩)⁻¹)
    have h1 := (map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v).1 (hv ▸ self_mem_procyclic _)
    obtain ⟨w, hw, m, hm, h⟩ := Subgroup.mem_sup_of_normal_right.1 h1
    have hmU := quotientKernel_le hm
    have hwU : w ∈ U := by
      rw [eq_mul_inv_of_mul_eq h]
      exact U.mul_mem v.2 (U.inv_mem hmU)
    refine ⟨⟨w, hwU⟩, hw, fun h0 => hy b ?_⟩
    rw [show v = ⟨w, hwU⟩ * ⟨m, hmU⟩ from Subtype.ext h.symm, map_mul, (coe_mem_quotientKernel_iff ⟨m, hmU⟩).1 hm, h0] at hv
    simpa using hv.symm
  refine ⟨⟨fun c hc => ?_, fun c c' f hf => ?_⟩, map_mem_procyclic_image_iff hU hq.1 hI, fun ψ κ _ h1 hK h2 => ?_⟩
  · obtain ⟨v, v1, v2⟩ := hC c 1
    rw [one_mul, inv_one, mul_one] at v1
    exact v2 ((coe_mem_quotientKernel_iff v).1 (procyclic_le_of_isClosed₄ hcl hc v1))
  · obtain ⟨v, v1, v2⟩ := hC c f
    have v3 : (v : F) ∈ Cyc (1 * x c' * 1⁻¹) ⊔ QuotientKernel q := by
      simpa [mul_assoc] using hf _ ((mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 v1)
    obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    obtain ⟨b', ⟨rfl, u', hu', z', hz', e1⟩, -⟩ := hL c' 1
    rw [e1] at v3
    obtain ⟨rfl, k⟩ := cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hP hM b b' _ _ _ v2 ((map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v).2 (Subgroup.mem_sup_left v1))
      ((map_mem_procyclic_conj_image_iff hU hq.1 hI b' ⟨u', hu'⟩ hz' v).2 v3)
    rw [← map_inv, ← map_mul, map_mem_procyclic_image_iff hU hq.1 hI, mem_procyclic_conj_sup_iff] at k
    refine ⟨rfl, ?_⟩
    have e2 : u * tb b * z = z'⁻¹ * ((tb b)⁻¹ * (u⁻¹ * u') * tb b)⁻¹ * z := by
      rw [show z'⁻¹ = u' * tb b from inv_eq_of_mul_eq_one_left e1.symm]
      group
    rw [e2]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_left hz')) (inv_mem k)) (Subgroup.mem_sup_left hz)
  · have hD : ∀ (c : Fin n), ∃ f : F, ∀ t v : F, v ∈ Cyc (t * x c * t⁻¹) ⊔ QuotientKernel q ↔
        ψ v ∈ Cyc ((ψ t * f) * x c * (ψ t * f)⁻¹) ⊔ QuotientKernel q := fun c => by
      obtain ⟨f, hf⟩ := hK c
      refine ⟨f, fun t v => mem_sup_iff_mulAut_mem_sup ψ _ _ _ (fun z => ?_) (mem_quotientKernel_iff_mulAut_mem ψ κ h1 h2) v⟩
      rw [mem_cyc_conj_iff_conj_mem_cyc, hf, mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc]
      simp [mul_assoc]
    constructor
    · intro b
      obtain ⟨f, hf⟩ := hD (cb b)
      obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b) (ψ (tb b) * f)
      refine ⟨b', q ⟨u, hu⟩, fun w => ?_⟩
      obtain ⟨v, rfl⟩ := hq.2.1 w
      rw [← e0] at hz
      rw [map_mem_procyclic_image_iff hU hq.1 hI, hf, ← h2 v ⟨_, (h1 v).2 v.2⟩ rfl, map_mem_procyclic_conj_image_iff hU hq.1 hI b' ⟨u, hu⟩ hz, e1, e0]
    · intro b'
      obtain ⟨f, hf⟩ := hD (cb b')
      obtain ⟨b, ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b') (ψ.symm (tb b' * f⁻¹))
      refine ⟨b, (κ (q ⟨u, hu⟩))⁻¹, fun w => ?_⟩
      obtain ⟨v, hv⟩ := hq.2.1 (q ⟨u, hu⟩ * w * (q ⟨u, hu⟩)⁻¹)
      rw [← e0] at hz
      have k1 := map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v
      have k2 := hf (ψ.symm (tb b' * f⁻¹)) v
      have k3 := map_mem_procyclic_image_iff hU hq.1 hI b' ⟨_, (h1 v).2 v.2⟩
      rw [h2 v ⟨_, (h1 v).2 v.2⟩ rfl, hv] at k3
      rw [MulEquiv.apply_symm_apply, inv_mul_cancel_right, e1] at k2
      rw [hv, mem_cyc_conj_iff_conj_mem_cyc, e0] at k1
      rw [mem_cyc_conj_iff_conj_mem_cyc, inv_inv, ← map_inv, ← map_mul, ← map_mul, k3, ← k2, ← k1]
      simp [mul_assoc]

end

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
