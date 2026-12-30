import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.Levels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.PrescribedDifferences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Generators.FreeGroupGenerators

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B B1 : BaseAtEveryPrime p} {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {V : Subgroup c.F} {q : c1.F →* B.F}

theorem proj_relatorPrefix_eq_atEveryPrime (α β : Fin c1.g → V) (h : ∀ r, c.pr (gn α β r) = q (gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r)) (i : ℕ) :
    c.pr (pf α β i) = q (pf (taAtEveryPrime c1) (tbAtEveryPrime c1) i) := by
  have ha : ∀ i, c.pr (α i) = q (taAtEveryPrime c1 i) := fun i => h (i, false)
  have hb : ∀ i, c.pr (β i) = q (tbAtEveryPrime c1 i) := fun i => h (i, true)
  simp only [pf, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def, cm, map_mul, map_inv, ha, hb]

theorem exists_bounded_primitive_along_generators_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (hc : c1.n = 1) (α β : Fin c1.g → V)
    (h : ∀ r, c.pr (gn α β r) = q (gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r)) (m : Fin c1.g × Bool → c.F → ℂ_[p])
    (hm : ∀ r, ContinuousOn (m r) V) (hk : ∀ r, ∀ w ∈ V, ∀ n ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), m r (w * n) = m r w)
    (hf : ∀ w ∈ V, foxRelatorSum₂ α β m w = 0) :
    ∃ f : c.F → ℂ_[p], Continuous f ∧ f 1 = 0 ∧ FactorsThroughCuspQuotient f ∧ (∀ r, ∀ w ∈ V, f (w * gn α β r) - f w = m r w) ∧
      (∀ y : c.F, ∃ v0 ∈ V, ∀ v ∈ V, f (v * y) = f (v * v0)) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ r, ∀ w ∈ V, ‖m r w‖ ≤ C) → ∀ y : c.F, ‖f y‖ ≤ C := by
  have := compactSpace_of_isOpen_subgroup d.opn.2.1
  have hπ : Continuous fun v : V => c.pr v := c.pr_cont.comp continuous_subtype_val
  have ha : ∀ i, c.pr (α i) = q (taAtEveryPrime c1 i) := fun i => h (i, false)
  have hb : ∀ i, c.pr (β i) = q (tbAtEveryPrime c1 i) := fun i => h (i, true)
  have hgV : ∀ r, gn α β r ∈ V := by
    rintro ⟨i, _ | _⟩
    exacts [(α i).2, (β i).2]
  choose m1 a1 a2 using fun r => exists_continuous_transport_of_fibre_const (fun v : V => c.pr v) q hπ d.cont d.rgt (fun v : V => m r v)
    (hm r).domRestrict fun x z e => by
      have := hk r z z.2 ((z : c.F)⁻¹ * x) ((c.pr_ker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel]))
      rwa [mul_inv_cancel_left] at this
  have a3 : ∀ r, ∀ x ∈ V, ∀ y, c.pr x = q y → m1 r y = m r x := fun r x hx y e => (a2 r ⟨x, hx⟩ y e).symm
  obtain ⟨f1, b1, b2, b3, b4⟩ := exists_kil_primitive_of_fox_eq_zero_atEveryPrime hc m1 a1 (fun r y n hn => by
    obtain ⟨v, hv⟩ := d.rgt y
    rw [a3 r v v.2 y hv, a3 r v v.2 (y * n) (by rw [map_mul, (d.ker n).2 hn, mul_one, hv])]) fun y => by
    obtain ⟨v, hv⟩ := d.rgt y
    rw [← hf v v.2, foxRelatorSum₂, foxRelatorSum₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k := V.mul_mem v.2 (relatorPrefix_mem_subgroup α β i)
    rw [a3 _ _ k _ (by rw [map_mul, map_mul, hv, proj_relatorPrefix_eq_atEveryPrime α β h]),
      a3 _ _ (V.mul_mem k (α i).2) _ (by simp only [map_mul, hv, proj_relatorPrefix_eq_atEveryPrime α β h, ha]),
      a3 _ _ (V.mul_mem (V.mul_mem (V.mul_mem k (α i).2) (β i).2) (V.inv_mem (α i).2)) _
        (by simp only [map_mul, map_inv, hv, proj_relatorPrefix_eq_atEveryPrime α β h, ha, hb]),
      a3 _ (v * pf α β i * cm (α i : c.F) (β i)) (V.mul_mem k (α i * β i * (α i)⁻¹ * (β i)⁻¹).2) _
        (by simp only [cm, map_mul, map_inv, hv, proj_relatorPrefix_eq_atEveryPrime α β h, ha, hb])]
  obtain ⟨g, e1, e2⟩ := exists_continuous_transport_of_fibre_const q (fun v : V => c.pr v) d.cont hπ d.lft f1 b1 fun x z e => by
    have := b3 z (z⁻¹ * x) ((d.ker _).1 (by rw [map_mul, map_inv, e, inv_mul_cancel]))
    rwa [mul_inv_cancel_left] at this
  obtain ⟨f, g1, g2, g3, g4⟩ := exists_continuous_extension_over_cosets d.opn g e1 fun v n hn => by
    obtain ⟨y, hy⟩ := d.lft v
    rw [← e2 y v hy, ← e2 y (v * n) (by rw [Subgroup.coe_mul, map_mul, (c.pr_ker n).2 hn, mul_one, hy])]
  refine ⟨f, g1, ?_, g2, fun r w hw => ?_, fun y => ?_, fun C hC hb y => ?_⟩
  · exact (g3 1).trans ((e2 1 1 (by simp)).symm.trans b2)
  · obtain ⟨y, hy⟩ := d.lft ⟨w, hw⟩
    rw [show f (w * gn α β r) = _ from g3 (⟨w, hw⟩ * ⟨_, hgV r⟩), show f w = _ from g3 ⟨w, hw⟩, ← e2 y _ hy,
      ← e2 (y * gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r) _ (by rw [Subgroup.coe_mul, map_mul, map_mul, hy, h]), b4,
      a3 r w hw y hy.symm, add_sub_cancel_left]
  · obtain ⟨v0, h0⟩ := g4 y
    exact ⟨v0, v0.2, fun v hv => (h0 ⟨v, hv⟩).trans (g3 (⟨v, hv⟩ * v0)).symm⟩
  · obtain ⟨v0, h0⟩ := g4 y
    obtain ⟨z, hz⟩ := d.lft (1 * v0)
    have h1 := h0 1
    rw [OneMemClass.coe_one, one_mul] at h1
    rw [h1, ← e2 z _ hz]
    have hb1 : ∀ r w, ‖f1 (w * gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r) - f1 w‖ ≤ C := fun r w => by
      obtain ⟨v, hv⟩ := d.rgt w
      rw [b4, add_sub_cancel_left, a3 r v v.2 w hv]
      exact hb r v v.2
    exact norm_le_of_generator_differences_le_atEveryPrime hc f1 b1 b2 C hC (fun i w => ⟨hb1 (i, false) w, hb1 (i, true) w⟩) z
variable (p)

theorem generatorsExist_holds_atEveryPrime : GenericOrGeneratorStatementAtEveryPrime p := by
  intro B c V hV
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT⟩ := SenOperatorExistence.ext_main_atEveryPrime p c.hyp.1.1 c.F (ac p c.ρ)
    obtain ⟨B1, c1, T1, q, d, m⟩ := exists_freeGroup_model_over_open_subgroup_atEveryPrime c T hT V hV
    choose t ht using m.rgt
    have h : ∀ r, c.pr (gn (fun i => t (taAtEveryPrime c1 i)) (fun i => t (tbAtEveryPrime c1 i)) r) = q (gn (taAtEveryPrime c1) (tbAtEveryPrime c1) r) := by
      rintro ⟨i, _ | _⟩
      exacts [ht _, ht _]
    refine ⟨c1.g, _, _, ⟨srf_of_mv_atEveryPrime hT hV m t ht, (c.pr_ker _).1 ?_, fun C hC h1 hg hN v hv => ?_,
      vanishes_on_abelianisationKernel_of_commutators_atEveryPrime d m.one.1 _ _ h, exists_bounded_primitive_along_generators_atEveryPrime d m.one.1 _ _ h⟩, m.idx⟩
    · let i0 : Fin c1.n := ⟨0, by rw [m.one.1]; exact Nat.one_pos⟩
      rw [proj_relatorPrefix_eq_atEveryPrime _ _ h, eq_inv_of_mul_eq_one_left (relatorPrefix_mul_cusp_eq_one_atEveryPrime m.one.1 i0), map_inv, (d.ker _).2 (cusp_mem_cuspNormalSubgroup_atEveryPrime i0), inv_one]
    · obtain ⟨y, hy⟩ := d.lft ⟨v, hv⟩
      obtain ⟨w, hw, e⟩ := mem_of_isClosed_of_mul_generator_mem_atEveryPrime m.one.1 (q ⁻¹' (c.pr '' C)) ((hC.isCompact.image c.pr_cont).isClosed.preimage d.cont)
        ⟨1, h1, by simp⟩ (fun u ⟨w, hw, e⟩ r => ⟨_, hg w hw r, by rw [map_mul, map_mul, e, h]⟩) y
      have := hN w hw (w⁻¹ * v) ((c.pr_ker _).1 (by rw [map_mul, map_inv, e, hy, inv_mul_cancel]))
      rwa [mul_inv_cancel_left] at this
  · obtain ⟨V', h1, h2, h3⟩ := (levelsExist_surfaceGroup_atEveryPrime p B c).2 V hV 8
    exact ⟨V', ⟨h1, h3⟩, h2⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
