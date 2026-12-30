import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroupPassage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroupOverImage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroups

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B B1 : BaseAtEveryPrime p} {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {V : Subgroup c.F} {q : c1.F →* B.F}

theorem mv_pol_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (j : ℕ) : ∀ f ∈ Pol p V j, FactorsThroughCuspQuotient f → ∃ f1 ∈ Pol p (⊤ : Subgroup c1.F) j,
    FactorsThroughCuspQuotient f1 ∧ ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → f v = f1 y := by
  intro f hf hk
  have := compactSpace_of_isOpen_subgroup d.opn.2.1
  obtain ⟨f1, h1, h2, h3, h4⟩ := exists_polynomial_transport_of_same_image (c.pr.comp V.subtype) q (c.pr_cont.comp continuous_subtype_val) d.cont
    d.rgt (fun v : V => f v) (hf.1.comp continuous_subtype_val) j (fun l hl y => by
      rw [← PolynomialFunctionDifferences.poly_dif_congr V l (fun z => f (z * y)) (fun z : V => f ((z * y : V) : c.F)) fun w => rfl]
      exact hf.2 _ (fun v hv => by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv; exact w.2) (by simpa using hl) y)
    fun y u hu => hk y u ((c.pr_ker u).1 hu)
  exact ⟨f1, ⟨h1, fun l _ hl y => h2 l hl y⟩, fun y u hu => h3 y u ((d.ker u).2 hu), fun v y e => h4 v y e⟩

theorem mv_pol2_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (j : ℕ) : ∀ f1 ∈ Pol p (⊤ : Subgroup c1.F) j, FactorsThroughCuspQuotient f1 → ∃ f ∈ Pol p V j,
    FactorsThroughCuspQuotient f ∧ (∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → f v = f1 y) ∧ ∀ z : c.F, z ∉ V → f z = 0 := by
  intro f1 hf hk
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_polynomial_transport_of_same_image q (c.pr.comp V.subtype) d.cont (c.pr_cont.comp continuous_subtype_val)
    d.lft f1 hf.1 j (fun l hl y => hf.2 l (fun _ _ => trivial) hl y) fun y u hu => hk y u ((d.ker u).1 hu)
  obtain ⟨f, e1, e2, e3⟩ := exists_continuous_extension_by_zero d.opn.2.1 g h1
  refine ⟨f, ⟨e1, fun l hl hlen y => ?_⟩, fun y r hr => ?_, fun v y e => (e2 v).trans (h4 y v e.symm).symm, e3⟩
  · obtain ⟨l', rfl⟩ := PolynomialFunctionDifferences.poly_lift V l hl
    by_cases hy : y ∈ V
    · rw [PolynomialFunctionDifferences.poly_dif_congr V l' _ (fun z => g (z * ⟨y, hy⟩)) fun w => e2 (w * ⟨y, hy⟩)]
      exact h2 l' (by simpa using hlen) _
    · rw [PolynomialFunctionDifferences.poly_dif_congr V l' _ (fun _ => 0) fun w =>
        e3 ((w : c.F) * y) fun h => hy ((V.mul_mem_cancel_left w.2).1 h)]
      exact PolynomialFunctionDifferences.poly_dif_zero l'
  · by_cases hy : y ∈ V
    · exact (e2 (⟨y, hy⟩ * ⟨r, d.opn.2.2 hr⟩)).trans ((h3 _ _ ((c.pr_ker r).2 hr)).trans (e2 ⟨y, hy⟩).symm)
    · rw [e3 y hy, e3 _ fun h => hy ((V.mul_mem_cancel_right (d.opn.2.2 hr)).1 h)]

theorem mv_homZ_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (hc : c1.n = 1) (l1 : c1.F → ℤ_[p]) (hl : IsHom p ⊤ l1) :
    ∃ l : c.F → ℤ_[p], IsHom p V l ∧ KillsInterCuspSubgroup V (fun v : V => l v) ∧
      ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → l v = l1 y := by
  have hc1 : Continuous l1 := continuousOn_univ.1 (by simpa using hl.1)
  have ha : ∀ u v : c1.F, l1 (u * v) = l1 u + l1 v := fun u v => hl.2 u trivial v trivial
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_additive_transport_of_same_image q (c.pr.comp V.subtype) d.cont (c.pr_cont.comp continuous_subtype_val)
    d.lft l1 hc1 ha fun u hu => additive_eq_zero_of_pr_eq_one_atEveryPrime c1 hc l1 hc1 ha u ((c1.pr_ker u).2 ((d.ker u).1 hu))
  obtain ⟨f, e1, e2, -⟩ := exists_continuous_extension_by_zero d.opn.2.1 g h1
  refine ⟨f, ⟨e1.continuousOn, fun x hx y hy => ?_⟩, fun r hr => (e2 r).trans (h3 r ((c.pr_ker r).2 hr)),
    fun v y e => (e2 v).trans (h4 y v e.symm).symm⟩
  exact (e2 (⟨x, hx⟩ * ⟨y, hy⟩)).trans (by rw [h2, ← e2, ← e2])

theorem mv_gen_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) (hc : c1.n = 1) (α β : Fin c1.g → V)
    (h : ∀ i, c.pr (α i) = q (c1.α i) ∧ c.pr (β i) = q (c1.β i)) (W : Subgroup c.F) (hW : IsClosed (W : Set c.F))
    (hN : (ClosedNormalSubgroupData.N : Subgroup c.F) ≤ W) (hm : ∀ i, (α i : c.F) ∈ W ∧ (β i : c.F) ∈ W) : V ≤ W := by
  intro v hv
  obtain ⟨y, hy⟩ := d.lft ⟨v, hv⟩
  obtain ⟨w, hw, e⟩ : y ∈ (W.map c.pr).comap q := mem_of_isClosed_of_mul_generators_atEveryPrime hc ((W.map c.pr).comap q)
    ((hW.isCompact.image c.pr_cont).isClosed.preimage d.cont) (Subgroup.one_mem _)
    (fun u hu i => ⟨Subgroup.mul_mem _ hu ⟨_, (hm i).1, (h i).1⟩, Subgroup.mul_mem _ hu ⟨_, (hm i).2, (h i).2⟩⟩) y
  have := hN ((c.pr_ker (w⁻¹ * v)).1 (by rw [map_mul, map_inv, e, hy, inv_mul_cancel]))
  exact (W.mul_mem_cancel_left (W.inv_mem hw)).1 this

theorem mv_nat_atEveryPrime (d : freeGroupOverImageDataAtEveryPrime c c1 V q) {T : Module.End ℂ_[p] (c.F → ℂ_[p])} {T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])}
    (hT : IsSen p (ac p c.ρ) T) (hT1 : IsSen p (ac p c1.ρ) T1) (j : ℕ) :
    ∀ f ∈ Pol p V j, ∀ f1 ∈ Pol p (⊤ : Subgroup c1.F) j,
      (∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → f v = f1 y) →
      ∀ (v : V) (y : (⊤ : Subgroup c1.F)), c.pr v = q y → T f v = T1 f1 y := by
  classical
  intro f hf f1 hf1 h v y e
  have hp := c.hyp.1.1
  let X := {z : c.F × c1.F // c.pr z.1 = q z.2}
  let a : padicInertiaSubgroup p → X → X := fun σ z => if hσ : σ ∈ B1.H0 then
    ⟨(c.ρ ⟨σ, d.le hσ⟩ z.1.1, c1.ρ ⟨σ, hσ⟩ z.1.2), by rw [c.pr_eq, d.eq, z.2]⟩ else z
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main_atEveryPrime p hp X a
  have n1 := FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p hp _ X _ a T T' (fun z => z.1.1) B1.H0 B1.hyp.1.2.1 (fun σ hσ z => by
    simp only [a, ac, dif_pos hσ, dif_pos (d.le hσ)]) hT hT' f
    ((U.poly_difference_finite_dim_atEveryPrime p _ _ _ (DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) T hT V d.opn.1 d.opn.2.1 j).1 f hf).1
  have n2 := FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p hp _ X _ a T1 T' (fun z => z.1.2) B1.H0 B1.hyp.1.2.1 (fun σ hσ z => by
    simp only [a, ac, dif_pos hσ]) hT1 hT' f1
    ((U.poly_difference_finite_dim_atEveryPrime p _ _ _ (DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B1 c1) T1 hT1 ⊤ inferInstance (by simp) j).1 f1 hf1).1
  have e0 : (f ∘ fun z : X => z.1.1) = f1 ∘ fun z : X => z.1.2 := funext fun z => by
    obtain ⟨w, hw⟩ := d.rgt z.1.2
    have hz : z.1.1 ∈ V := by
      have := d.opn.2.2 ((c.pr_ker ((w : c.F)⁻¹ * z.1.1)).1 (by rw [map_mul, map_inv, hw, z.2, inv_mul_cancel]))
      exact (V.mul_mem_cancel_left (V.inv_mem w.2)).1 this
    exact h ⟨_, hz⟩ ⟨_, trivial⟩ z.2
  exact congrFun (n1.2.symm.trans (e0 ▸ n2.2)) ⟨(v, y), e⟩
variable (p)

theorem autMapsStabilisers_surfaceGroup_atEveryPrime : TransportStatementAtEveryPrime p := by
  intro B c T hT V hV
  obtain ⟨B1, j, h10, hj, hinj, hr, heq, hidx, hU⟩ := exists_base_of_open_subgroup_atEveryPrime p B (V.map c.pr) (DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hV.2.1)
  obtain ⟨c1, hc1, hg⟩ := exists_cap_one_cusp_genus_eq_atEveryPrime p B1
  obtain ⟨T1, hT1⟩ := SenOperatorExistence.ext_main_atEveryPrime p c.hyp.1.1 c1.F (ac p c1.ρ)
  have d : freeGroupOverImageDataAtEveryPrime c c1 V (j.comp c1.pr) :=
    { opn := hV
      cont := hj.comp c1.pr_cont
      ker := fun y => by rw [MonoidHom.comp_apply, map_eq_one_iff j hinj]; exact c1.pr_ker y
      lft := fun v => by
        obtain ⟨z, hz⟩ : c.pr v ∈ j.range := hr ▸ ⟨v, v.2, rfl⟩
        obtain ⟨y, rfl⟩ := c1.pr_surjective₅ z
        exact ⟨y, hz⟩
      rgt := fun y => by
        obtain ⟨v, hv, e⟩ : j (c1.pr y) ∈ V.map c.pr := hr ▸ ⟨_, rfl⟩
        exact ⟨⟨v, hv⟩, e⟩
      le := h10
      eq := fun τ y => by simp only [MonoidHom.comp_apply, c1.pr_eq, heq] }
  refine ⟨B1, c1, T1, fun v y => c.pr v = j.comp c1.pr y, ?_, hU⟩
  exact
    { one := hc1
      sen := hT1
      lft := fun v => by obtain ⟨y, h⟩ := d.lft v; exact ⟨⟨y, trivial⟩, h.symm⟩
      rgt := fun y => d.rgt y
      e := by simp
      mul := fun v v' y y' h h' => by simp only [Subgroup.coe_mul, map_mul, h, h']
      hom := mv_hom_atEveryPrime d
      hom' := mv_hom2_atEveryPrime d
      wt := fun k φ φ1 _ _ h => mv_wt_atEveryPrime d k φ φ1 h
      pol := mv_pol_atEveryPrime d
      pol' := mv_pol2_atEveryPrime d
      homZ := mv_homZ_atEveryPrime d hc1.1
      gen := mv_gen_atEveryPrime d hc1.1
      idx := by
        rw [hg, ← Subgroup.index_map_eq V c.pr_surjective₅ fun y hy => hV.2.2 ((c.pr_ker y).1 hy)]
        exact hidx
      nat := mv_nat_atEveryPrime d hT hT1 }

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
