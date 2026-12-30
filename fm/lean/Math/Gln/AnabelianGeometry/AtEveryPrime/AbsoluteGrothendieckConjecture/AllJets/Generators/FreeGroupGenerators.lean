import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.FreeGroupGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroupSurface

namespace AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_freeGroup_model_over_open_subgroup_atEveryPrime {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])) (hT : IsSen p (ac p c.ρ) T)
    (V : Subgroup c.F) (hV : IsOpenNormalOverCuspsAtEveryPrime c V) :
    ∃ (B1 : BaseAtEveryPrime p) (c1 : CapAtEveryPrime p B1) (T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])) (q : c1.F →* B.F),
      freeGroupOverImageDataAtEveryPrime c c1 V q ∧ ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 fun v y => c.pr v = q y := by
  obtain ⟨B1, j, h10, hj, hinj, hr, heq, hidx, -⟩ := exists_base_of_open_subgroup_atEveryPrime p B (V.map c.pr) (DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hV.2.1)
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
  refine ⟨B1, c1, T1, j.comp c1.pr, d, ?_⟩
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

theorem srf_of_mv_atEveryPrime {B B1 : BaseAtEveryPrime p} {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {T : Module.End ℂ_[p] (c.F → ℂ_[p])}
    {T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])} {V : Subgroup c.F} {r : V → (⊤ : Subgroup c1.F) → Prop}
    (hT : IsSen p (ac p c.ρ) T) (hV : IsOpenNormalOverCuspsAtEveryPrime c V) (m : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) (t : (⊤ : Subgroup c1.F) → V)
    (ht : ∀ y, r (t y) y) : IsSurfaceGroupQuotient p c.ρ V c1.g (fun i => t (taAtEveryPrime c1 i)) fun i => t (tbAtEveryPrime c1 i) := by
  have hB := DerivativeBasics.basicProperties_derivative_of_prime_atEveryPrime p
  have b := hB B c T hT V hV
  have b1 := hB B1 c1 T1 m.sen ⊤ ⟨inferInstance, by simp, le_top⟩
  have S := isSurfaceGroupQuotient_of_one_cusp_atEveryPrime hB m.one
  choose s hs using m.lft
  have hom : ∀ {φ ψ : V → ℂ_[p]} {φ1 ψ1 : (⊤ : Subgroup c1.F) → ℂ_[p]}, (∀ v y, r v y → φ v = φ1 y) →
      (∀ v y, r v y → ψ v = ψ1 y) →
      om p (fun i => t (taAtEveryPrime c1 i)) (fun i => t (tbAtEveryPrime c1 i)) φ ψ = om p (taAtEveryPrime c1) (tbAtEveryPrime c1) φ1 ψ1 := fun h h' => by
    simp only [om, h _ _ (ht _), h' _ _ (ht _)]
  refine ⟨fun a a' => ?_, m.gen _ _ fun i => ⟨ht _, ht _⟩,
    fun a a' => ?_, fun φ hφ C hC h v => ?_, fun n φ ψ h h0 => ?_, fun n φ ψ f h hf hk => ?_,
    fun k hk => ⟨fun φ hφ ψ hψ => ?_, ?_⟩⟩
  · obtain ⟨l1, h1, -, h2⟩ := S.ex a a'
    obtain ⟨l, h3, h4, h5⟩ := m.homZ l1 h1
    exact ⟨l, h3, h4, fun i => by rw [h5 _ _ (ht _), h5 _ _ (ht _)]; exact h2 i⟩
  · obtain ⟨φ1, h1, h2⟩ := S.exC a a'
    obtain ⟨φ, h3, h4⟩ := m.hom' φ1 h1
    exact ⟨φ, h3, fun i => by rw [h4 _ _ (ht _), h4 _ _ (ht _)]; exact h2 i⟩
  · obtain ⟨φ1, h1, h2⟩ := m.hom φ hφ
    rw [h2 v _ (hs v)]
    exact S.bd φ1 h1 C hC (fun i => by rw [← h2 _ _ (ht _), ← h2 _ _ (ht _)]; exact h i) _
  · choose φ1 a1 a2 using fun i => m.hom _ (h i).1
    choose ψ1 a3 a4 using fun i => m.hom _ (h i).2
    obtain ⟨f1, e1, e2, e3⟩ := S.int n φ1 ψ1 (fun i => ⟨a1 i, a3 i⟩)
      (by rw [← h0]; exact Finset.sum_congr rfl fun i _ => (hom (a2 i) (a4 i)).symm)
    obtain ⟨f, e4, e5, e6, e7⟩ := m.pol' 3 f1 e1.1 e2
    refine ⟨f, (hasBilinearPart_iff_of_rel_atEveryPrime m a2 a4 e4 e1.1 e6).2 e1, e5, fun C hC hb y => ?_⟩
    by_cases hy : y ∈ V
    · rw [show f y = _ from e6 ⟨y, hy⟩ _ (hs _)]
      exact e3 C hC (fun i u v => by rw [← a2 i _ _ (ht u), ← a4 i _ _ (ht v)]; exact hb i _ _) _
    · rw [e7 y hy, norm_zero]; exact hC
  · choose φ1 a1 a2 using fun i => m.hom _ (h i).1
    choose ψ1 a3 a4 using fun i => m.hom _ (h i).2
    obtain ⟨f1, e1, e2, e3⟩ := m.pol 3 f hf.1 hk
    rw [← S.nec n φ1 ψ1 f1 (fun i => ⟨a1 i, a3 i⟩) ((hasBilinearPart_iff_of_rel_atEveryPrime m a2 a4 hf.1 e1 e3).1 hf) e2]
    exact Finset.sum_congr rfl fun i _ => hom (a2 i) (a4 i)
  · rw [← map_funLeft_weightHomSpan_atEveryPrime m b b1 hs k] at hφ hψ
    obtain ⟨φ1, h1, rfl⟩ := hφ
    obtain ⟨ψ1, h2, rfl⟩ := hψ
    rw [hom (funLeft_mem_homsKillingCusps_atEveryPrime m hs ((b1.sub k).2 φ1 h1)).2 (funLeft_mem_homsKillingCusps_atEveryPrime m hs ((b1.sub k).2 ψ1 h2)).2]
    exact (S.iso k hk).1 φ1 h1 ψ1 h2
  · rw [← map_funLeft_weightHomSpan_atEveryPrime m b b1 hs k, finrank_map_funLeft_of_homsKillingCusps_atEveryPrime m hs _ (b1.sub k).2]
    exact (S.iso k hk).2

end

end AbsoluteGrothendieck.DepthThreeToAllJets.GeneratorDifferences
