import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OpenSubgroupSurface
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.FreeGroupPassage
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.OneCusp

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Module

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B B1 : BaseAtEveryPrime p} {c : CapAtEveryPrime p B} {c1 : CapAtEveryPrime p B1} {T : Module.End ℂ_[p] (c.F → ℂ_[p])}
  {T1 : Module.End ℂ_[p] (c1.F → ℂ_[p])} {V : Subgroup c.F} {r : V → (⊤ : Subgroup c1.F) → Prop}

theorem hasBilinearPart_iff_of_rel_atEveryPrime (m : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) {n : ℕ} {φ ψ : Fin n → V → ℂ_[p]} {φ1 ψ1 : Fin n → (⊤ : Subgroup c1.F) → ℂ_[p]}
    (hφ : ∀ i v y, r v y → φ i v = φ1 i y) (hψ : ∀ i v y, r v y → ψ i v = ψ1 i y) {f : c.F → ℂ_[p]}
    {f1 : c1.F → ℂ_[p]} (hf : f ∈ Pol p V 3) (hf1 : f1 ∈ Pol p (⊤ : Subgroup c1.F) 3)
    (h : ∀ v y, r v y → f v = f1 y) : HasBilinearPart p V φ ψ f ↔ HasBilinearPart p ⊤ φ1 ψ1 f1 := by
  have e1 : f 1 = f1 1 := h 1 1 m.e
  have e2 : ∀ u v y z, r u y → r v z → (f (u * v) - f u - f v = ∑ i, φ i u * ψ i v ↔
      f1 (y * z) - f1 y - f1 z = ∑ i, φ1 i y * ψ1 i z) := fun u v y z a b => by
    rw [show f (u * v) = f1 (y * z) from h _ _ (m.mul _ _ _ _ a b), h u y a, h v z b]
    simp only [hφ _ u y a, hψ _ v z b]
  refine ⟨fun hb => ⟨hf1, e1 ▸ hb.2.1, fun y z => ?_⟩, fun hb => ⟨hf, e1 ▸ hb.2.1, fun u v => ?_⟩⟩
  · obtain ⟨u, a⟩ := m.rgt y
    obtain ⟨v, b⟩ := m.rgt z
    exact (e2 u v y z a b).1 (hb.2.2 u v)
  · obtain ⟨y, a⟩ := m.lft u
    obtain ⟨z, b⟩ := m.lft v
    exact (e2 u v y z a b).2 (hb.2.2 y z)

theorem funLeft_mem_homsKillingCusps_atEveryPrime (m : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) {s : V → (⊤ : Subgroup c1.F)} (hs : ∀ v, r v (s v))
    {φ1 : (⊤ : Subgroup c1.F) → ℂ_[p]} (h : φ1 ∈ HomsKillingCusps p (⊤ : Subgroup c1.F)) :
    LinearMap.funLeft ℂ_[p] ℂ_[p] s φ1 ∈ HomsKillingCusps p V ∧ ∀ v y, r v y → LinearMap.funLeft ℂ_[p] ℂ_[p] s φ1 v = φ1 y := by
  obtain ⟨φ, h1, h2⟩ := m.hom' φ1 h
  rw [show LinearMap.funLeft ℂ_[p] ℂ_[p] s φ1 = φ from funext fun v => (h2 v _ (hs v)).symm]
  exact ⟨h1, h2⟩

theorem finrank_map_funLeft_of_homsKillingCusps_atEveryPrime (m : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) {s : V → (⊤ : Subgroup c1.F)} (hs : ∀ v, r v (s v))
    (K : Submodule ℂ_[p] ((⊤ : Subgroup c1.F) → ℂ_[p])) (h : ∀ φ ∈ K, φ ∈ HomsKillingCusps p (⊤ : Subgroup c1.F)) :
    finrank ℂ_[p] (K.map (LinearMap.funLeft ℂ_[p] ℂ_[p] s)) = finrank ℂ_[p] K :=
  finrank_map_eq_of_injective_on _ K fun φ hφ h0 => funext fun y => by
    obtain ⟨v, a⟩ := m.rgt y
    rw [← (funLeft_mem_homsKillingCusps_atEveryPrime m hs (h φ hφ)).2 v y a, h0]; rfl

theorem map_funLeft_weightHomSpan_atEveryPrime (m : ClosedQuotientCorrespondenceAtEveryPrime c T V c1 T1 r) (b : Bas p c.ρ T V) (b1 : Bas p c1.ρ T1 ⊤) {s : V → (⊤ : Subgroup c1.F)}
    (hs : ∀ v, r v (s v)) (k : ℤ) : (WeightHomSpan p c1.ρ ⊤ k).map (LinearMap.funLeft ℂ_[p] ℂ_[p] s) = WeightHomSpan p c.ρ V k := by
  apply le_antisymm
  · rintro _ ⟨φ1, h, rfl⟩
    have h1 := (b1.sub k).2 φ1 h
    exact (m.wt k _ φ1 (funLeft_mem_homsKillingCusps_atEveryPrime m hs h1).1 h1 (funLeft_mem_homsKillingCusps_atEveryPrime m hs h1).2).2 h
  · intro φ h
    obtain ⟨φ1, h1, h2⟩ := m.hom φ ((b.sub k).2 φ h)
    exact ⟨φ1, (m.wt k φ φ1 ((b.sub k).2 φ h) h1 h2).1 h, funext fun v => (h2 v _ (hs v)).symm⟩
variable (p)

theorem openSubgroupsAreSurfaceGroups_of_basicProperties_atEveryPrime (hB : BasicProperties₂AtEveryPrime p) : OpenSubgroupSurfaceQuotientAtEveryPrime p := by
  intro B c
  refine ⟨fun V hV => ?_, isSurfaceGroupQuotient_of_one_cusp_atEveryPrime hB⟩
  obtain ⟨T, hT⟩ := SenOperatorExistence.ext_main_atEveryPrime p c.hyp.1.1 c.F (ac p c.ρ)
  obtain ⟨B1, c1, T1, r, m, -⟩ := autMapsStabilisers_surfaceGroup_atEveryPrime p B c T hT V hV
  have b := hB B c T hT V hV
  have b1 := hB B1 c1 T1 m.sen ⊤ ⟨inferInstance, by simp, le_top⟩
  have S := isSurfaceGroupQuotient_of_one_cusp_atEveryPrime hB m.one
  choose s hs using m.lft
  choose t ht using m.rgt
  have hom : ∀ {φ ψ : V → ℂ_[p]} {φ1 ψ1 : (⊤ : Subgroup c1.F) → ℂ_[p]}, (∀ v y, r v y → φ v = φ1 y) →
      (∀ v y, r v y → ψ v = ψ1 y) →
      om p (fun i => t (taAtEveryPrime c1 i)) (fun i => t (tbAtEveryPrime c1 i)) φ ψ = om p (taAtEveryPrime c1) (tbAtEveryPrime c1) φ1 ψ1 := fun h h' => by
    simp only [om, h _ _ (ht _), h' _ _ (ht _)]
  refine ⟨c1.g, fun i => t (taAtEveryPrime c1 i), fun i => t (tbAtEveryPrime c1 i), ⟨fun a a' => ?_, m.gen _ _ fun i => ⟨ht _, ht _⟩,
    fun a a' => ?_, fun φ hφ C hC h v => ?_, fun n φ ψ h h0 => ?_, fun n φ ψ f h hf hk => ?_,
    fun k hk => ⟨fun φ hφ ψ hψ => ?_, ?_⟩⟩, m.idx⟩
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

theorem surfaceGroup_Q12_atEveryPrime (hB : BasicProperties₂AtEveryPrime p) (hT : TwistedClassesClosedGroupAtEveryPrime p) (hR : NilpotentPartRankLeTwoAtEveryPrime p) (hQ : Q1_Cut_atEveryPrime p) : Q12_Cut_atEveryPrime p := by
  intro B c T hS hU V hV
  obtain ⟨B1, c1, T1, r, m, hU1⟩ := autMapsStabilisers_surfaceGroup_atEveryPrime p B c T hS V hV
  have b := hB B c T hS V hV
  have b1 := hB B1 c1 T1 m.sen ⊤ ⟨inferInstance, by simp, le_top⟩
  obtain ⟨l, K, h1, h2, h3⟩ := hQ B1 c1 T1 m.sen m.one (hR B1 c1 T1 m.sen m.one (hT B1 c1 m.one (hU1 hU)))
  choose s hs using m.lft
  choose t ht using m.rgt
  refine ⟨l.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] t), K.map (LinearMap.funLeft ℂ_[p] ℂ_[p] s), ?_, ?_,
    fun n φ κ f hφ hκ hf hk v => ?_⟩
  · rw [← map_funLeft_weightHomSpan_atEveryPrime m b b1 hs 1]; exact Submodule.map_mono h1
  · rw [← map_funLeft_weightHomSpan_atEveryPrime m b b1 hs 1, finrank_map_funLeft_of_homsKillingCusps_atEveryPrime m hs _ (b1.sub 1).2, finrank_map_funLeft_of_homsKillingCusps_atEveryPrime m hs K fun φ h => (b1.sub 1).2 φ (h1 h)]
    exact h2
  · choose φ1 a1 a2 using fun i => m.hom _ ((b.sub 0).2 _ (hφ i))
    choose κ1 a3 a4 using hκ
    have a5 : ∀ i v y, r v y → κ i v = κ1 i y := fun i => a4 i ▸ (funLeft_mem_homsKillingCusps_atEveryPrime m hs ((b1.sub 1).2 _ (h1 (a3 i)))).2
    obtain ⟨f1, e1, e2, e3⟩ := m.pol 3 f hf.1 hk
    have e4 := h3 n φ1 κ1 f1 (fun i => (m.wt 0 _ _ ((b.sub 0).2 _ (hφ i)) (a1 i) (a2 i)).1 (hφ i)) a3
      ((hasBilinearPart_iff_of_rel_atEveryPrime m a2 a5 hf.1 e1 e3).1 hf) e2 (s v)
    have e5 := m.nat 3 f hf.1 f1 e1 e3
    have e6 := m.nat 3 _ (b.st 3 f hf.1).1 _ (b1.st 3 f1 e1).1 e5
    simp only [NN, map_sub, Pi.sub_apply] at e4 ⊢
    rw [e5 v _ (hs v), e6 v _ (hs v), e4]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [a5 i v _ (hs v), show φ1 i = LinearMap.funLeft ℂ_[p] ℂ_[p] t (φ i) from
      funext fun y => (a2 i _ y (ht y)).symm]
    rfl

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
