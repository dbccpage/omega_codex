import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.Measures
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.HomogeneousForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionExistence.SubgroupDirection

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}
set_option linter.unusedSectionVars false

theorem commutatorValueOperator_apply_eq_at_one {G K : Type} [Group G] [Field K] {g : ℕ} (b : Fin g × Bool → G) (r s i j : Fin g × Bool) (φ : G → K)
    (w : G) : commutatorValueOperator b r s i j φ w = commutatorValueOperator b r s i j (fun v => φ (w * v)) 1 := by
  let Λ : Module.End K (G → K) := LinearMap.funLeft K K fun v => w * v
  have hD : ∀ r, Commute Λ (generatorDifference b r) := fun r => LinearMap.ext fun ψ => funext fun v => by
    show ψ (w * v * b r) - ψ (w * v) = ψ (w * (v * b r)) - ψ (w * v)
    rw [mul_assoc]
  have hR : ∀ r, Commute Λ (relatorCoordinate b r) := fun r => by rw [relatorCoordinate_eq_smul]; exact (hD _).smul_right _
  have hm : ∀ r s t, Commute Λ (curlComponent b r s t) := fun r s t => by
    unfold curlComponent
    refine Commute.sub_right ?_ ?_ <;> split_ifs <;> first | exact hR _ | exact Commute.zero_right _
  have hP : Commute Λ (commutatorValueOperator b r s i j) := ((hD i).mul_right (hm r s j)).sub_right ((hD j).mul_right (hm r s i))
  have := congrFun (LinearMap.congr_fun hP.eq φ) 1
  rw [← mul_one w]
  exact this.trans (by rw [mul_one]; rfl)

theorem commutatorValueOperator_prod {G K J : Type} [Group G] [Field K] [Fintype J] [DecidableEq J] {g : ℕ} (b : Fin g × Bool → G)
    (r s i j : Fin g × Bool) (y : J → G → K) (hy : ∀ l u v, y l (u * v) = y l u + y l v) :
    commutatorValueOperator b r s i j (∏ l, y l) = ∑ S : Finset J, commutatorValueOperator b r s i j (∏ l ∈ Sᶜ, y l) 1 • ∏ l ∈ S, y l := by
  funext w
  rw [commutatorValueOperator_apply_eq_at_one, show (fun v => (∏ l, y l) (w * v)) = ∑ S : Finset J, (∏ l ∈ S, y l) w • ∏ l ∈ Sᶜ, y l from
    funext fun v => by
      simp only [Finset.prod_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy, Fintype.prod_add], map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

theorem exists_dual_homs_spanning {g : ℕ} {α β : Fin g → V} (hG : Gen p ρ V g α β) (γ : Fin g × Bool → V)
    (hγ : ∀ r : Fin g × Bool, (γ r : F) = gn α β r) : ∃ X : Fin g × Bool → V → ℂ_[p], (∀ r, X r ∈ HomsKillingCusps p V) ∧
      (∀ r s, X r (γ s) = if r = s then 1 else 0) ∧ ∀ φ ∈ HomsKillingCusps p V, φ ∈ Submodule.span ℂ_[p] (Set.range X) := by
  have h0 : ∀ i, γ (i, false) = α i := fun i => Subtype.ext (hγ _)
  have h1 : ∀ i, γ (i, true) = β i := fun i => Subtype.ext (hγ _)
  choose X hX hv using fun r : Fin g × Bool => hG.surface₃.exC (fun i => if r = (i, false) then 1 else 0)
    fun i => if r = (i, true) then 1 else 0
  have h2 : ∀ r s, X r (γ s) = if r = s then 1 else 0 := by
    rintro r ⟨i, _ | _⟩
    · rw [h0, (hv r i).1]
    · rw [h1, (hv r i).2]
  refine ⟨X, hX, h2, fun φ hφ => ?_⟩
  have h3 : φ - ∑ r, φ (γ r) • X r ∈ DirectionExistence.continuousHomSubmodule₃ p V :=
    sub_mem hφ (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hX r))
  have h4 : ∀ s, (φ - ∑ r, φ (γ r) • X r) (γ s) = 0 := fun s => by simp [h2]
  rw [show φ = ∑ r, φ (γ r) • X r from funext fun v => sub_eq_zero.1 (norm_le_zero_iff.1
    (hG.surface₃.bd _ h3 0 le_rfl (fun i => by rw [← h0, ← h1, h4, h4, norm_zero]; exact ⟨le_rfl, le_rfl⟩) v))]
  exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

theorem analyticBounds_of_lowDegreeFormRelations (p : ℕ) [Fact p.Prime] (hT : TensorStep) : CommutatorFunctionalAnalyticBounds p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hO g α β hG hg γ hγ a b L hb
  have hV := hO.2.1
  have hb1 : ∀ r s i j, FunctionalHasOrder ρ (L r s i j) a b := fun r s i j n => by
    obtain ⟨C, h⟩ := hb n
    exact ⟨C, fun k ψ hψ B hB hw => h k ψ hψ B hB hw r s i j⟩
  have hU : ∀ {J : Type} (y : J → V → ℂ_[p]), (∀ i, y i ∈ HomsKillingCusps p V) → ∀ S : Finset J, ∏ i ∈ S, y i ∈ boundedLipschitzAlgebra p V :=
    fun y hy S => Subalgebra.prod_mem _ fun i _ => hom_mem_boundedLipschitzAlgebra hC hV (hy i)
  have hlo : ∀ (n : ℕ), FunctionalFamilyVanishesToOrder ρ L n b → ∀ (e : ℕ × ℕ) (m P : V → ℂ_[p]), m ∈ Mon p ρ V e → e ∈ TotalAndWeightOneDegreeBelow n b → ∀ r s i j,
      Tendsto (fun k => L r s i j ((fun w => P (levelCosetRep p V k w)) * fun w => m (levelPart₂ p V k w))) atTop (𝓝 0) :=
    fun n hn e m P hm he r s i j => tendsto_const_nhds.congr fun k =>
      (hn k _ (mul_comp_mem_piecewisePolynomials (isLowerSet_bidegree_bound _ b) (isLevelInvariant_comp_levelCosetRep k P) (monomial_mem_bidegreeSpan p ρ V he hm) _ levelPart_mul_left) r s i j).symm
  refine ⟨fun hv n φ hφ r s i j => ?_, fun hv hR => ?_⟩
  · refine (Submodule.span_le (p := LinearMap.ker (L r s i j))).2 ?_ hφ
    rintro m ⟨d, hd, hm⟩
    obtain ⟨y, rfl, hy, hS⟩ := exists_monomial_eq_prod_homs hm
    refine (taylor_functional_prod_eq_sum_limits y hy (fun _ => 0) fun S => ?_).trans Finset.sum_const_zero
    obtain ⟨e, -, e2, he⟩ := hS S
    by_cases h : a < e.1 + e.2
    · exact tendsto_functional_levelPart_zero hC hV (hb1 r s i j) he (e2.trans_lt hd.2) h (hU y hy _)
    · exact hlo _ hv e _ _ he ⟨by omega, e2.trans_lt hd.2⟩ r s i j
  have hv1 : ∀ r s i j, FunctionalVanishesToOrder ρ (L r s i j) a b := fun r s i j k ψ hψ => hv k ψ hψ r s i j
  obtain ⟨X, hX, hXγ, hsp⟩ := exists_dual_homs_spanning hG γ hγ
  let N : Fin g × Bool → Fin g × Bool → Fin g × Bool → Fin g × Bool → (V → ℂ_[p]) → (V → ℂ_[p]) → ℂ_[p] :=
    fun r s i j P h => limUnder atTop fun k => L r s i j ((fun w => P (levelCosetRep p V k w)) * h)
  have hN : ∀ r s i j, ∀ P ∈ boundedLipschitzAlgebra p V, ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b),
      Tendsto (fun k => L r s i j ((fun w => P (levelCosetRep p V k w)) * h)) atTop (𝓝 (N r s i j P h)) :=
    fun r s i j P hP h hh => by
      obtain ⟨ν, hν⟩ := exists_limit_measure_translation hC hV (hb1 r s i j) (hv1 r s i j) hh
      exact tendsto_nhds_limUnder ⟨_, (hν P hP).1⟩
  let A := {x : (Fin g × Bool) × (Fin g × Bool) × (Fin g × Bool) × (Fin g × Bool) × (V → ℂ_[p]) //
    ∃ (J : Type) (S : Finset J) (y : J → V → ℂ_[p]), S.card ≤ 2 ∧ (∀ i, y i ∈ HomsKillingCusps p V) ∧ x.2.2.2.2 = ∏ i ∈ S, y i}
  have hAU : ∀ x : A, x.1.2.2.2.2 ∈ boundedLipschitzAlgebra p V := fun x => by
    obtain ⟨J, S, y, -, hy, e⟩ := x.2
    rw [e]; exact hU y hy S
  obtain ⟨κ, k1, -, k2⟩ := exists_homogeneous_form_eq_mul (a := a) (b := b) (bidegreeSpanBasicFacts_holds p H0 F ρ hC V hO.1 hV).2.2.1
    (fun (x : A) h => N x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 h)
    (fun x => commutatorValueOperator γ x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 1)
    (fun x h hh h2 hh2 => tendsto_nhds_unique (hN _ _ _ _ _ (hAU x) _ (add_mem hh hh2))
      (((hN _ _ _ _ _ (hAU x) _ hh).add (hN _ _ _ _ _ (hAU x) _ hh2)).congr fun k => by rw [mul_add, map_add]))
    (fun x c h hh => tendsto_nhds_unique (hN _ _ _ _ _ (hAU x) _ (Submodule.smul_mem _ c hh))
      (((hN _ _ _ _ _ (hAU x) _ hh).const_mul c).congr fun k => by rw [mul_smul_comm, map_smul, smul_eq_mul]))
    (fun x h hh => tendsto_nhds_unique (hN _ _ _ _ _ (hAU x) _ (bidegreeSpan_mono p ρ V (dg_mono_left (Nat.le_succ a) b) hh))
      (tendsto_const_nhds.congr fun k =>
        (hv k _ (mul_comp_mem_piecewisePolynomials (isLowerSet_bidegree_bound _ b) (isLevelInvariant_comp_levelCosetRep k _) hh id fun _ _ _ => rfl) _ _ _ _).symm))
    (fun h hh => by
      choose ν hν using fun r s i j => exists_limit_measure_translation hC hV (hb1 r s i j) (hv1 r s i j) hh
      have hall : ∀ (P : V → ℂ_[p]) k, (fun w => P (levelCosetRep p V k w)) * h ∈ allPiecewisePolynomials ρ V b := fun P k =>
        ⟨k, a + 1, mul_comp_mem_piecewisePolynomials (isLowerSet_bidegree_bound _ b) (isLevelInvariant_comp_levelCosetRep k P) hh id fun _ _ _ => rfl⟩
      have hD : ∀ r s i j, ∀ P ∈ boundedLipschitzAlgebra p V, ∀ t, Tendsto (fun k => L r s i j (generatorDifference γ t ((fun w => P (levelCosetRep p V k w)) * h)))
          atTop (𝓝 (ν r s i j (generatorDifference γ t P))) := fun r s i j P hP t => by
        simp only [generatorDifference, LinearMap.sub_apply, Module.End.one_apply, map_sub]
        exact ((hν r s i j P hP).2 _).sub (hν r s i j P hP).1
      have hRt : ∀ r s i j, ∀ P ∈ boundedLipschitzAlgebra p V, ∀ t, Tendsto (fun k => L r s i j (relatorCoordinate γ t ((fun w => P (levelCosetRep p V k w)) * h)))
          atTop (𝓝 (ν r s i j (relatorCoordinate γ t P))) := fun r s i j P hP t => by
        simp only [relatorCoordinate_eq_smul, LinearMap.smul_apply, map_smul]
        exact (hD r s i j P hP _).const_smul _
      obtain ⟨c, hc⟩ := commutatorFunctionals_of_lowDegreeFormRelations hT V ℂ_[p] g γ X (boundedLipschitzAlgebra p V) ν hg
        (fun r => ⟨hom_mem_boundedLipschitzAlgebra hC hV (hX r), (hX r).1.2, hXγ r⟩)
        ⟨fun P hP r s i j => tendsto_nhds_unique (hν s r i j P hP).1
            ((hν r s i j P hP).1.neg.congr fun k => (hR.a1 _ (hall P k) r s i j).symm),
          fun P hP r s i j => tendsto_nhds_unique (hν r s j i P hP).1
            ((hν r s i j P hP).1.neg.congr fun k => (hR.a2 _ (hall P k) r s i j).symm),
          fun P hP r s t i j => tendsto_nhds_unique (((hRt r s i j P hP t).add (hRt s t i j P hP r)).add (hRt t r i j P hP s))
            (tendsto_const_nhds.congr fun k => (hR.c1 _ (hall P k) r s t i j).symm),
          fun P hP r s i j t => tendsto_nhds_unique (((hD r s i j P hP t).add (hD r s j t P hP i)).add (hD r s t i P hP j))
            (tendsto_const_nhds.congr fun k => (hR.c2 _ (hall P k) r s i j t).symm),
          fun P hP s i j => tendsto_nhds_unique (tendsto_finsetSum _ fun r _ => hD r s i j P hP r)
            (tendsto_const_nhds.congr fun k => (hR.dv _ (hall P k) s i j).symm)⟩
      refine ⟨c, fun x => ?_⟩
      have e1 := tendsto_nhds_unique (hN x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 _ (hAU x) h hh) (hν _ _ _ _ _ (hAU x)).1
      obtain ⟨J, S, y, h2, hy, e⟩ := x.2
      rw [e1, e]
      exact hc J S y h2 (fun l _ => hsp _ (hy l)) _ _ _ _)
  have k3 : ∀ d : ℕ × ℕ, d.1 + d.2 ≠ a → ∀ m ∈ Mon p ρ V d, κ m = 0 := fun d hd m hm =>
    k1 m (monomial_mem_bidegreeSpan p ρ V hd hm)
  refine ⟨κ, k3, fun φ hφ r s i j => ?_⟩
  rw [← sub_eq_zero]
  refine (Submodule.span_le (p := LinearMap.ker (L r s i j - κ ∘ₗ commutatorValueOperator γ r s i j))).2 ?_ hφ
  rintro m ⟨d, hd, hm⟩
  obtain ⟨y, rfl, hy, hS⟩ := exists_monomial_eq_prod_homs hm
  refine sub_eq_zero.2 ((taylor_functional_prod_eq_sum_limits y hy (fun S => commutatorValueOperator γ r s i j (∏ l ∈ Sᶜ, y l) 1 * κ (∏ l ∈ S, y l)) fun S => ?_).trans ?_)
  · obtain ⟨e, e1, e2, he⟩ := hS S
    have e3 := e2.trans_lt hd.2
    rcases lt_trichotomy (e.1 + e.2) a with h | h | h
    · rw [k3 e h.ne _ he, mul_zero]
      exact hlo _ hv e _ _ he ⟨h, e3⟩ r s i j
    · have hq : ∏ l ∈ S, y l ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (a + 1) b) := monomial_mem_bidegreeSpan p ρ V (D := TotalAndWeightOneDegreeBelow (a + 1) b) ⟨by omega, e3⟩ he
      have h2 : Sᶜ.card ≤ 2 := by
        have := hd.1
        rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        omega
      have k4 : N r s i j (∏ l ∈ Sᶜ, y l) (∏ l ∈ S, y l) = κ (∏ l ∈ S, y l) * commutatorValueOperator γ r s i j (∏ l ∈ Sᶜ, y l) 1 :=
        k2 _ hq ⟨(r, s, i, j, ∏ l ∈ Sᶜ, y l), _, Sᶜ, y, h2, hy, rfl⟩
      rw [mul_comm, ← k4]
      exact (hN r s i j _ (hU y hy _) _ hq).congr fun k => (functional_mul_comp_eq_of_equivariant (hv1 r s i j) (isLevelInvariant_comp_levelCosetRep k _) hq _ levelPart_mul_left).symm
    · rw [k3 e h.ne' _ he, mul_zero]
      exact tendsto_functional_levelPart_zero hC hV (hb1 r s i j) he e3 h (hU y hy _)
  · rw [LinearMap.comp_apply, commutatorValueOperator_prod γ r s i j y fun l => (hy l).1.2, map_sum]
    simp only [map_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
