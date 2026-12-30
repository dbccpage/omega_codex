import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.JetFunctionals

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : TM.SurfaceGroupLiftData p} (M : TM.OpenSubgroupAugmentationModule X) {ζ : Fin M.h → ℂ_[p]} {m : ℕ}
  (b : Fin (m + 1) → Fin M.h → ℂ_[p])

theorem isLeafJetFunctional_leafCoordinate (hb : LinearIndependent ℂ_[p] b) (w : Fin (m + 1) → ℤ) (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {n : ℕ}
    (hn : ∀ a : Fin M.h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0)
    {j : ℕ} {l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]}
    (hl1 : ∀ x : Fin M.R → padicComplexPowerSeries p M.h, (fun r => leafRestriction M b (x r)) ∈ KoszulLine.k1_S (lfb p M.toDat b w ζ) j → l x = 0) :
    IsLeafJetFunctional p (leafCoordinate M b n) j fun y : powDivisibleSubgroup₂ M n => l (translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) := by
  classical
  have hl : ∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0 := fun x hx => hl1 x (pi_mem_S_of_mem_Qs M b w hx)
  have hkey : ∀ z y : powDivisibleSubgroup₂ M n, l (translatedVector hζ (M.D (surfaceGroupLiftSection p X ((z * y : powDivisibleSubgroup₂ M n) : X.F)))) -
      l (translatedVector hζ (M.D (surfaceGroupLiftSection p X z))) = l (iwasawaShiftRingHom hζ (th p (M.ab z)) • translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) :=
    fun z y => by rw [Subgroup.coe_mul, functional_D_lift_mul M hζ hl z.2.1 y.2.1, add_sub_cancel_left]
  refine ⟨?_, fun y => ?_, fun L hL y => ?_⟩
  · refine ((continuous_translatedJetFunctional_extend_zero hζ hl).comp continuous_subtype_val).congr fun y : powDivisibleSubgroup₂ M n => ?_
    exact if_pos y.2.1
  · choose u _ hu using fun I : Fin (m + 1) →₀ ℕ =>
      exists_le_order_sub_onL_mem hb 0 (monomial I (1 : ℂ_[p])) (fun _ h => absurd h (Nat.not_lt_zero _)) j
    let T := (Finsupp.finite_of_degree_lt (σ := Fin (m + 1)) j).toFinset
    have e : (fun v : powDivisibleSubgroup₂ M n => l (translatedVector hζ (M.D (surfaceGroupLiftSection p X ((v * y : powDivisibleSubgroup₂ M n) : X.F)))) -
        l (translatedVector hζ (M.D (surfaceGroupLiftSection p X v)))) = ∑ I ∈ T, (l (u I • translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) *
          ∏ i, ((I i).factorial : ℂ_[p])⁻¹) • ∏ i, leafCoordinate M b n i ^ I i := by
      funext v
      let c : (Fin (m + 1) →₀ ℕ) → ℂ_[p] := fun I => coeff I (ex fun i => form (b i) (M.ab v))
      have h1 : leafRestriction M b (iwasawaShiftRingHom hζ (th p (M.ab v)) - ∑ I ∈ T, c I • u I) ∈ KoszulLine.k1_J m ℂ_[p] j := by
        have h2 := add_mem (KoszulLine.k1_J_trunc j (ex fun i => form (b i) (M.ab v)))
          (sum_mem fun I (_ : I ∈ T) => Ideal.mul_mem_left _ (C (c I)) (hu I))
        rw [leafRestriction, onL_sub, onL_sum]
        have h3 := leafRestriction_th M b hζ (hn _ v.2.2)
        have h4 := fun I => leafRestriction_smul M b (c I) (u I)
        simp only [leafRestriction] at h3 h4
        simp only [h3, h4]
        convert h2 using 1
        simp only [smul_eq_C_mul, mul_sub, Finset.sum_sub_distrib, c, T]
        ring
      have h5 := hl1 ((iwasawaShiftRingHom hζ (th p (M.ab v)) - ∑ I ∈ T, c I • u I) • translatedVector hζ (M.D (surfaceGroupLiftSection p X y)))
        (KoszulLine.k1_S_J _ fun r => by
          rw [Pi.smul_apply, smul_eq_mul, leafRestriction, onL_mul]
          exact Ideal.mul_mem_right _ _ h1)
      rw [sub_smul, map_sub, sub_eq_zero, Finset.sum_smul, map_sum] at h5
      rw [hkey, h5, Finset.sum_apply]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [smul_assoc, map_smul, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
        ← Finset.prod_mul_distrib, mul_comm]
      congr 1
      simp only [c, coeff_expSeries, div_eq_inv_mul]
      rfl
    rw [e]
    have hi : ∀ i, leafCoordinate M b n i ∈ PolynomialFunctionAlgebra p (leafCoordinate M b n) := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
    exact sum_mem fun I _ => Subalgebra.smul_mem _ (prod_mem fun i _ => pow_mem (hi i) _) _
  · have hdif : ∀ (x : Fin M.R → padicIntMvPowerSeries p M.h) (L : List (powDivisibleSubgroup₂ M n)),
        ∀ (k : ℕ) (P : padicIntMvPowerSeries p M.h), (k : ℕ∞) ≤ (iwasawaShiftRingHom hζ P).order → j ≤ k + L.length →
        dif L (fun z : powDivisibleSubgroup₂ M n => translatedJetFunctional hζ l ((P * th p (M.ab z)) • x)) = 0 := fun x L => by
      induction L with
      | nil =>
        intro k P hP hm
        show translatedJetFunctional hζ l ((P * th p (M.ab 1)) • x) = 0
        rw [mul_smul]
        exact translatedJetFunctional_smul_eq_zero_of_le_order hζ hl hP (by simpa using hm) _
      | cons v L ih =>
        intro k P hP hm
        show dif L (fun z : powDivisibleSubgroup₂ M n => translatedJetFunctional hζ l ((P * th p (M.ab (v * z))) • x) -
          translatedJetFunctional hζ l ((P * th p (M.ab z)) • x)) = 0
        have e : (fun z : powDivisibleSubgroup₂ M n => translatedJetFunctional hζ l ((P * th p (M.ab (v * z))) • x) - translatedJetFunctional hζ l ((P * th p (M.ab z)) • x)) =
            fun z : powDivisibleSubgroup₂ M n => translatedJetFunctional hζ l ((P * (th p (M.ab v) - 1) * th p (M.ab z)) • x) := funext fun z => by
          rw [← map_sub, ← sub_smul, ab_mul_of_mem M v.2.1 z.2.1, OpenGroupFoxCalculus.binomialMonomial_add]
          congr 2
          ring
        rw [e]
        refine ih (k + 1) _ ?_ (by simp at hm; omega)
        rw [map_mul]
        refine le_trans ?_ le_order_mul
        push_cast
        exact add_le_add hP (one_le_order_iff_constCoeff_eq_zero.2 (hn _ v.2.2))
    have := hdif (M.D (surfaceGroupLiftSection p X y)) L 0 1 (by simp) (by omega)
    rw [← this]
    congr 1
    funext z
    rw [hkey, one_mul, ← translatedVector_smul]
    rfl

theorem linearIndependent_leafCoordinate (hb : LinearIndependent ℂ_[p] b) (n : ℕ) : LinearIndependent ℂ_[p] (leafCoordinate M b n) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 hb c (funext fun s => ?_)
  obtain ⟨y, hy, e⟩ := M.pair.2.2.2.1 (Pi.single s ((p : ℤ_[p]) ^ n))
  have h1 := congrFun hc ⟨y, hy, fun i => by
    rw [e, Pi.single_apply]; split_ifs; exacts [dvd_rfl, dvd_zero _]⟩
  have h2 : ∀ i, form (b i) (M.ab y) = (p : ℂ_[p]) ^ n * b i s := fun i => by
    simp [e, form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leafCoordinate, h2, Pi.zero_apply, mul_left_comm (c _),
    ← Finset.mul_sum] at h1 ⊢
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem phi_mem_Hw_of_form_mem_Hw (n : ℕ) (i : Fin (m + 1)) {w : ℤ} (h : (fun v : M.V => form (b i) (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V w) :
    leafCoordinate M b n i ∈ HomsOfWeight₂ p X.ρ (powDivisibleSubgroup₂ M n) w := by
  obtain ⟨H, hH, hH0, ⟨hc, ha⟩, he⟩ := h
  have hi : Continuous fun y : powDivisibleSubgroup₂ M n => (⟨y, y.2.1⟩ : M.V) := continuous_subtype_val.subtype_mk _
  refine ⟨H, hH, hH0, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · have h1 : Continuous fun y : powDivisibleSubgroup₂ M n => (fun v : M.V => form (b i) (M.ab v)) ⟨y, y.2.1⟩ := hc.comp hi
    unfold leafCoordinate
    simpa only using h1
  · have h1 := ha ⟨u, u.2.1⟩ ⟨v, v.2.1⟩
    unfold leafCoordinate
    simpa only [Subgroup.coe_mul] using h1
  · have h1 := he σ hσ ⟨u, u.2.1⟩ hu.1
    unfold leafCoordinate
    simpa only using h1

end
end AbsoluteGrothendieck.UniformWeights.LA
