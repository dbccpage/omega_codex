import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.SurfaceGroups.CuspQuadraticFunctions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p} {c : CapAtEveryPrime p B}
variable {n : ℕ} {φ ψ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]} {f : c.F → ℂ_[p]}

theorem map_mul_of_hasBilinearPart_top_atEveryPrime (hf : HasBilinearPart p ⊤ φ ψ f) (u v : c.F) :
    f (u * v) = f u + f v + ∑ k, φ k ⟨u, trivial⟩ * ψ k ⟨v, trivial⟩ := by
  rw [← hf.2.2 ⟨u, trivial⟩ ⟨v, trivial⟩]; ring

theorem cusp_mem_cuspNormalSubgroup_atEveryPrime (i : Fin c.n) : c.x i ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

theorem map_cuspNormal_mul_of_hasBilinearPart_atEveryPrime (hφ : ∀ i, φ i ∈ HomsKillingCusps p ⊤) (hf : HasBilinearPart p ⊤ φ ψ f) (r : c.F) (hr : r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F)) (y : c.F) :
    f (r * y) = f r + f y := by
  rw [map_mul_of_hasBilinearPart_top_atEveryPrime hf, Finset.sum_eq_zero fun k _ => by rw [(hφ k).2 ⟨r, trivial⟩ hr, zero_mul], add_zero]

theorem map_mul_cuspNormal_of_hasBilinearPart_atEveryPrime (hψ : ∀ i, ψ i ∈ HomsKillingCusps p ⊤) (hf : HasBilinearPart p ⊤ φ ψ f) (r : c.F) (hr : r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F)) (y : c.F) :
    f (y * r) = f y + f r := by
  rw [map_mul_of_hasBilinearPart_top_atEveryPrime hf, Finset.sum_eq_zero fun k _ => by rw [(hψ k).2 ⟨r, trivial⟩ hr, mul_zero], add_zero]

theorem apply_cusp_eq_neg_sum_om_atEveryPrime (hc : c.n = 1) (hφ : ∀ i, φ i ∈ HomsKillingCusps p ⊤) (hψ : ∀ i, ψ i ∈ HomsKillingCusps p ⊤) (hf : HasBilinearPart p ⊤ φ ψ f) (i : Fin c.n) :
    f (c.x i) = -∑ k, om p (taAtEveryPrime c) (tbAtEveryPrime c) (φ k) (ψ k) := by
  have hm : ∀ k (u v : c.F), φ k ⟨u * v, trivial⟩ = φ k ⟨u, trivial⟩ + φ k ⟨v, trivial⟩ :=
    fun k u v => (hφ k).1.2 ⟨u, trivial⟩ ⟨v, trivial⟩
  have hcm : ∀ k (a b : c.F), φ k ⟨a * b * a⁻¹ * b⁻¹, trivial⟩ = 0 := fun k a b => by
    have h1 := hm k (a * b * a⁻¹ * b⁻¹) (b * a)
    rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, hm k a b, hm k b a] at h1
    linear_combination -h1
  have hL : ∀ L : List c.F, (∀ y ∈ L, ∀ k, φ k ⟨y, trivial⟩ = 0) → f L.prod = (L.map f).sum := fun L => by
    induction L with
    | nil => intro _; simpa using hf.2.1
    | cons y L ih =>
      intro h
      rw [List.prod_cons, map_mul_of_hasBilinearPart_top_atEveryPrime hf, ih fun z hz => h z (by simp [hz])]
      simp [h y (by simp)]
  have hf2 : ∀ a b : c.F, f (a * b * a⁻¹ * b⁻¹) =
      ∑ k, (φ k ⟨a, trivial⟩ * ψ k ⟨b, trivial⟩ - φ k ⟨b, trivial⟩ * ψ k ⟨a, trivial⟩) := fun a b => by
    have h1 := map_mul_of_hasBilinearPart_top_atEveryPrime hf (a * b * a⁻¹ * b⁻¹) (b * a)
    rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, map_mul_of_hasBilinearPart_top_atEveryPrime hf a b, map_mul_of_hasBilinearPart_top_atEveryPrime hf b a] at h1
    simp only [hcm, zero_mul, Finset.sum_const_zero] at h1
    rw [Finset.sum_sub_distrib]
    linear_combination -h1
  obtain ⟨j, hj⟩ := (JetDuality₂.isFreeProPBasis_of_markSys_one_cusp hc c.hyp.2.1).2
  obtain rfl : j = i := Fin.ext (by have := j.2; have := i.2; omega)
  have h1 := congrArg f hj
  rw [rel, show (List.ofFn ![c.x j]).prod = c.x j by simp, map_mul_cuspNormal_of_hasBilinearPart_atEveryPrime hψ hf _ (cusp_mem_cuspNormalSubgroup_atEveryPrime j), hf.2.1, hL _ (by
    intro y hy k
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy
    exact hcm k _ _), List.map_ofFn, List.sum_ofFn] at h1
  simp only [Function.comp, hf2] at h1
  rw [Finset.sum_comm] at h1
  exact eq_neg_of_add_eq_zero_right h1

theorem kil_of_bl_of_apply_cusp_eq_zero_atEveryPrime (hφ : ∀ i, φ i ∈ HomsKillingCusps p ⊤) (hψ : ∀ i, ψ i ∈ HomsKillingCusps p ⊤) (hf : HasBilinearPart p ⊤ φ ψ f) (h0 : ∀ i, f (c.x i) = 0) :
    FactorsThroughCuspQuotient f := by
  have hn : (ClosedNormalSubgroupData.N : Subgroup c.F).Normal := ClosedNormalSubgroupData.nrm
  let S : Subgroup c.F :=
    { carrier := {r | r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) ∧ f r = 0}
      one_mem' := ⟨one_mem _, hf.2.1⟩
      mul_mem' := fun {r s} hr hs => ⟨mul_mem hr.1 hs.1, by rw [map_cuspNormal_mul_of_hasBilinearPart_atEveryPrime hφ hf r hr.1, hr.2, hs.2, add_zero]⟩
      inv_mem' := fun {r} hr => ⟨inv_mem hr.1, by
        have := map_cuspNormal_mul_of_hasBilinearPart_atEveryPrime hφ hf r hr.1 r⁻¹
        rw [mul_inv_cancel, hf.2.1, hr.2, zero_add] at this
        exact this.symm⟩ }
  have hS : S.Normal := ⟨fun r hr y => ⟨hn.conj_mem r hr.1 y, by
    have h1 := map_cuspNormal_mul_of_hasBilinearPart_atEveryPrime hφ hf _ (hn.conj_mem r hr.1 y) y
    rw [inv_mul_cancel_right, map_mul_cuspNormal_of_hasBilinearPart_atEveryPrime hψ hf r hr.1, hr.2] at h1
    linear_combination -h1⟩⟩
  have hle : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ S :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩; exact ⟨cusp_mem_cuspNormalSubgroup_atEveryPrime i, h0 i⟩)) (ClosedNormalSubgroupData.cls.inter (isClosed_eq hf.1.1 continuous_const))
  intro y r hr
  rw [map_mul_cuspNormal_of_hasBilinearPart_atEveryPrime hψ hf r hr, (hle hr).2, add_zero]

theorem senOperator_apply_cusp_eq_self_atEveryPrime (hc : OneAtEveryPrime c) {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hT : IsSen p (ac p c.ρ) T)
    (hψ : ∀ i, ψ i ∈ HomsKillingCusps p ⊤) (hf : HasBilinearPart p ⊤ φ ψ f) (i : Fin c.n) : T f (c.x i) = f (c.x i) := by
  have p2 := c.hyp.1.1
  have hAct := c.hyp.1.2.2.2.2.1
  obtain ⟨e, he, he1, hσe⟩ := hc.2 i
  have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
  have hen : ∀ (m : ℕ) (a : ℤ_[p]), e (Multiplicative.ofAdd (a * m)) = e (Multiplicative.ofAdd a) ^ m :=
    fun m a => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hρe : ∀ (σ : B.H0) a, c.ρ σ (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) :=
    fun σ a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq
      ((hAct.comp (continuous_const.prodMk continuous_id)).comp hec) (hec.comp (continuous_const_mul _)))
      fun m => by rw [hen, ← hσe, ← one_mul (m : ℤ_[p]), hen, he1, map_pow]
  have hio : Continuous (padicIntToComplexPadic p) := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  have hlin : ∀ a, f (e (Multiplicative.ofAdd a)) = f (c.x i) * padicIntToComplexPadic p a := fun a =>
    PadicInt.denseRange_natCast.induction_on a (isClosed_eq (hf.1.1.comp hec) (continuous_const.mul hio)) fun n => by
      rw [← one_mul (n : ℤ_[p]), hen, he1, one_mul,
        show padicIntToComplexPadic p (n : ℤ_[p]) = n from map_natCast (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι n]
      induction n with
      | zero => simpa using hf.2.1
      | succ n ih => rw [pow_succ, map_mul_cuspNormal_of_hasBilinearPart_atEveryPrime hψ hf _ (cusp_mem_cuspNormalSubgroup_atEveryPrime i), ih]; push_cast; ring
  let a' : padicInertiaSubgroup p → ℤ_[p] → ℤ_[p] := fun σ q => inertiaCyclotomicCharVal p σ * q
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main_atEveryPrime p p2 _ a'
  have n1 := FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p p2 c.F _ _ a' T T' (fun q => e (Multiplicative.ofAdd q)) B.H0 c.hyp.1.2.1
    (fun σ hσ q => by simp only [a', ac, dif_pos hσ, hρe]) hT hT' f
    ((U.poly_difference_finite_dim_atEveryPrime p _ _ _ (DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c) T hT ⊤ inferInstance (by simp) 3).1 f hf.1).1
  have h3 : (fun q : ℤ_[p] => padicIntToComplexPadic p q) ∈ Fn p a' :=
    ⟨Unit, inferInstance, inferInstance, ⊤, fun q _ => q, fun σ _ _ => inertiaCyclotomicCharVal p σ, fun _ => 1,
      ⟨isOpen_univ, CuspsJetsWeights.isContinuousPadicRep_cyclotomic_character, fun σ _ y _ => by simp [a']⟩, by funext q; simp [co]⟩
  have h4 := SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds_atEveryPrime p p2 _ a' T' hT' _ h3 ⊤ 1 (by simp) fun σ _ q => by
    rw [SenSplittingMarkedGroup.Top.inertia_smul_padicIntToComplexPadic₂, chiPow_eq, zpow_one]; exact map_mul _ _ _
  have e1 : (f ∘ fun q : ℤ_[p] => e (Multiplicative.ofAdd q)) = f (c.x i) • fun q : ℤ_[p] => padicIntToComplexPadic p q :=
    funext hlin
  have e2 := n1.2
  rw [e1, map_smul, h4] at e2
  have e3 := congrFun e2 1
  simp only [Pi.smul_apply, Function.comp_apply, he1, show padicIntToComplexPadic p 1 = 1 from map_one (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι,
    Int.cast_one, smul_eq_mul, mul_one] at e3
  exact e3.symm

end

end AbsoluteGrothendieck.InnerNilpotentPart.SurfaceGroups₂
