import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.ContinuousPrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.CuspDifference

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_commutator_cocycle_add_sum_cusp_eq_zero {G K : Type} [Group G] [Field K] {g m : ℕ} (α β : Fin g → G) (x : Fin m → G) (hm : m = 1)
    (hr : rel α β x = 1) (f : G → K) (c : G → G → K) (hf : ∀ u v, f (u * v) = f u + f v + c u v)
    (hc : ∀ u u' v, c (u * u') v = c u v + c u' v) :
    ∑ i, (c (α i) (β i) - c (β i) (α i)) + ∑ i, f (x i) = 0 := by
  subst hm
  have c1 : ∀ v, c 1 v = 0 := fun v => by simpa using hc 1 1 v
  have f1 : f 1 = 0 := by have := hf 1 1; rw [c1, mul_one] at this; linear_combination -this
  have cm : ∀ a b v, c (a * b * a⁻¹ * b⁻¹) v = 0 := fun a b v => by
    have h1 := hc a a⁻¹ v
    have h2 := hc b b⁻¹ v
    rw [mul_inv_cancel, c1] at h1 h2
    rw [hc, hc, hc]
    linear_combination -h1 - h2
  have fm : ∀ a b, f (a * b * a⁻¹ * b⁻¹) = c a b - c b a := fun a b => by
    have h1 := hf (a * b * a⁻¹ * b⁻¹) (b * a)
    rw [cm, show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, hf a b, hf b a] at h1
    linear_combination -h1
  have pr : ∀ l : List G, (∀ u ∈ l, ∀ v, c u v = 0) → ∀ z, f (l.prod * z) = (l.map f).sum + f z := by
    intro l
    induction l with
    | nil => intro _ z; simp
    | cons a l ih =>
      intro h z
      rw [List.prod_cons, mul_assoc, hf, ih (fun u hu => h u (by simp [hu])), h a (by simp)]
      simp [add_assoc]
  have := pr (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) (fun u hu v => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    exact cm _ _ v) (List.ofFn x).prod
  rw [show _ * _ = (1 : G) from hr, f1, List.map_ofFn, List.sum_ofFn] at this
  simp only [Function.comp_apply, fm] at this
  simpa using this.symm

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

theorem exists_continuous_coboundary_eq_cocycle (hC : FirstOrderJetsCompleteCurves.Ctx p ρ) (c : F → F → ℂ_[p]) (h1 : ∀ v, Continuous fun u => c u v)
    (h2 : ∀ u, Continuous (c u)) (h3 : ∀ u, c u 1 = 0)
    (h5 : ∀ u v w, c (u * v) w + c u v = c u (v * w) + c v w) :
    ∃ f : F → ℂ_[p], Continuous f ∧ f 1 = 0 ∧ ∀ u v, f (u * v) - f u - f v = c u v := by
  obtain ⟨R, b, hb⟩ := hC.1.2.2.2.1
  obtain ⟨f, hf, f1, hr⟩ := JetDuality₂.continuousPrescribedDifferences_holds F R b hC.1.2.2.1 hb (fun r w => c w (b r)) fun r => h1 _
  refine ⟨f, hf, f1, fun u v => ?_⟩
  have := (MagnusCoordinates.magnusExpansion_holds₂ p F R b hC.1.2.2.1 hb).1 {v | f (u * v) - f u - f v = c u v}
    (isClosed_eq (by fun_prop) (h2 u)) (by simp [f1, h3]) fun v hv r => by
      have a := hr r (u * v)
      have a' := hr r v
      rw [Set.mem_setOf_eq] at hv ⊢
      rw [← mul_assoc]
      linear_combination a - a' + hv + h5 u v (b r)
  exact (this ▸ Set.mem_univ v : v ∈ {v | f (u * v) - f u - f v = c u v})

omit [CompactSpace F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem derivative_apply_cusp (hp : p ≠ 2) (hH : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hAct : isJointlyContinuousAction p H0 F ρ)
    (hT : IsSen p (ac p ρ) T) {x : F} (hx : AtCusp p ρ x) {f : F → ℂ_[p]} (hf : f ∈ Fn p (ac p ρ))
    (hc : Continuous f) (h : ∀ n : ℕ, f (x ^ n) = n * f x) : T f x = f x := by
  obtain ⟨e, he, he1, hσe⟩ := hx
  have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
  have hen : ∀ (m : ℕ) (a : ℤ_[p]), e (Multiplicative.ofAdd (a * m)) = e (Multiplicative.ofAdd a) ^ m :=
    fun m a => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hρe : ∀ (σ : H0) a, ρ σ (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) :=
    fun σ a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq
      ((hAct.comp (continuous_const.prodMk continuous_id)).comp hec) (hec.comp (continuous_const_mul _)))
      fun m => by rw [hen, ← hσe, ← one_mul (m : ℤ_[p]), hen, he1, map_pow]
  have hio : Continuous (padicIntToComplexPadic p) := (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont
  have hlin : ∀ a, f (e (Multiplicative.ofAdd a)) = f x * padicIntToComplexPadic p a := fun a =>
    PadicInt.denseRange_natCast.induction_on a (isClosed_eq (hc.comp hec) (continuous_const.mul hio)) fun n => by
      rw [← one_mul (n : ℤ_[p]), hen, he1, one_mul,
        show padicIntToComplexPadic p (n : ℤ_[p]) = n from map_natCast (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι n, h, mul_comm]
  let a' : padicInertiaSubgroup p → ℤ_[p] → ℤ_[p] := fun σ q => inertiaCyclotomicCharVal p σ * q
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p hp _ a'
  have n1 := FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp F _ _ a' T T' (fun q => e (Multiplicative.ofAdd q)) H0 hH (fun σ hσ q => by
    simp only [a', ac, dif_pos hσ, hρe]) hT hT' f hf
  have h3 : (fun q : ℤ_[p] => padicIntToComplexPadic p q) ∈ Fn p a' :=
    ⟨Unit, inferInstance, inferInstance, ⊤, fun q _ => q, fun σ _ _ => inertiaCyclotomicCharVal p σ, fun _ => 1,
      ⟨isOpen_univ, CuspsJetsWeights.isContinuousPadicRep_cyclotomic_character, fun σ _ y _ => by simp [a']⟩, by funext q; simp [co]⟩
  have h4 := Top.weightVectorIsEigenvector_holds p hp _ a' T' hT' _ h3 ⊤ 1 (by simp) fun σ _ q => by
    rw [SenSplittingMarkedGroup.Top.inertia_smul_padicIntToComplexPadic₂, chiPow_eq, zpow_one]; exact map_mul _ _ _
  have e1 : (f ∘ fun q : ℤ_[p] => e (Multiplicative.ofAdd q)) = f x • fun q : ℤ_[p] => padicIntToComplexPadic p q :=
    funext fun q => hlin q
  have e2 := congrFun n1.2 1
  rw [e1, map_smul, h4] at e2
  simp only [Pi.smul_apply, Function.comp_apply, he1, show padicIntToComplexPadic p 1 = 1 from map_one (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι,
    Int.cast_one, smul_eq_mul, mul_one] at e2
  exact e2.symm

end
end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
