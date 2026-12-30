import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.PolynomialDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.BinomialCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DifferenceEquations.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.PadicIntegerLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussFieldAbelConverse AbsoluteGrothendieck.SenOperatorOnFunctions.DifferenceEquations
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_mvPolynomial_antiderivative {K : Type} [Field K] [CharZero K] {X : Type} {h : ℕ} {x : Fin h → X → K} (u : Fin h) {j : ℕ}
    {g : X → K} (hg : g ∈ polynomialFunctions₂ x j) : ∃ Ψ : MvPolynomial (Fin h) K, (∀ t ∈ Ψ.support, t.degree < j + 1) ∧
      ∀ v, MvPolynomial.eval (fun i => x i v) (MvPolynomial.pderiv u Ψ) = g v := by
  classical
  obtain ⟨Φ, h1, h2⟩ := hg
  refine ⟨∑ s ∈ Φ.support, MvPolynomial.monomial (s + Finsupp.single u 1) (Φ.coeff s / (s u + 1)),
    fun t ht => ?_, fun v => ?_⟩
  · obtain ⟨s, hs, ht⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)]
    have := h1 s hs
    simp only [map_add, Finsupp.degree_single]; omega
  · rw [h2]
    congr 1
    rw [map_sum]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans Φ.as_sum.symm
    rw [MvPolynomial.pderiv_monomial, add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.cast_add_one, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero _)]

theorem continuous_coeffFunctional_comp {h j : ℕ} {ψ : padicIntMvPowerSeries p h → ℂ_[p]} (hψ : ψ ∈ lowOrderCoeffSpan p h j) {X : Type} [TopologicalSpace X]
    (G : X → padicIntMvPowerSeries p h) (hG : ∀ k, IsLocallyConstant fun x => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (G x)) :
    Continuous fun x => ψ (G x) := by
  induction hψ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨I, -, rfl⟩ := h
    simp only [← Ch.rankOneBaseCp_iota]
    exact (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (cont_of_mod _ (coeff_lc G hG I))
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} {R : ℕ} {b : Fin R → V}

theorem eq_of_basis_differences_eq (hden : ∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * b r ∈ K) → K = Set.univ)
    {f g : V → ℂ_[p]} (hf : Continuous f) (hg : Continuous g) (h1 : f 1 = g 1)
    (hb : ∀ v r, f (v * b r) - f v = g (v * b r) - g v) (v : V) : f v = g v :=
  (hden {v | f v = g v} (isClosed_eq hf hg) h1 fun v hv r => by
    have := hb v r
    rw [show f v = g v from hv] at this
    exact sub_left_inj.1 this).ge (Set.mem_univ v)

variable {h k : ℕ} {x : Fin h → V → ℂ_[p]} {ab : F → Fin k → ℤ_[p]} {D : F → Fin R → padicIntMvPowerSeries p k}
  (hQ : ∀ j, polynomialFunctions₂ x j = polynomialFunctions₂ (fun i (v : V) => zc p (ab v i)) j)
  (h1 : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y) (h2 : ∀ r, D (b r : F) = Pi.single r 1)
  (h3 : ∀ (n : ℕ) (i : Fin R), IsLocallyConstant fun y : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p k ^ n) (D (y : F) i))
  (h4 : D 1 = 0)
include hQ h1 h2 h3 h4

theorem exists_function_with_basis_differences {j : ℕ} (u : Fin R → V → ℂ_[p]) (hu : ∀ r, u r ∈ polynomialFunctions₂ x j) :
    ∃ (ψ : Fin R → padicIntMvPowerSeries p k → ℂ_[p]) (g : V → ℂ_[p]), (∀ r, ψ r ∈ lowOrderCoeffSpan p k j) ∧
      (∀ v, g v = ∑ r, ψ r (D v r)) ∧ Continuous g ∧ g 1 = 0 ∧
      (∀ y, (fun v => g (v * y) - g v) ∈ polynomialFunctions₂ x j) ∧ ∀ v r, g (v * b r) - g v = u r v := by
  classical
  choose ψ hψ hψu using fun r => moduleJet_Q_bin (fun v : V => ab v) j (hQ j ▸ hu r)
  have h0 : ∀ r, ψ r 0 = 0 := fun r => by simpa using coeffFunctional_map_add (hψ r) 0 0
  have hd : ∀ v y : V, ∑ r, ψ r (D (v * y : V) r) - ∑ r, ψ r (D v r) = ∑ r, ψ r (th p (ab v) * D y r) := by
    intro v y
    simp only [Subgroup.coe_mul, h1 v v.2 y y.2, Pi.add_apply, coeffFunctional_map_add (hψ _), Finset.sum_add_distrib,
      add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]
  refine ⟨ψ, fun v => ∑ r, ψ r (D v r), hψ, fun _ => rfl,
    continuous_finsetSum _ fun r _ => continuous_coeffFunctional_comp (hψ r) _ fun n => h3 n r, by simp [h4, h0], fun y => ?_,
    fun v r => ?_⟩
  · simp only [hd]
    rw [hQ, show (fun v : V => ∑ r, ψ r (th p (ab v) * D y r)) = ∑ r, fun v : V => ψ r (th p (ab v) * D y r) from
      funext fun v => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun r _ => coeffFunctional_th_mul_mem_polynomials _ (hψ r) _
  · rw [hd, h2, Finset.sum_eq_single r (fun s _ hs => by simp [hs, h0]) (by simp), ← hψu r]
    simp

variable (hden : ∀ K : Set V, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * b r ∈ K) → K = Set.univ)
include hden

theorem exists_eq_sum_coeff_foxDerivative {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ polynomialDifferenceFunctions x j) :
    ∃ ψ : Fin R → padicIntMvPowerSeries p k → ℂ_[p], (∀ r, ψ r ∈ lowOrderCoeffSpan p k j) ∧ ∀ v : V, f v = ∑ r, ψ r (D v r) := by
  obtain ⟨ψ, g, hψ, hg, hc, hg1, -, hb⟩ := exists_function_with_basis_differences hQ h1 h2 h3 h4 _ fun r => hf.2.2 (b r)
  exact ⟨ψ, hψ, fun v => (eq_of_basis_differences_eq hden (f := fun v : V => f v) (hf.1.comp continuous_subtype_val) hc
    (hf.2.1.trans hg1.symm) (fun v r => (hb v r).symm) v).trans (hg v)⟩

theorem differenceCoeff_single_surjective (hVn : V.Normal) (hVo : IsOpen (V : Set F)) (hx : ∀ i, isContinuousHomToCp p V (x i))
    {lam : (V → ℂ_[p]) →ₗ[ℂ_[p]] MvPolynomial (Fin h) ℂ_[p]}
    (hl : ∀ Φ, lam (fun v => MvPolynomial.eval (fun i => x i v) Φ) = Φ) (u : Fin h) (j : ℕ) (f : F → ℂ_[p])
    (hf : f ∈ polynomialDifferenceFunctions x j) : ∃ f' ∈ polynomialDifferenceFunctions x (j + 1), differenceCoeff lam (Finsupp.single u 1) f' = f := by
  choose Ψ hΨ hΨe using fun y => exists_mvPolynomial_antiderivative u (hf.2.2 y)
  have hm : ∀ y, (fun v => MvPolynomial.eval (fun i => x i v) (Ψ y)) ∈ polynomialFunctions₂ x (j + 1) :=
    fun y => ⟨Ψ y, hΨ y, fun _ => rfl⟩
  obtain ⟨-, g, -, -, hc, hg1, hgQ, hb⟩ := exists_function_with_basis_differences hQ h1 h2 h3 h4 _ fun r => hm (b r)
  set f' := int_h p V g fun q v => MvPolynomial.eval (fun i => x i v) (Ψ q.out) with hf'
  have hout : ∀ y ∉ V, (QuotientGroup.mk y : F ⧸ V).out ∉ V := fun y hy h =>
    hy (by simpa using V.mul_mem (int_mem_out hVn y) h)
  have hE : f' ∈ polynomialDifferenceFunctions x (j + 1) := by
    refine ⟨int_h_cont p hVn hVo _ _ hc fun q => continuous_of_mem_polynomialFunctions hx (hm _), (int_h_mem p _ _ 1).trans hg1, fun y => ?_⟩
    by_cases hy : y ∈ V
    · exact (int_h_r p g _ ⟨y, hy⟩).symm ▸ hgQ _
    · have e := translateDifference_mul p V f' ⟨_, int_mem_out hVn y⟩ (QuotientGroup.mk y : F ⧸ V).out
      rw [inv_mul_cancel_right, int_h_q p hVn _ _ _ (hout y hy), int_h_r] at e
      rw [e]
      refine add_mem ?_ (hgQ _)
      have := polynomialFunctions_translate (fun i => (hx i).2) ⟨_, int_mem_out hVn y⟩ _ _ (hm (QuotientGroup.mk y : F ⧸ V).out)
      simpa only [(hx _).2, add_comm] using this
  have hL := differenceCoeff_single_mem hl hx j f' hE u
  have hV : ∀ v : V, differenceCoeff lam (Finsupp.single u 1) f' v = f v :=
    eq_of_basis_differences_eq hden (hL.1.comp continuous_subtype_val) (hf.1.comp continuous_subtype_val)
      (hL.2.1.trans hf.2.1.symm) fun v r =>
      (L_sh hl hx hE (fun w => (congrFun (int_h_r p g _ (b r)) w).trans (hb w r)) u v).trans (hΨe _ v)
  refine ⟨f', hE, funext fun y => ?_⟩
  by_cases hy : y ∈ V
  · exact hV ⟨y, hy⟩
  · have := (L_sh hl hx hE (fun w => congrFun (int_h_q p hVn g _ _ (hout y hy)) w) u
      ⟨_, int_mem_out hVn y⟩).trans (hΨe _ _)
    simp only [dy, hV ⟨_, int_mem_out hVn y⟩, inv_mul_cancel_right] at this
    exact sub_left_inj.1 this

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
