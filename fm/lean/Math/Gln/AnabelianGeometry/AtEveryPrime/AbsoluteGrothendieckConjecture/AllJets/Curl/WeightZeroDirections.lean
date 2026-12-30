import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.WeightZeroDirections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Curl.AbelianPolynomials

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open MvPolynomial
local notation "ab" => Abelianization.of

theorem exists_injective_weight_eq_zero_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ}
    {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} (hF : FirstOrderJetsCompleteCurves.Frame p ρ V H x w) {g : ℕ}
    (hg : Module.finrank ℂ_[p] (WeightHomSpan p ρ V 0) = g) : ∃ e : Fin g → Fin R, Function.Injective e ∧ ∀ k, w (e k) = 0 := by
  classical
  obtain ⟨hHo, hH0, hK, hx, ⟨-, hsp⟩, hinj, -⟩ := hF
  have hli : LinearIndependent ℂ_[p] x := Fintype.linearIndependent_iff.2 fun a ha =>
    Fintype.linearIndependent_iff.1 (MvPolynomial.linearIndependent_X (Fin R) ℂ_[p]) a (hinj _ fun v => by
      simpa [smul_eval] using congrFun ha v)
  have hle : WeightHomSpan p ρ V 0 ≤ Submodule.span ℂ_[p] (Set.range fun i : {i // w i = 0} => x i) :=
    Submodule.span_le.2 fun φ hφ => by
      obtain ⟨a, ha, rfl⟩ := FirstOrderJetsCompleteCurves.U.weightHom_eq_sum_basis_of_weight_atEveryPrime p ρ (SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p) (SenOperatorOnFunctions.Top.weightVectorIsEigenvector_holds_atEveryPrime p) (FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p) hC V hV hVo
        hHo hH0 hK (fun i => (hx i).2) hsp hli 0 φ hφ
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases h : w i = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h⟩, rfl⟩)
      · rw [ha i (by exact_mod_cast h), zero_smul]; exact zero_mem _
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range fun i : {i // w i = 0} => x i)
  have h1 := (Submodule.finrank_mono hle).trans (finrank_range_le_card _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin g) (β := {i // w i = 0}) (by simpa [hg] using h1)
  exact ⟨fun k => e k, Subtype.val_injective.comp e.injective, fun k => (e k).2⟩

theorem exists_weightZero_directions_integrable_atEveryPrime (hC : CtxAtEveryPrime p ρ) (hO : IsOpenNormalOverN V) {g : ℕ} {α β : Fin g → V} (hG : Gen p ρ V g α β) (N0 : ℕ) :
    ∃ X : Fin g → MonoidAlgebra ℂ_[p] (Abelianization V), (∀ k, X k ∈ Ideal.span (Set.range (groupAlgebraGeneratorDifference p α β))) ∧
      ∀ (k : Fin g) (j b : ℕ), j ≤ N0 → ∀ m ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow j b), ∃ n ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow (j + 1) b),
        translationAction _ _ (X k) n = m ∧ ∀ k', k' ≠ k → translationAction _ _ (X k') m = 0 → translationAction _ _ (X k') n = 0 := by
  classical
  obtain ⟨hV, hVo, hN⟩ := hO
  obtain ⟨H, R, x, w, hF⟩ := FirstOrderJetsCompleteCurves.U.frameExists_holds_atEveryPrime p H0 F ρ hC V hV hVo
  obtain ⟨e, he, hw⟩ := exists_injective_weight_eq_zero_atEveryPrime hC hV hVo hF (hG.surface₃.iso 0 (Or.inl rfl)).2
  obtain ⟨-, -, -, hx, -, hinj, hq⟩ := hF
  have lo : IsLowerSet (TotalDegreeBelow (N0 + 1)) := fun a b h ha => lt_of_le_of_lt (add_le_add h.1 h.2) ha
  choose c hc using fun i => SenOperatorOnFunctions.SenLeibnizRule.exists_sum_eval_eq_coeff p (SenOperatorOnFunctions.SenLeibnizRule.boundedExponents R N0) x hinj (Finsupp.single i 1)
  choose Y hY hY' using exists_mem_span_translationAction_eq_atEveryPrime hC hV hVo hG hN (N0 + 1)
  have key : ∀ i, ∀ m ∈ abelianBidegreePolynomials ρ V (TotalDegreeBelow (N0 + 1)), ∀ Φ : MvPolynomial (Fin R) ℂ_[p],
      (∀ v : V, m (ab v) = eval (fun i => x i v) Φ) → ∀ u : V,
      translationAction _ _ (∑ v ∈ (c i).support, c i v • Y v) m (ab u) = eval (fun i => x i u) (pderiv i Φ) := by
    intro i m hm Φ hΦ u
    have hS : ∀ m' ∈ abelianBidegreePolynomials ρ V (TotalDegreeBelow (N0 + 1)), ∀ Ψ : MvPolynomial (Fin R) ℂ_[p],
        (∀ v : V, m' (ab v) = eval (fun i => x i v) Ψ) → ∀ t ∈ Ψ.support, t ∈ SenOperatorOnFunctions.SenLeibnizRule.boundedExponents R N0 := by
      intro m' hm' Ψ hΨ t ht
      obtain ⟨Ψ', h1, h2⟩ := (hq _ _).1 hm'
      obtain rfl : Ψ = Ψ' := SenOperatorOnFunctions.SenLeibnizRule.mvPolynomial_eq_of_eval_eq p x hinj _ _ fun v => (hΨ v).symm.trans (h2 v)
      have h3 : (SenOperatorOnFunctions.exponentBidegree w t).1 + (SenOperatorOnFunctions.exponentBidegree w t).2 < N0 + 1 := h1 t ht
      rw [SenOperatorOnFunctions.SenLeibnizRule.bdeg_fst_add_snd] at h3
      exact SenOperatorOnFunctions.SenLeibnizRule.mem_boundedExponents t fun k =>
        (Finset.single_le_sum (f := fun k => t k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans h3.le
    have h1 : ∀ v : V, m (ab u * ab v) = eval (fun i => x i v) (SenOperatorOnFunctions.SenLeibnizRule.mvPolynomialTranslate (fun i => x i u) Φ) := fun v => by
      rw [mul_comm, ← map_mul, hΦ, SenOperatorOnFunctions.SenLeibnizRule.eval_mvPolynomialTranslate]
      exact congrArg (fun t => eval t Φ) (funext fun k => (hx k).2.1.2 v u)
    have h2 := hc i _ (hS _ (translationAction_mem_abelianBidegreePolynomials_atEveryPrime hC hV hVo lo (MonoidAlgebra.of _ _ (ab u)) m hm) _ fun v => by
      rw [translationAction_of, mul_comm, h1])
    have h3 := hc i (C (m (ab u))) fun t ht => SenOperatorOnFunctions.SenLeibnizRule.mem_boundedExponents t fun k => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ht)]; simp
    rw [CompatibilityTheory.MvPolynomial.coeff_C, if_neg fun h => by simpa using Finsupp.single_eq_zero.1 h.symm] at h3
    rw [← SenOperatorOnFunctions.SenLeibnizRule.coeff_single_mvPolynomialTranslate, ← h2, ← sub_zero ((c i).sum _), ← h3, map_sum, LinearMap.sum_apply, Finset.sum_apply,
      Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, LinearMap.smul_apply, hY' v m hm, Pi.smul_apply, map_sub, map_one, LinearMap.sub_apply,
      Pi.sub_apply, translationAction_of, h1, eval_C, smul_eq_mul, mul_sub]
    rfl
  refine ⟨fun k => ∑ v ∈ (c (e k)).support, c (e k) v • Y v, fun k => Submodule.sum_mem _ fun v _ =>
    Submodule.smul_of_tower_mem _ _ (hY v), fun k j b hj m hm => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := (hq _ _).1 hm
  obtain ⟨Ψ, k1, k2, k3⟩ := exists_pderiv_eq_of_mvPolynomial (e k) Φ
  obtain ⟨n, hn, hn'⟩ := exists_descend_abelianBidegreePolynomials ((hq (TotalAndWeightOneDegreeBelow (j + 1) b) _).2 ⟨Ψ, fun t ht => by
    obtain ⟨s, hs, rfl⟩ := k1 t ht
    have := h1 s hs
    rw [SenOperatorOnFunctions.SenLeibnizRule.bdeg_add_single, if_pos (hw k)]
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at this ⊢
    omega, fun v => rfl⟩)
  have up : ∀ j', j' ≤ N0 + 1 → abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow j' b) ≤ abelianBidegreePolynomials ρ V (TotalDegreeBelow (N0 + 1)) := fun j' h =>
    Submodule.comap_mono (Submodule.span_mono fun _ ⟨d, hd, hm⟩ => ⟨d, lt_of_lt_of_le hd.1 h, hm⟩)
  have hnJ := up _ (by omega) hn
  have hmJ := up _ (by omega) hm
  refine ⟨n, hn, funext_abelianization fun u => ?_, fun k' hk' h0 => funext_abelianization fun u => ?_⟩
  · rw [key _ n hnJ Ψ hn', k2]; exact (h2 u).symm
  · rw [key _ n hnJ Ψ hn', k3 _ (he.ne hk') (hinj _ fun v => by rw [← key _ m hmJ Φ h2, h0]; rfl)]
    simp

end

end AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
