import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.TwistedDiracCauchy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K}
  {G Λ A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedCommRing A] [NormedAlgebra ℂ_[p] A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

theorem twistedSum_dirac (hS : S.IsUniv) (hι : IsPointWithWeightVariable K ι) {h a : ℕ} (H : P.Holds F h a) :
    ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, ∀ γ, ∃ (e : ℕ → (GL (Fin N) K →₀ ℂ_[p])) (𝔡 : Set (GL (Fin N) K → ℂ_[p])) (c : ℝ),
      (∀ φ : GL (Fin N) K → Iwasawa Λ G, P.IsCoef φ →
        Tendsto (fun n => (e n).sum fun x z => z • ev ι (φ x) y.2) atTop (𝓝 (tn F P.s (fun x => ev ι (φ x) y.2) y.1 γ))) ∧
      (∀ φ ∈ P.coefs K, Tendsto (fun n => (e n).sum fun k z => z * φ k) atTop (𝓝 (tn F P.s φ y.1 γ))) ∧
      (∀ g ∈ 𝔡, ∀ x, g x ∈ CritCl.NormalClosureCoefficientField K) ∧ 0 ≤ c ∧ (∀ φ ∈ P.coefs K, Under 𝔡 c φ) ∧
      (∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ g ∈ 𝔡, ‖((e n).sum fun k z => z * g k) - (e m).sum fun k z => z * g k‖ ≤ ε) ∧
      ∃ C : ℝ, ∀ n, ∀ g ∈ 𝔡, ‖(e n).sum fun k z => z * g k‖ ≤ C := by
  have alg : ∀ᶠ y in farOn ℂ_[p] 𝔈 S P.s P.big, IsAlg y.1.χ :=
    (S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)).filter_mono inf_le_left
  filter_upwards [alg, mem_inf_of_right (mem_principal_self _)] with y al pos γ
  have hp : 2 < p := by have := (Fact.out : 7 ≤ p); omega
  have cpt : ∀ x : GL (Fin N) K, idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ K N → x ∈ Vec.cpt K N := fun x m => (BoundaryVector.isLv_ori 0 F P.o).le m
  obtain ⟨h₀, c, uc⟩ := Par.under_coef hp P (m := integerWeights y.1.χ) fun σ hσ => pos.2 σ hσ
  obtain ⟨h₁, c₁, ud⟩ := DiracSumConvergence.exists_under_twist_of_mem_mset (N := N) P.s h₀ al
  have u𝔡 : ∀ φ ∈ P.coefs K, Under (DiracSumConvergence.coefficientDominatingSet N K P.s h₀ (integerWeights y.1.χ)) c φ := by
    intro φ hφ
    refine BoundedFunctionSets.of_eq (DiracSumConvergence.under_mul (uc φ hφ) _) fun x => ?_
    obtain ⟨f, ω, rfl⟩ := hφ
    by_cases m : x ∈ Vec.cpt K N
    · rw [Set.indicator_of_mem m, mul_div_cancel₀ _ (Units.ne_zero _)]
    · rw [Set.indicator_of_notMem m, zero_mul, Par.coef, Par.cut, if_neg fun i => m (cpt x i), zero_mul]
  refine ⟨DiracSumConvergence.twistedDiracSum N P.s F y.1 γ, DiracSumConvergence.coefficientDominatingSet N K P.s h₀ (integerWeights y.1.χ), |c|, fun φ hφ => ?_, fun φ hφ => ?_,
    fun g hg x => DiracSumConvergence.apply_mem_LK_of_mem_mset hg x, ?_, fun φ hφ => (u𝔡 φ hφ).mono (le_abs_self c), fun ε hε => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hι.point.bdd
    let j : Iwasawa Λ G →+* A := hι.point.evHom y.2
    have ok : ∀ a : NormalClosureIntegers K, j (algebraMap _ (Iwasawa Λ G) (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p) := fun a => by
      rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K)[X] Λ (Iwasawa Λ G)]
      exact (ev_algebraMap (p := p) ι _ y.2).trans (hι.ok a)
    obtain ⟨h, c', u⟩ := Par.coef_dom (K := K) (P := P) j ⟨M, fun a => norm_ev_le (p := p) hM a y.2⟩ ok
      (m := fun _ => P.big) fun _ _ => le_rfl
    obtain ⟨h', c'', u'⟩ := MeasureScalarRules.under_twist (f := fun x => j (φ x)) ((Function.support_comp_subset (map_zero j) φ).trans
      (hφ.support.trans cpt)) ⟨h, c', u φ hφ⟩ al pos.2
    simp only [DiracSumConvergence.twistedDiracSum_sum]
    exact tt_lim F u' _
  · obtain ⟨f, ω, rfl⟩ := hφ
    obtain ⟨h, c', u'⟩ := BoundaryVector.IsUniformlyDominant.sm (φ := fun _ : Unit => P.coef f ω) al ⟨h₀, c, fun _ => uc _ ⟨f, ω, rfl⟩⟩
      fun _ x m => by rw [Par.coef, Par.cut, if_neg fun i => m (cpt x i), zero_mul]
    simp only [← smul_eq_mul, DiracSumConvergence.twistedDiracSum_sum]
    exact tt_lim F (u' ()) _
  · exact abs_nonneg c
  · obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε c₁
    obtain ⟨k, hk⟩ := DiracSumConvergence.twistedDiracSum_cauchy (V := ℂ_[p]) F P.s y.1 γ h₁ δ0
    exact ⟨k, fun n hn m hm g hg => (hk n hn m hm c₁ g (ud g hg)).trans lt.le⟩
  · obtain ⟨k, hk⟩ := DiracSumConvergence.twistedDiracSum_cauchy (V := ℂ_[p]) F P.s y.1 γ h₁ (ε := 1) one_pos
    choose B B0 hB using DiracSumConvergence.exists_norm_le_of_mem_mset (N := N) P.s h₀ (integerWeights y.1.χ)
    let R (n : ℕ) : ℝ := (DiracSumConvergence.twistedDiracSum N P.s F y.1 γ n).sum fun x z => ‖z‖ * B x
    have R0 (n : ℕ) : 0 ≤ R n := Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (B0 x)
    have bd (n : ℕ) : ∀ g ∈ DiracSumConvergence.coefficientDominatingSet N K P.s h₀ (integerWeights y.1.χ),
        ‖(DiracSumConvergence.twistedDiracSum N P.s F y.1 γ n).sum fun x z => z * g x‖ ≤ R n := fun g hg =>
      norm_sum_le_of_le _ fun x _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB x g hg) (norm_nonneg _))
    refine ⟨|c₁| + ∑ i ∈ Finset.range (k + 1), R i, fun n g hg => ?_⟩
    by_cases hn : n < k + 1
    · exact ((bd n g hg).trans (Finset.single_le_sum (f := R) (fun i _ => R0 i) (Finset.mem_range.2 hn))).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · refine (norm_le_norm_add_norm_sub' _ ((DiracSumConvergence.twistedDiracSum N P.s F y.1 γ k).sum fun x z => z * g x)).trans ?_
      rw [add_comm |c₁|]
      exact add_le_add ((bd k g hg).trans (Finset.single_le_sum (f := R) (fun i _ => R0 i) (Finset.mem_range.2 k.lt_succ_self)))
        (((hk n (by omega) k le_rfl c₁ g (ud g hg)).trans_eq (mul_one _)).trans (le_abs_self _))

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
