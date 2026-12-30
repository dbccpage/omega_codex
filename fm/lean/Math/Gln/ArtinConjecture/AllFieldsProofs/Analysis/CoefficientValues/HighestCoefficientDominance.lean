import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.Overconvergence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Fubini
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.DominantUnitDifference
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [HasQuad K]
  {A : Type} [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [CompleteSpace A] [IsUltrametricDist A]

theorem hi_dom {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] (P : Par N) (j : R →+* A)
    (bdd : ∃ M : ℝ, ∀ a, ‖j a‖ ≤ M)
    (ok : ∀ a : NormalClosureIntegers K, j (algebraMap _ R (Polynomial.C a)) = algebraMap ℂ_[p] A (a : PadicAlgCl p))
    {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) (big : ∀ σ ∈ cmType K P.s, P.big ≤ integerWeights χ σ) :
    ∃ h c, Under (doms N K P.s h) c fun x => (χ x.det : ℂ_[p])⁻¹ • j (P.hiIn R x) := by
  obtain ⟨h, c, U⟩ := P.coef_dom K j bdd ok big
  have af : Chars.Affinoid ({algHom (integerWeights χ) / χ} : Set (Chars Kˣ ℂ_[p])) :=
    ⟨fun g => ⟨_, fun _ m => (congrArg (fun ψ : Chars Kˣ ℂ_[p] => ‖(ψ g : ℂ_[p])‖) m).le⟩, fun ε hε =>
      (Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous (algHom (integerWeights χ) / χ))).tendsto 1) ε hε).mono fun g h _ m => by
        rw [m]; simpa [dist_eq_norm] using h.le⟩
  have z : ∀ ψ ∈ ({algHom (integerWeights χ) / χ} : Set (Chars Kˣ ℂ_[p])), ∀ σ ∈ cmType K P.s, wt ψ σ = 0 := fun ψ m σ _ => by
    rw [m, wt_div, alg, (isAlg_algHom _).1, (isAlg_algHom _).2, sub_self]
  obtain ⟨h', l, k⟩ := ((eventually_ge_atTop h).and (under_char (N := N) af z)).exists
  refine ⟨h', _, BoundedFunctionSets.of_eq (BoundedFunctionSets.under_doms_smul (k _ rfl) ((U _ P.isCoef_hi).under_doms_mono l)) fun x => ?_⟩
  by_cases m : x ∈ Vec.cpt K N
  · rw [Set.indicator_of_mem m, smul_smul]
    refine congrArg (· • _) ?_
    change (algHom (integerWeights χ) x.det / χ x.det).val * _ = _
    rw [Units.val_div_eq_div_val]
    field_simp
  · have : P.hiIn R x = 0 := not_not.1 fun ne => m <| Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG ((P.isCoef_hi (R := R)).support ne))
    simp [this]

theorem eq_zero_of_closure {a : A} {I : Ideal A} {k : ℕ} (h : ∀ b ∈ I, b ^ k = 0) (m : a ∈ I.closure) : a ^ k = 0 :=
  closure_minimal (fun b hb => h b hb) (isClosed_eq (continuous_pow k) continuous_const) m

variable {C : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedAlgebra C A] [IsScalarTower ℂ_[p] C A]

theorem tt_sub_mem (F : Model 𝔈 K) {s : Bool} {h h' : ℕ} {c c' : ℝ} [IsUltrametricDist C] {f : GL (Fin N) K → A} {g : GL (Fin N) K → C}
    (hf : Under (doms N K s h) c f) (hg : Under (doms N K s h') c' g) {I : Ideal A}
    (m : ∀ x, f x - algebraMap C A (g x) ∈ I.closure) (α) : tt F s f α - algebraMap C A (tt F s g α) ∈ I.closure := by
  have t := (tt_lim F hf α).sub (((continuous_algebraMap C A).tendsto _).comp (tt_lim F hg α))
  refine IsClosed.mem_of_tendsto (show IsClosed (I.closure : Set A) from isClosed_closure) t (.of_forall fun n => ?_)
  simp only [Function.comp, Finsupp.sum, map_sum, SetLike.mem_coe, ← Finset.sum_sub_distrib]
  refine sum_mem fun x _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (m x)

theorem hi_sub_mem {R R₀ : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] [CommRing R₀] [Algebra (NormalClosureIntegers K)[X] R₀] [PComplete p R₀]
    (P : Par N) (j : R →+* A) (j₀ : R₀ →+* C) (bdd : ∃ M : ℝ, ∀ a, ‖j a‖ ≤ M) (bdd₀ : ∃ M : ℝ, ∀ a, ‖j₀ a‖ ≤ M)
    (ok : ∀ a : NormalClosureIntegers K, j (algebraMap _ R (Polynomial.C a)) = algebraMap C A (j₀ (algebraMap _ R₀ (Polynomial.C a))))
    (x0 : algebraMap (NormalClosureIntegers K)[X] R₀ .X = 0) (x : GL (Fin N) K) :
    j (P.hiIn R x) - algebraMap C A (j₀ (P.hiIn R₀ x)) ∈ (Ideal.span {j (algebraMap (NormalClosureIntegers K)[X] R .X)}).closure := by
  obtain ⟨M, hM⟩ := bdd
  obtain ⟨M₀, hM₀⟩ := bdd₀
  choose Q hQ using fun e => Overconvergence.near_hi P x e
  choose a ha using fun e => pow_dvd_evalAtWeight_sub (R := R) (Overconvergence.near_hi P x) (hQ e)
  choose b hb using fun e => pow_dvd_evalAtWeight_sub (R := R₀) (Overconvergence.near_hi P x) (hQ e)
  have ha' (e) : P.hiIn R x = algebraMap _ R (Q e) + (p : R) ^ e * a e := eq_add_of_sub_eq' (ha e)
  have hb' (e) : P.hiIn R₀ x = algebraMap _ R₀ (Q e) + (p : R₀) ^ e * b e := eq_add_of_sub_eq' (hb e)
  have t : Tendsto (fun e => (p : A) ^ e * j (a e) - algebraMap C A ((p : C) ^ e * j₀ (b e))) atTop (𝓝 0) := by
    have q : Tendsto (fun e : ℕ => (p : ℂ_[p]) ^ e) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [LocalModelProperties.norm_p]; exact Pow.inv_p_lt p)
    have u₁ : Tendsto (fun e => (p : A) ^ e * j (a e)) atTop (𝓝 0) := squeeze_zero_norm (a := fun e => ‖(p : ℂ_[p]) ^ e‖ * M) (fun e => by
      rw [← map_natCast (algebraMap ℂ_[p] A), ← map_pow, ← Algebra.smul_def]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))) (by simpa using q.norm.mul_const M)
    have u₂ : Tendsto (fun e => (p : C) ^ e * j₀ (b e)) atTop (𝓝 0) := squeeze_zero_norm (a := fun e => ‖(p : ℂ_[p]) ^ e‖ * M₀) (fun e => by
      rw [← map_natCast (algebraMap ℂ_[p] C), ← map_pow, ← Algebra.smul_def]
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hM₀ _) (norm_nonneg _))) (by simpa using q.norm.mul_const M₀)
    simpa using u₁.sub (((continuous_algebraMap C A).tendsto 0).comp u₂)
  refine mem_closure_of_tendsto (b := atTop) (by simpa using (tendsto_const_nhds (x := j (P.hiIn R x) - algebraMap C A (j₀ (P.hiIn R₀ x)))).sub t)
    (.of_forall fun e => ?_)
  have split := congrArg (fun q => j (algebraMap _ R q)) (Polynomial.X_mul_divX_add (Q e))
  have split₀ := congrArg (fun q => algebraMap C A (j₀ (algebraMap _ R₀ q))) (Polynomial.X_mul_divX_add (Q e))
  simp only [map_add, map_mul, x0, zero_mul, zero_add] at split split₀
  simp only [ha' e, hb' e, map_add, map_mul, map_pow, map_natCast, SetLike.mem_coe]
  rw [← split, ← split₀, ok]
  exact Ideal.mem_span_singleton.2 ⟨j (algebraMap _ R (Q e).divX), by ring⟩

end ArtinAllFieldsProofs.AnalyticCoefficientValues.DominantUnitDifference
