import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueExpansion
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {g : ℕ} {σ : Type}

theorem formal_iff (t : σ → CharacteristicVector₂ (g + g)) (F : MP σ ℂ) :
    (∀ Ω : Mat ℂ g, Sieg Ω → MvPolynomial.eval (nul Ω ∘ t) F = 0) ↔ MvPolynomial.aeval (fun s => th (t s)) F = 0 := by
  constructor
  · intro h
    refine uniq fun z hz => ?_
    have pi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    set w : UnorderedIndexPair g → ℂ := fun p => ((16 / Real.pi : ℝ) : ℂ) * (-I * log (z p)) with hw
    have e : expCoordinates w = z := by
      funext p
      have : Real.pi * I * w p / 16 = log (z p) := by
        simp only [hw]; push_cast; field_simp; simp
      rw [expCoordinates, this, exp_log (norm_pos_iff.mp (hz p).1)]
    have s : Sieg (MatrixOfPairWeights w) := siegel_symmMatrixOfPairs fun p => by
      have := Real.log_neg (hz p).1 (hz p).2
      simp only [hw, im_ofReal_mul]
      refine mul_pos (div_pos (by norm_num) Real.pi_pos) ?_
      simpa [log_re] using this
    have := rep_aeval (fun s' => rep_th (t s') s (hasCoordinates_symmetricMatrix w)) F
    rw [e] at this
    rw [← h _ s]
    exact this
  · intro h Ω s
    obtain ⟨w, c⟩ := exists_co Ω
    have := rep_aeval (fun s' => rep_th (t s') s c) F
    rw [h] at this
    exact HasSum.unique this (by simpa using hasSum_zero)

def cut (φ : ℂ →ₗ[Qb] Qb) (F : MP σ ℂ) : MP σ Qb := ∑ d ∈ F.support, MvPolynomial.monomial d (φ (F.coeff d))

theorem coeff_cut (φ : ℂ →ₗ[Qb] Qb) (F : MP σ ℂ) (d) : (cut φ F).coeff d = φ (F.coeff d) := by
  classical
  rw [cut, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

theorem cut_hom (φ : ℂ →ₗ[Qb] Qb) {F : MP σ ℂ} {e} (h : F.IsHomogeneous e) : (cut φ F).IsHomogeneous e :=
  fun d hd => h fun k => hd (by rw [coeff_cut, k, map_zero])

theorem cut_van (t : σ → CharacteristicVector₂ (g + g)) (φ : ℂ →ₗ[Qb] Qb) {F : MP σ ℂ}
    (h : ∀ Ω : Mat ℂ g, Sieg Ω → MvPolynomial.eval (nul Ω ∘ t) F = 0) (Ω : Mat ℂ g) (s : Sieg Ω) :
    MvPolynomial.aeval (nul Ω ∘ t) (cut φ F) = 0 := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
  refine (formal_iff t _).mpr ?_ Ω s
  rw [formal_iff] at h
  have m : ∀ d : σ →₀ ℕ, ∃ c : MvPowerSeries (UnorderedIndexPair g) Qb,
      MvPowerSeries.map (algebraMap Qb ℂ) c = d.prod fun s k => th (t s) ^ k := fun d => by
    refine RingHom.mem_range.mp (prod_mem fun s _ => pow_mem ?_ _)
    exact ⟨fun d => ⟨_, th_mem (t s) d⟩, by ext d; rfl⟩
  choose c hc using m
  ext T
  have := congrArg (fun f => φ (MvPowerSeries.coeff T f)) h
  rw [F.as_sum] at this
  simp only [map_sum, MvPolynomial.aeval_monomial, ← hc, ← Algebra.smul_def, map_smul, MvPowerSeries.coeff_map,
    map_zero, smul_eq_mul] at this
  simp only [cut, map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, ← hc]
  simp only [← Algebra.smul_def, map_smul, MvPowerSeries.coeff_map, map_zero]
  simp only [smul_eq_mul, ← map_mul]
  rw [← map_sum, ← map_zero (algebraMap Qb ℂ), ← this]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_comm (F.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem cut_ne {F : MP σ ℂ} (h : F ≠ 0) : ∃ φ, cut φ F ≠ 0 := by
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero Qb hd
  exact ⟨φ, MvPolynomial.ne_zero_iff.mpr ⟨d, by rwa [coeff_cut]⟩⟩

end D
open D
theorem thetaNullRelationsSpannedByAlgebraic_holds : ThetaNullRelationsSpannedByAlgebraic := by
  classical
  intro g e F hF h
  let b := Module.Basis.ofVectorSpace Qb ℂ
  have k : F = ∑ k ∈ F.support.biUnion fun d => (b.repr (F.coeff d)).support,
      b k • MvPolynomial.map (algebraMap Qb ℂ) (cut (b.coord k) F) := by
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, coeff_cut]
    conv_lhs => rw [← b.linearCombination_repr (F.coeff d), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (s := F.support.biUnion fun d => (b.repr (F.coeff d)).support) ?_ _ (by simp)]
    · exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, smul_eq_mul, mul_comm]; rfl
    · by_cases hd : d ∈ F.support
      · exact Finset.subset_biUnion_of_mem (fun d => (b.repr (F.coeff d)).support) hd
      · simp [MvPolynomial.notMem_support_iff.mp hd]
  rw [k]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, ⟨⟨e, cut_hom _ hF⟩, cut_van id _ h⟩, rfl⟩)

end MumfordTateTateForms.LG.LevelRing
