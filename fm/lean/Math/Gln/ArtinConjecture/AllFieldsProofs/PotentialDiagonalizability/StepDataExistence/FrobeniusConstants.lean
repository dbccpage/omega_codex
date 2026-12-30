import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.GaloisInvariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem iterate_frobenius_prevComponent (ψ : SpecialFibreComponents E) (m : ℕ) (a : OE E) :
    (frobenius (Fl p) p)^[m] ((frobeniusInvComponent^[m] ψ) a) = ψ a := by
  induction m generalizing ψ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply' frobeniusInvComponent, Function.iterate_succ_apply]
    have h : frobenius (Fl p) p ((frobeniusInvComponent (frobeniusInvComponent^[m] ψ)) a) = (frobeniusInvComponent^[m] ψ) a := by
      show frobeniusEquiv (Fl p) p ((frobeniusEquiv (Fl p) p).symm _) = _
      exact (frobeniusEquiv (Fl p) p).apply_symm_apply _
    rw [h, ih]

theorem frob_iter_σF (g : Γ p) (m : ℕ) (x : Fl p) :
    (frobenius (Fl p) p)^[m] (σF g x) = σF g ((frobenius (Fl p) p)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, frobenius_def,
      frobenius_def, map_pow]

theorem per_fix (ψ : SpecialFibreComponents E) (a : OE E) :
    (frobenius (Fl p) p)^[Function.minimalPeriod frobeniusInvComponent ψ] (ψ a) = ψ a := by
  have h := iterate_frobenius_prevComponent ψ (Function.minimalPeriod frobeniusInvComponent ψ) a
  rwa [Function.iterate_minimalPeriod] at h

theorem untilt_alg {y : Fl p} {n : ℕ} (hn : 0 < n) (e : y ^ p ^ n = y) :
    ∃ c : Qp p, (c : ℂ_[p]) = ((PreTilt.untilt y : PadicComplexIntegers₃ p) : ℂ_[p]) := by
  set a : ℂ_[p] := ((PreTilt.untilt y : PadicComplexIntegers₃ p) : ℂ_[p]) with ha
  by_cases h0 : a = 0
  · exact ⟨0, by rw [h0]; simp⟩
  have h1 : a ^ (p ^ n - 1) = ((1 : Qp p) : ℂ_[p]) := by
    have e2 : a ^ p ^ n = a := by
      have := congrArg (fun z : Fl p => ((PreTilt.untilt z : PadicComplexIntegers₃ p) : ℂ_[p])) e
      simpa [map_pow] using this
    have hp : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have : a ^ (p ^ n - 1) * a = 1 * a := by
      rw [← pow_succ, Nat.sub_add_cancel hp, e2, one_mul]
    rw [mul_right_cancel₀ h0 this]; exact (map_one (algebraMap (Qp p) ℂ_[p])).symm
  have hne : p ^ n - 1 ≠ 0 := by
    have : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    omega
  exact BreuilKisin.FreenessAndGeneration.alg_root hne h1

theorem cst' (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) (y : Fl p) (hy : y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x)
    (hp : pi0 p y = y) : (frobenius (Fl p) p)^[Function.minimalPeriod frobeniusInvComponent ψ] y = y := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  obtain ⟨w, hw, Y1, -, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS (hWB B) (specialFibre_B B) hY
  obtain ⟨n, hn, e⟩ := exists_pow_fixed_zerothCoeff (hWB B) hw
  have h1 : pi0 p (c0 w) = c0 w := (fl1.pi0_fix _ n hn e).1
  have h2 : pi0 p B.x = 0 := pi0_small fl1 (specialFibre_B B).lt
  have ey : c0 (w + tm B.x * Y1) = c0 w := by
    rw [← hp, map_add, map_mul, coeffZero_teichmuller, map_add, map_mul, h1, h2, zero_mul, add_zero]
  rw [ey]
  set y := c0 w with hyw
  have hfix : ∀ g ∈ B.𝒦.fixingSubgroup, σF g y = y := fun g hg => (((hWB B).eq w).1 hw 0).2 g hg
  obtain ⟨c, hc⟩ := untilt_alg hn e
  have hcK : c ∈ B.𝒦 := BreuilKisin.FreenessAndGeneration.mem_K fun g hg => by
    apply coe_inj
    rw [← σC_coe, hc]
    have := congrArg (fun z : PadicComplexIntegers₃ p => (z : ℂ_[p])) (untilt_σF g y)
    rw [hfix g hg] at this
    exact this.symm
  have hc1 : ‖c‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends, hc]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (PreTilt.untilt y).2
  let c' : OE E := ⟨c, le_of_split hE.split hcK, hc1⟩
  obtain ⟨σ, hσ⟩ := j_surj ((coeffAinfFacts_holds p).step E).some ψ
  rw [j_eq] at hσ
  obtain ⟨g, hg⟩ := ext_gal σ
  have key : ψ c' = σF g y := by
    rw [hσ]
    have e3 : jS σ c' = residueDatum (σO g (PreTilt.untilt y)) := by
      show residueDatum (thO σ (algebraMap _ (IntegersTensorAinf E) c')) = _
      congr 1
      apply Subtype.ext
      show thS σ (algebraMap _ (IntegersTensorAinf E) c') = σC g ((PreTilt.untilt y : PadicComplexIntegers₃ p) : ℂ_[p])
      rw [thetaEmbedding_algebraMap, ← hc, σC_coe, hg ⟨c, le_of_split hE.split hcK⟩]
      rfl
    rw [e3, residue_galois_equivariant₃, residue_untilt, h1]
  have := per_fix ψ c'
  rw [key, frob_iter_σF] at this
  exact σF_injective g this

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
