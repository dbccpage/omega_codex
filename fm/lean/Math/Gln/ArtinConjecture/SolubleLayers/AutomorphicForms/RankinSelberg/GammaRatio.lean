import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.GammaShift
open NumberField ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
namespace ArtinSoluble.X.A12
namespace GammaRatio
variable {F : Type} [Field F] [NumberField F]

theorem one_le_prod (l : Multiset ℂ) : 1 ≤ (l.map fun z => 1 + ‖z‖).prod :=
  Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl (by simp)

theorem prod_le_cond (f : RamanujanSelberg.Form F) (τ) : ((formInfinitesimalCharacter f τ).map fun z => 1 + ‖z‖).prod ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  classical
  rw [ArtinGalois.AutomorphicAnalyticInputs.cond, ← Finset.prod_erase_mul _ _ (Finset.mem_univ τ), ← mul_assoc]
  refine le_mul_of_one_le_left (zero_le_one.trans (one_le_prod _)) (one_le_mul_of_one_le_of_one_le ?_ (Finset.one_le_prod₀ fun _ _ => one_le_prod _))
  exact finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun v =>
    one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)))

theorem one_le_cond (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := (one_le_prod _).trans (prod_le_cond f Classical.ofNonempty)

theorem le_cond {f : RamanujanSelberg.Form F} {τ z} (h : z ∈ formInfinitesimalCharacter f τ) : ‖z‖ ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  obtain ⟨l, e⟩ := Multiset.exists_cons_of_mem h
  have := prod_le_cond f τ
  rw [e, Multiset.map_cons, Multiset.prod_cons] at this
  nlinarith [one_le_prod l, norm_nonneg z]

theorem par_le [IsCMField F] (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a ε r} (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form F} {φ w hw c} (n : IsNormalizedForm f) (h : OfForm r f φ) (m : c ∈ φ.co w hw) :
    |c.2.re| ≤ 1 / 2 ∧ ‖c.2‖ + |(c.1 : ℝ)| ≤ 3 * ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  refine ⟨((T.ms a ε r L F f φ n.1 h).2.2 w hw c m).trans (sub_le_self _ (by positivity)), ?_⟩
  obtain ⟨x, y⟩ := (T.conductorInfCharCompat₂ F f n.1).2.2 a ε r L φ h w hw
  replace x := le_cond (Multiset.mem_of_le x.ge (Multiset.mem_map_of_mem _ m))
  replace y := le_cond (Multiset.mem_of_le y.ge (Multiset.mem_map_of_mem _ m))
  have u := norm_add_le_of_le x y; have v := norm_sub_le_of_le x y
  rw [add_add_sub_cancel, ← two_mul, norm_mul, Complex.norm_two] at u
  rw [add_sub_sub_cancel, add_halves, Complex.norm_intCast] at v
  linarith

theorem invLFactorComplex_le {P : ComplexParameter₅} {s : ℂ} {B : ℝ} (h : ∀ c ∈ P,
    ‖(Complex.Gammaℂ (s + c.2 + (c.1.natAbs / 2 : ℝ)))⁻¹ / (Complex.Gammaℂ (1 - (s + c.2) + (c.1.natAbs / 2 : ℝ)))⁻¹‖ ≤ B) :
    ‖invLFactorComplex P s / invLFactorComplex (dualComplex P) (1 - s)‖ ≤ B ^ P.card := by
  unfold invLFactorComplex dualComplex
  induction P using Multiset.induction with
  | empty => simp
  | cons c P ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 h
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_div_mul_comm, norm_mul, Multiset.card_cons, pow_succ', Int.natAbs_neg, ← sub_eq_add_neg, sub_sub]
    rw [Complex.ofReal_div] at a
    exact mul_le_mul a (ih b) (norm_nonneg _) ((norm_nonneg _).trans a)
end GammaRatio

theorem stirlingEstimate_holds : ArtinGalois.BaseChangeLemmaOfInputs.StirlingEstimate := GammaRatio.stirling_norm_gamma_add_bounds

theorem CGamRat_holds : ArtinGalois.BaseChangeLemmaOfInputs.CGamRat := fun T a ε r L F _ _ _ R => by
  have nr (w : InfinitePlace F) : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)
  obtain ⟨M, hM⟩ : ∃ M, R * R * Fintype.card (InfinitePlace F) = M := ⟨_, rfl⟩
  refine ⟨8 * M, fun σ σ1 => ?_⟩
  obtain ⟨N, lo, hi⟩ : ∃ N : ℕ, σ + 2 ≤ N ∧ N < σ + 2 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  obtain ⟨C, C1, rat⟩ := GammaRatio.ratio (N := N) (by linarith)
  refine ⟨(C * (N + 7) ^ (2 * N)) ^ M, fun f g η η' nf ng lf lg ⟨φ, ψ, ψ', hf, hg, du, ten⟩ d => ⟨?_, fun s s0 s1 => ?_⟩⟩
  · rw [epsilonInfinite, norm_prod]
    refine Finset.prod_eq_one fun w _ => ?_
    rw [dif_neg (nr w)]
    exact Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) _ (by simp +contextual) norm_one (Multiset.forall_mem_map_iff.2 (by simp))
  have f1 := GammaRatio.one_le_cond f; have g1 := GammaRatio.one_le_cond g
  have t1 : 1 ≤ 2 + ‖s - 1‖ := by linarith [norm_nonneg (s - 1)]
  generalize e : ArtinGalois.AutomorphicAnalyticInputs.cond f * ArtinGalois.AutomorphicAnalyticInputs.cond g * (2 + ‖s - 1‖) = Q
  obtain ⟨qf, qg, qs⟩ : ArtinGalois.AutomorphicAnalyticInputs.cond f * 1 * 1 ≤ Q ∧ 1 * ArtinGalois.AutomorphicAnalyticInputs.cond g * 1 ≤ Q ∧ 1 * 1 * (2 + ‖s - 1‖) ≤ Q := by
    rw [← e]; refine ⟨?_, ?_, ?_⟩ <;> gcongr
  have Q1 : 1 ≤ Q := by linarith
  have NQ := le_mul_of_one_le_right N.cast_nonneg Q1
  trans ∏ _ : InfinitePlace F, (C * ((N + 7) * Q) ^ (2 * N)) ^ (R * R); swap
  · rw [Finset.prod_const, Finset.card_univ, ← pow_mul, hM, mul_pow _ Q, ← mul_assoc, mul_pow, ← pow_mul, ← Real.rpow_natCast Q]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le Q1 ?_) (by positivity)
    push_cast; linarith [mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ 4 * σ by linarith) M.cast_nonneg]
  rw [invLFactorInfinite, invLFactorInfinite, ← Finset.prod_div_distrib, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [dif_neg (nr w), dif_neg (nr w), d.snd.2.2, ten.2.2, du.snd.2.2]
  refine (GammaRatio.invLFactorComplex_le fun c m => ?_).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ (by linarith))) ?_); swap
  · simpa [tensorComplex, dualComplex, Fam.dimC, ← hf.fst, ← hg.fst] using Nat.mul_le_mul lf lg
  simp only [tensorComplex, dualComplex, Multiset.map_map, Multiset.mem_bind, Multiset.mem_map] at m
  obtain ⟨x, mx, y, my, rfl⟩ := m
  have ⟨⟨_, _⟩, _⟩ := (GammaRatio.par_le T L nf hf mx).imp_left abs_le.1
  have ⟨⟨_, _⟩, _⟩ := (GammaRatio.par_le T L ng hg my).imp_left abs_le.1
  refine rat _ _ _ (by simp; linarith) (by simp; linarith) (by positivity) ?_
  simp only [Function.comp, ← sub_eq_add_neg, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  linarith [norm_add_le s (x.2 - y.2), norm_sub_le x.2 y.2, abs_sub (x.1 : ℝ) y.1, abs_nonneg ((x.1 : ℝ) - y.1), norm_sub_norm_le s 1, norm_one (α := ℂ)]

end ArtinSoluble.X.A12
