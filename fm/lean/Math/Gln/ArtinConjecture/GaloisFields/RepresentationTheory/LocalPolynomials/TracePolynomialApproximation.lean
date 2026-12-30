import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.LocalMeanOne
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LocalPolynomialMean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.MatchedMeanOne

theorem appr_mul {n : ℕ} {sp : Prop} {F G : grp n sp → ℂ} (hF : Appr F) (hG : Appr G)
    (M : ℝ) (hFM : ∀ g, ‖F g‖ ≤ M) (hGM : ∀ g, ‖G g‖ ≤ M) : Appr fun g => F g * G g := by
  intro ε hε
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hFM 1)
  set δ := min 1 (ε / (2 * M + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * M + 1) ≤ ε := by
    have := min_le_right 1 (ε / (2 * M + 1)); rw [← hδ] at this
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨P, hP, hPF⟩ := hF δ hδ0
  obtain ⟨Q, hQ, hQG⟩ := hG δ hδ0
  refine ⟨P * Q, Subalgebra.mul_mem _ hP hQ, fun g => ?_⟩
  have hQb : ‖Q g‖ ≤ M + 1 := by
    have h1 := hQG g
    have h2 : ‖Q g‖ ≤ ‖G g‖ + ‖G g - Q g‖ := by
      calc ‖Q g‖ = ‖G g - (G g - Q g)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith [hGM g]
  have e : F g * G g - (P * Q) g = F g * (G g - Q g) + (F g - P g) * Q g := by
    simp only [Pi.mul_apply]; ring
  rw [e]
  calc ‖F g * (G g - Q g) + (F g - P g) * Q g‖ ≤ M * δ + δ * (M + 1) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact mul_le_mul (hFM g) (hQG g) (norm_nonneg _) hM0
        · exact mul_le_mul (hPF g) hQb (norm_nonneg _) hδ0.le
    _ = δ * (2 * M + 1) := by ring
    _ ≤ ε := hδ2

theorem conj_mem_tracePolynomials {n : ℕ} {sp : Prop} {P : grp n sp → ℂ} (hP : P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) :
    (fun g => conj (P g)) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := by
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl | rfl⟩ := hx
    · exact Algebra.subset_adjoin ⟨m, Or.inr (by funext g; rfl)⟩
    · have : (fun g : grp n sp => conj (star (g.val.val ^ m).trace)) = fun g => (g.val.val ^ m).trace := by
        funext g; simp [Complex.star_def]
      rw [this]; exact Algebra.subset_adjoin ⟨m, Or.inl rfl⟩
  | algebraMap r =>
    have : (fun g : grp n sp => conj ((algebraMap ℂ (grp n sp → ℂ) r) g)) = algebraMap ℂ _ (conj r) := by
      funext g; simp
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    have : (fun g : grp n sp => conj ((x + y) g)) = (fun g => conj (x g)) + fun g => conj (y g) := by
      funext g; simp
    rw [this]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    have : (fun g : grp n sp => conj ((x * y) g)) = (fun g => conj (x g)) * fun g => conj (y g) := by
      funext g; simp
    rw [this]; exact Subalgebra.mul_mem _ hx hy

theorem lmono_mem_tracePolynomials (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) :
    localMonomial n sp ζ ν ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := by
  have e : localMonomial n sp ζ ν = ∏ sk ∈ ν.support, (LocalSideVariable n sp ζ sk.1 sk.2) ^ (ν sk) := by
    funext g; simp [localMonomial, Finsupp.prod, Finset.prod_apply]
  rw [e]
  refine Subalgebra.prod_mem _ fun sk _ => Subalgebra.pow_mem _ ?_ _
  have := const_mul_localTerm_mem_tracePolynomials (n := n) ζ sk.1 sk.2 1
  simpa using this

theorem mem_tracePolynomials_of_mem_locPoly {n : ℕ} {sp : Prop} {ζ : ℂ} {e : ℕ} {h : grp n sp → ℂ} (hh : h ∈ LocPoly n sp ζ e) :
    h ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := by
  have : LocPoly n sp ζ e ≤ Subalgebra.toSubmodule (ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, -, rfl⟩
    exact lmono_mem_tracePolynomials n sp ζ ν
  exact this hh

theorem localFactorOnLocalGroup_approx_and_bounded {n : ℕ} {sp : Prop} (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c : PlaceSide sp → ℕ+ → ℂ)
    (hsumm : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖) :
    Appr (LocalFactorOnLocalGroup n sp ζ c) ∧ ∃ M : ℝ, ∀ g, ‖LocalFactorOnLocalGroup n sp ζ c g‖ ≤ M := by
  set b : PlaceSide sp × ℕ+ → ℝ := fun sk => ‖c sk.1 sk.2‖ * (2 * n + 2) with hb
  have hbs : Summable b := hsumm.mul_right _
  set u : PlaceSide sp × ℕ+ → grp n sp → ℂ := fun sk g => c sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 g with hu
  have hum : ∀ sk, u sk ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := fun sk => const_mul_localTerm_mem_tracePolynomials ζ sk.1 sk.2 _
  have hub : ∀ sk g, ‖u sk g‖ ≤ b sk := fun sk g => by
    simp only [hu, hb, norm_mul]
    exact mul_le_mul_of_nonneg_left (ArtinGaloisProofs.LocalTraceVariables.norm_PLX_le n sp ζ hζ _ _ g) (norm_nonneg _)
  have hE := appr_tsum u hum b hbs hub
  set Q : ℂ := ∑' sk : PlaceSide sp × ℕ+, c sk.1 sk.2 * c (ConjugateSide sk.1) sk.2 with hQ
  have hEb : ∀ g, ‖∑' sk, u sk g‖ ≤ ∑' sk, b sk := fun g => tsum_of_norm_bounded hbs.hasSum fun sk => hub sk g
  have hM : ∀ g, ‖(fun g => ∑' sk, u sk g) g - Q / 2‖ ≤ ∑' sk, b sk + ‖Q / 2‖ := fun g =>
    (norm_sub_le _ _).trans (add_le_add (hEb g) le_rfl)
  have hA := appr_exp (appr_sub_const hE (Q / 2)) _ hM
  have e : LocalFactorOnLocalGroup n sp ζ c = fun g => exp ((fun g => ∑' sk, u sk g) g - Q / 2) := by
    funext g; unfold LocalFactorOnLocalGroup; rfl
  refine ⟨e ▸ hA, Real.exp (∑' sk, b sk + ‖Q / 2‖), fun g => ?_⟩
  rw [e]
  exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hM g))

end ArtinGaloisProofs.a12_l7n_triv7
