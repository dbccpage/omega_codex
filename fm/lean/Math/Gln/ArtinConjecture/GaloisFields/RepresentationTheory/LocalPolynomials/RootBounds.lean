import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.InertMeanSquare
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

theorem norm_root {q : ℕ} (hq : 2 ≤ q) (β w : ℂ) (t : ℝ) (hβ : ‖β‖ ≤ (q : ℝ) ^ (-t)) :
    ‖β * (q : ℂ) ^ (-w)‖ ≤ (q : ℝ) ^ (-t - w.re) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [norm_mul, norm_natCast_cpow_of_pos (by omega), neg_re, Real.rpow_sub hq0, div_eq_mul_inv,
    ← Real.rpow_neg hq0.le]
  exact mul_le_mul_of_nonneg_right hβ (Real.rpow_nonneg hq0.le _)

theorem norm_paddedShiftedRoots_le {ι : Type} [Fintype ι] (n q : ℕ) (hq : 2 ≤ q) (M : ι → Multiset ℂ) (w : ι → ℂ) (t c : ℝ)
    (hM : ∀ j, ∀ β ∈ M j, ‖β‖ ≤ (q : ℝ) ^ (-t)) (hw : ∀ j, -t - (-(w j)).re ≤ c) (i : Fin n) :
    ‖paddedShiftedRoots n M (q : ℂ) w i‖ ≤ (q : ℝ) ^ c := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  rcases paddedShiftedRoots_eq_zero_or_exists n M (q : ℂ) w i with h | ⟨j, β, hβ, h⟩
  · rw [h, norm_zero]; exact Real.rpow_nonneg (by linarith) _
  · rw [h]
    have := norm_root hq β (-(w j)) t (hM j β hβ)
    rw [neg_neg] at this
    exact this.trans (Real.rpow_le_rpow_of_exponent_le hq1 (hw j))

theorem rpow_lt_one' {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : c < 0) : (q : ℝ) ^ c < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < q)) hc

theorem rpow_le_two {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : c ≤ 0) : (q : ℝ) ^ c ≤ (2 : ℝ) ^ c :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hq) hc

theorem prod_up {n : ℕ} (u v : Fin n → ℂ) (h : ∀ i j, ‖u i * v j‖ ≤ 1) :
    ‖∏ i, ∏ j, (1 - u i * v j)‖ ≤ 2 ^ (n * n) := by
  rw [norm_prod]
  calc ∏ i, ‖∏ j, (1 - u i * v j)‖ ≤ ∏ _i : Fin n, (2 : ℝ) ^ n := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => by
          rw [norm_prod]
          calc ∏ j, ‖1 - u i * v j‖ ≤ ∏ _j : Fin n, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                fun j _ => (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h i j])
            _ = 2 ^ n := by simp
    _ = 2 ^ (n * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem prod_low {ι : Type} (s : Finset ι) (w : ι → ℂ) (ε : ℝ) (hε : ε < 1) (hw : ∀ i ∈ s, ‖w i‖ ≤ ε) :
    (1 - ε) ^ s.card ≤ ‖∏ i ∈ s, (1 - w i)‖ := by
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun i hi => by
    have := norm_sub_norm_le (1 : ℂ) (w i)
    rw [norm_one] at this; linarith [hw i hi]

theorem pow_le_norm_prod_prod_one_sub_mul {n : ℕ} (u v : Fin n → ℂ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ i j, ‖u i * v j‖ ≤ ε) :
    (1 - ε) ^ (n * n) ≤ ‖∏ i, ∏ j, (1 - u i * v j)‖ := by
  have hc : ((1 - ε) ^ n) ^ n = ∏ _i : Fin n, (1 - ε) ^ n := by simp [Finset.prod_const]
  rw [norm_prod, pow_mul, hc]
  have h1 : 0 ≤ 1 - ε := by linarith
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg h1 _) fun i _ => by
    have := prod_low Finset.univ (fun j => u i * v j) ε hε fun j _ => h i j
    simpa using this

theorem pow_le_norm_prod_Ioi_one_sub_mul {n : ℕ} (u : Fin n → ℂ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ i j, ‖u i * u j‖ ≤ ε) :
    (1 - ε) ^ (n * n) ≤ ‖∏ i, ∏ j ∈ Ioi i, (1 - u i * u j)‖ := by
  have hc : ((1 - ε) ^ n) ^ n = ∏ _i : Fin n, (1 - ε) ^ n := by simp [Finset.prod_const]
  rw [norm_prod, pow_mul, hc]
  have h1 : 0 ≤ 1 - ε := by linarith
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg h1 _) fun i _ => by
    have := prod_low (Ioi i) (fun j => u i * u j) ε hε fun j _ => h i j
    refine le_trans ?_ this
    exact pow_le_pow_of_le_one h1 (by linarith) (by simpa using Finset.card_le_univ (Ioi i))

theorem th_pos' (R : ℕ) : 0 < ArtinGalois.AsaiFamilyMasses.th R := by unfold ArtinGalois.AsaiFamilyMasses.th; positivity

theorem th_gap (R : ℕ) : ArtinGalois.AsaiFamilyMasses.th R / 8 < ArtinGalois.AsaiFamilyMasses.th (2 * R) := by
  unfold ArtinGalois.AsaiFamilyMasses.th
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast; nlinarith

theorem roots_bd {sp : Prop} {m m' : ℕ} (n q R : ℕ) (hq : 2 ≤ q) (A : Fin m → PlaceSide sp → Multiset ℂ)
    (B : Fin m' → PlaceSide sp → Multiset ℂ)
    (hα : ∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-ArtinGalois.AsaiFamilyMasses.th R))
    (hβ : ∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-ArtinGalois.AsaiFamilyMasses.th (2 * R)))
    (σ : ℝ) (z : (Fin m → ℂ) × (Fin m' → ℂ)) (hz : ArtinGalois.AsaiFamilyMasses.Reg (ArtinGalois.AsaiFamilyMasses.th R) σ z) (s : PlaceSide sp) (i : Fin n) :
    ‖yB n q B z s i‖ ≤ (q : ℝ) ^ (σ - (ArtinGalois.AsaiFamilyMasses.th (2 * R) - ArtinGalois.AsaiFamilyMasses.th R / 8)) ∧
      ‖xA n q A z s i‖ ≤ (q : ℝ) ^ (-σ - 7 * ArtinGalois.AsaiFamilyMasses.th R / 8) := by
  obtain ⟨h1, h2⟩ := hz
  constructor
  · refine norm_paddedShiftedRoots_le n q hq (fun j => B j s) (fun j => -z.2 j) _ _ (fun j => hβ j s) (fun j => ?_) i
    have := h2 j
    simp only [neg_neg]; linarith
  · refine norm_paddedShiftedRoots_le n q hq (fun a => A a s) (fun a => -z.1 a) _ _ (fun a => hα a s) (fun a => ?_) i
    have := (abs_lt.1 (h1 a)).1
    simp only [neg_neg]; linarith

end ArtinGaloisProofs.a12_l7n_triv7

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGaloisProofs.a12_l7n_triv7
  ArtinGaloisProofs.MatchedMeanOne

set_option maxHeartbeats 800000 in
theorem localPolynomialMeanContinuation_holds : LocalPolynomialMeanContinuation := by
  intro hSU hSp R
  refine ⟨2 * R, fun n hn => ?_⟩
  obtain ⟨K1, K10, hK1⟩ := continuedMeanSU_bd n
  obtain ⟨K2, K20, hK2⟩ := sum_norm_sq_inertExpansion_le n
  set δ1 : ℝ := th (2 * R) - th R / 8 with hδ1
  set δ2 : ℝ := 7 * th R / 8 with hδ2
  have hδ1p : 0 < δ1 := by have := th_gap R; linarith
  have hδ2p : 0 < δ2 := by have := th_pos' R; rw [hδ2]; positivity
  set ε : ℝ := max ((2 : ℝ) ^ (-(δ1 + δ2))) ((2 : ℝ) ^ (-(2 * δ2))) with hε
  have hε1 : ε < 1 := max_lt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hε0 : 0 ≤ ε := le_max_of_le_left (Real.rpow_nonneg (by norm_num) _)
  have h1ε : 0 < 1 - ε := by linarith
  set D0 : ℝ := 4 ^ (n * n) / (1 - ε) ^ (3 * (n * n)) with hD0
  have hD00 : 0 ≤ D0 := by positivity
  set Qs : ℝ := 2 * (2 * (2 : ℝ) ^ (2 * n + 1)) with hQs
  set C : ℝ := (D0 ^ 2 * (K1 + K2) + 1) * (Qs ^ 2 + 64) with hC
  have hC1 : D0 ^ 2 * K1 ≤ C := by
    have : D0 ^ 2 * K1 ≤ D0 ^ 2 * (K1 + K2) + 1 := by nlinarith [sq_nonneg D0]
    have h64 : (1 : ℝ) ≤ Qs ^ 2 + 64 := by nlinarith [sq_nonneg Qs]
    nlinarith [sq_nonneg D0, mul_nonneg (sq_nonneg D0) K10, mul_nonneg (sq_nonneg D0) K20]
  have hC2 : D0 ^ 2 * K2 ≤ C := by
    have h64 : (1 : ℝ) ≤ Qs ^ 2 + 64 := by nlinarith [sq_nonneg Qs]
    nlinarith [sq_nonneg D0, mul_nonneg (sq_nonneg D0) K10, mul_nonneg (sq_nonneg D0) K20]
  have hCQ : Qs ^ 2 ≤ C := by
    have : (1 : ℝ) ≤ D0 ^ 2 * (K1 + K2) + 1 := by nlinarith [mul_nonneg (sq_nonneg D0) (add_nonneg K10 K20)]
    nlinarith [sq_nonneg Qs]
  have hC64 : ((2 * (2 * (2 : ℝ))) ^ 2) ≤ C := by
    have : (1 : ℝ) ≤ D0 ^ 2 * (K1 + K2) + 1 := by nlinarith [mul_nonneg (sq_nonneg D0) (add_nonneg K10 K20)]
    nlinarith [sq_nonneg Qs]
  refine ⟨C, 0, fun sp μ hμ hinv ζ q hq m m' A B hA hB hα hβ => ?_⟩
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hA' : ∀ s, ∑ a, (A a s).card ≤ n := fun s => (hA s).trans (by omega)
  have hB' : ∀ s, ∑ j, (B j s).card ≤ n := fun s => (hB s).trans (by omega)
  set y : (Fin m → ℂ) × (Fin m' → ℂ) → PlaceSide sp → Fin n → ℂ := fun z s => yB n q B z s with hy
  set x : (Fin m → ℂ) × (Fin m' → ℂ) → PlaceSide sp → Fin n → ℂ := fun z s => xA n q A z s with hx
  have hRb : ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ∀ s i, ‖y z s i‖ ≤ (q : ℝ) ^ (σ - δ1) ∧
      ‖x z s i‖ ≤ (q : ℝ) ^ (-σ - δ2) := fun σ z _ hz s i => roots_bd n q R hq A B hα hβ σ z hz s i
  have hyx : ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ∀ s s' i j, ‖y z s i * x z s' j‖ ≤ ε := by
    intro σ z hσ hz s s' i j
    rw [norm_mul]
    calc ‖y z s i‖ * ‖x z s' j‖ ≤ (q : ℝ) ^ (σ - δ1) * (q : ℝ) ^ (-σ - δ2) :=
          mul_le_mul (hRb σ z hσ hz s i).1 (hRb σ z hσ hz s' j).2 (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
      _ = (q : ℝ) ^ (-(δ1 + δ2)) := by rw [← Real.rpow_add hq0]; ring_nf
      _ ≤ (2 : ℝ) ^ (-(δ1 + δ2)) := rpow_le_two hq (by linarith)
      _ ≤ ε := le_max_left _ _
  have hxx : ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ∀ s s' i j, ‖x z s i * x z s' j‖ ≤ ε := by
    intro σ z hσ hz s s' i j
    rw [norm_mul]
    calc ‖x z s i‖ * ‖x z s' j‖ ≤ (q : ℝ) ^ (-σ - δ2) * (q : ℝ) ^ (-σ - δ2) :=
          mul_le_mul (hRb σ z hσ hz s i).2 (hRb σ z hσ hz s' j).2 (norm_nonneg _) (Real.rpow_nonneg hq0.le _)
      _ = (q : ℝ) ^ (-2 * σ - 2 * δ2) := by rw [← Real.rpow_add hq0]; ring_nf
      _ ≤ (q : ℝ) ^ (-(2 * δ2)) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ ≤ (2 : ℝ) ^ (-(2 * δ2)) := rpow_le_two hq (by linarith)
      _ ≤ ε := le_max_right _ _
  have hsm : ∀ z, Reg (th R) 0 z → (∀ s i, ‖y z s i‖ < 1) ∧ ∀ s i, ‖x z s i‖ < 1 := by
    intro z hz
    refine ⟨fun s i => lt_of_le_of_lt (hRb 0 z le_rfl hz s i).1 (rpow_lt_one' hq (by linarith)),
      fun s i => lt_of_le_of_lt (hRb 0 z le_rfl hz s i).2 (rpow_lt_one' hq (by linarith))⟩
  have hdiff : ∀ s, Differentiable ℂ fun z : (Fin m → ℂ) × (Fin m' → ℂ) => y z s := fun s =>
    differentiable_paddedShiftedRoots n _ (q : ℂ) hqc (fun (z : (Fin m → ℂ) × (Fin m' → ℂ)) j => -z.2 j) fun j => by
      have h : Differentiable ℂ fun z : (Fin m → ℂ) × (Fin m' → ℂ) => z.2 j :=
        differentiable_pi.1 differentiable_snd j
      exact h.neg
  have hdiffx : ∀ s, Differentiable ℂ fun z : (Fin m → ℂ) × (Fin m' → ℂ) => x z s := fun s =>
    differentiable_paddedShiftedRoots n _ (q : ℂ) hqc (fun (z : (Fin m → ℂ) × (Fin m' → ℂ)) a => -z.1 a) fun a => by
      have h : Differentiable ℂ fun z : (Fin m → ℂ) × (Fin m' → ℂ) => z.1 a :=
        differentiable_pi.1 differentiable_fst a
      exact h.neg
  have hPLc : ∀ z, PLc q A B z = fun s k => cR (fun s => entryMultiset₂ (y z s)) s k - cR (fun s => entryMultiset₂ (x z s)) s k :=
    fun z => localCoeff_eq_sub_entryMultiset n q A B hA' hB' z
  set F : (grp n sp → ℂ) → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ := fun f z =>
    if hsp : sp then ContinuedMeanSU n sp (ζ : ℂ) (y z sF) (y z (sT' hsp)) (x z sF) (x z (sT' hsp)) f
    else FSp n sp (y z sF) (x z sF) f with hF
  refine ⟨F, fun e f hf => ⟨?_, fun z hz => ?_⟩, fun e σ z hσ hz t f hf ho => ?_⟩
  ·
    intro z hz
    obtain ⟨σ, hσ, hzσ⟩ := hz
    have nz : ∀ w : ℂ, ‖w‖ ≤ ε → 1 - w ≠ 0 := fun w hw => one_sub_ne' (lt_of_le_of_lt hw hε1)
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hsp : sp
    · simp only [hF, dif_pos hsp]
      refine continuedMeanSU_diff hsp (ζ : ℂ) hζ e f hf _ _ _ _ (hdiff _) (hdiff _) (hdiffx _) (hdiffx _) z ?_
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
        refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => nz _ ?_
      · exact hyx σ z hσ hzσ _ _ i j
      · exact hyx σ z hσ hzσ _ _ i j
      · rw [mul_mul_mul_comm, norm_mul, mul_conj, normSq_eq_norm_sq, hζ]; simp only [one_pow, ofReal_one,
          norm_one, one_mul]; exact hxx σ z hσ hzσ _ _ i j
    · simp only [hF, dif_neg hsp]
      refine differentiableAt_inertExpansion hsp (ζ : ℂ) e f hf _ _ (hdiff _) (hdiffx _) z ?_
      refine mul_ne_zero ?_ ?_ <;>
        refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => nz _ ?_
      · exact hxx σ z hσ hzσ _ _ i j
      · exact hyx σ z hσ hzσ _ _ i j
  ·
    obtain ⟨hys, hxs⟩ := hsm z hz
    have hfT := mem_tracePolynomials_of_mem_locPoly hf
    obtain ⟨hfc, Cf, hCf⟩ := continuous_bounded_of_mem_tracePolynomials f hfT
    set c : PlaceSide sp → ℕ+ → ℂ := fun s k => cR (fun s => entryMultiset₂ (y z s)) s k - cR (fun s => entryMultiset₂ (x z s)) s k with hc
    have sY := summable_norm_cR (fun s => entryMultiset₂ (y z s)) (fun s => (card_entryMultiset _).le) fun s => norm_lt_one_of_mem_entryMultiset _ (hys s)
    have sX := summable_norm_cR (fun s => entryMultiset₂ (x z s)) (fun s => (card_entryMultiset _).le) fun s => norm_lt_one_of_mem_entryMultiset _ (hxs s)
    have hsumm : Summable fun sk : PlaceSide sp × ℕ+ => ‖c sk.1 sk.2‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun sk => norm_sub_le _ _) (sY.add sX)
    obtain ⟨-, Cv, hCv⟩ := localFactorOnLocalGroup_approx_and_bounded (n := n) (ζ : ℂ) hζ c hsumm
    have hvc := ArtinGaloisProofs.LocalTraceVariables.continuous_localFactorOnLocalGroup n sp (ζ : ℂ) hζ c hsumm
    rw [hPLc z]
    refine ⟨integ μ _ (hfc.mul hvc) (Cf * Cv) fun g => ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_mul (hCf g) (hCv g) (norm_nonneg _) ((norm_nonneg _).trans (hCf g))
    · by_cases hsp : sp
      · simp only [hF, dif_pos hsp]
        exact (meanSU hsp hSU μ hinv ζ (y z) (x z) hys hxs f hfT).symm
      · simp only [hF, dif_neg hsp]
        exact (integral_mul_localExp_eq_meanSp hsp hSp μ hinv ζ (y z) (x z) hys hxs f hfT).symm
  ·
    have hYb : (1 : ℝ) ≤ (q : ℝ) ^ σ := Real.one_le_rpow hq1 hσ
    have hXb : (0 : ℝ) ≤ (q : ℝ) ^ (-σ) := Real.rpow_nonneg hq0.le _
    have hXY : (q : ℝ) ^ (-σ) * (q : ℝ) ^ σ ≤ 1 := by rw [← Real.rpow_add hq0]; simp
    have hyb : ∀ s i, ‖y z s i‖ ≤ (q : ℝ) ^ σ := fun s i =>
      (hRb σ z hσ hz s i).1.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    have hxb : ∀ s i, ‖x z s i‖ ≤ (q : ℝ) ^ (-σ) := fun s i =>
      (hRb σ z hσ hz s i).2.trans (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
    have hpow : ((q : ℝ) ^ σ) ^ (2 * e) = (q : ℝ) ^ (2 * (σ + 0) * e) := by
      rw [← Real.rpow_mul_natCast hq0.le]; push_cast; ring_nf
    have hup : ∀ u v : Fin n → ℂ, (∀ i j, ‖u i * v j‖ ≤ ε) → ‖∏ i, ∏ j, (1 - u i * v j)‖ ≤ 2 ^ (n * n) :=
      fun u v h => prod_up u v fun i j => (h i j).trans hε1.le
    have hlow : ∀ u v : Fin n → ℂ, (∀ i j, ‖u i * v j‖ ≤ ε) → (1 - ε) ^ (n * n) ≤ ‖∏ i, ∏ j, (1 - u i * v j)‖ :=
      fun u v h => pow_le_norm_prod_prod_one_sub_mul u v ε hε0 hε1 h
    have hpe : (0 : ℝ) < (1 - ε) ^ (n * n) := pow_pos h1ε _
    have ho' : ∀ i ∈ t, ∀ k ∈ t, ∫ g, f i g * conj (f k g) ∂μ = @ite ℂ (i = k) (Classical.propDecidable (i = k)) 1 0 :=
      fun i hi k hk => by rw [ho i hi k hk]; by_cases h : i = k <;> simp [h]
    by_cases hsp : sp
    · simp only [hF, dif_pos hsp]
      have hzz : ∀ i j, ‖((ζ : ℂ) * x z sF i) * (conj (ζ : ℂ) * x z (sT' hsp) j)‖ ≤ ε := fun i j => by
        rw [mul_mul_mul_comm, norm_mul, mul_conj, normSq_eq_norm_sq, hζ]; simp only [one_pow, ofReal_one,
          norm_one, one_mul]; exact hxx σ z hσ hz _ _ i j
      have hDc : ‖RootFactorSU (ζ : ℂ) (y z sF) (y z (sT' hsp)) (x z sF) (x z (sT' hsp))‖ ≤ D0 := by
        unfold RootFactorSU
        rw [norm_div, norm_mul, norm_mul, norm_mul]
        have n1 := hup _ _ (hxx σ z hσ hz sF (sT' hsp))
        have n2 := hup _ _ (hxx σ z hσ hz (sT' hsp) sF)
        have d1 := hlow _ _ (hyx σ z hσ hz sF (sT' hsp))
        have d2 := hlow _ _ (hyx σ z hσ hz (sT' hsp) sF)
        have d3 := hlow _ _ hzz
        refine div_le_div₀ (by positivity) ?_ (pow_pos h1ε _) ?_
        · calc _ ≤ (2 : ℝ) ^ (n * n) * 2 ^ (n * n) := mul_le_mul n1 n2 (norm_nonneg _) (by positivity)
            _ = 4 ^ (n * n) := by rw [← mul_pow]; norm_num
        · calc (1 - ε) ^ (3 * (n * n)) = (1 - ε) ^ (n * n) * (1 - ε) ^ (n * n) * (1 - ε) ^ (n * n) := by
                rw [← pow_add, ← pow_add]; ring_nf
            _ ≤ _ := mul_le_mul (mul_le_mul d1 d2 hpe.le (norm_nonneg _)) d3 hpe.le (by positivity)
      have := hK1 hsp hSU μ hinv ζ e t f hf ho' ((q : ℝ) ^ σ) ((q : ℝ) ^ (-σ)) D0 hYb hXb hXY _ _ _ _
        (hyb _) (hyb _) (hxb _) (hxb _) hDc
      refine this.trans ?_
      rw [hpow, show C ^ (e + 1) = C * C ^ e from pow_succ' C e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _)
      exact mul_le_mul hC1 (pow_le_pow_left₀ (by positivity) hCQ e) (by positivity) (by linarith)
    · simp only [hF, dif_neg hsp]
      have hDc : ‖RootFactorSp (y z sF) (x z sF)‖ ≤ D0 := by
        unfold RootFactorSp
        rw [norm_div, norm_mul]
        have n1 := hup _ _ (hxx σ z hσ hz sF sF)
        have d1 := pow_le_norm_prod_Ioi_one_sub_mul (x z sF) ε hε0 hε1 (hxx σ z hσ hz sF sF)
        have d2 := hlow _ _ (hyx σ z hσ hz sF sF)
        refine div_le_div₀ (by positivity) ?_ (pow_pos h1ε _) ?_
        · exact n1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        · calc (1 - ε) ^ (3 * (n * n)) ≤ (1 - ε) ^ (n * n + n * n) :=
                pow_le_pow_of_le_one h1ε.le (by linarith) (by omega)
            _ = (1 - ε) ^ (n * n) * (1 - ε) ^ (n * n) := pow_add _ _ _
            _ ≤ _ := mul_le_mul d1 d2 hpe.le (norm_nonneg _)
      have := hK2 hsp hSp μ hinv (ζ : ℂ) e t f hf ho' ((q : ℝ) ^ σ) ((q : ℝ) ^ (-σ)) D0 hYb hXb hXY _ _
        (hyb _) (hxb _) hDc
      refine this.trans ?_
      rw [hpow, show C ^ (e + 1) = C * C ^ e from pow_succ' C e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _)
      exact mul_le_mul hC2 (pow_le_pow_left₀ (by positivity) hC64 e) (by positivity) (by linarith)

end ArtinGalois.AutomorphicHeckeAnalysis
