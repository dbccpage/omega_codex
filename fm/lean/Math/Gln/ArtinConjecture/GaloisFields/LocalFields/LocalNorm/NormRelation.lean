import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.UltrametricProducts
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.PadicEmbedding
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.NormAsProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem vle (x y : v.adicCompletion F) : Valued.v x ≤ Valued.v y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le).symm

theorem vlt (x y : v.adicCompletion F) : Valued.v x < Valued.v y ↔ ‖x‖ < ‖y‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_lt_coe]
  exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt).symm

theorem norm_p_lt (p : ℕ) (hv : (p : 𝓞 F) ∈ v.asIdeal) : ‖(p : v.adicCompletion F)‖ < 1 := by
  have := (FinitePlace.norm_lt_one_iff_mem (K := F) v (p : 𝓞 F)).2 hv
  simpa using this

theorem p_ne_zero (p : ℕ) [hp : Fact p.Prime] : (p : v.adicCompletion F) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (v.adicCompletion F))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem v_le_exp_neg_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  omega
end Val

theorem norm_finprod_eq_one {Y : Type} [NormedField Y] {ι : Type} (g : ι → Y)
    (hg : ∀ i, ‖g i‖ = 1) : ‖∏ᶠ i, g i‖ = 1 := by
  classical
  by_cases h : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g h, _root_.norm_prod]; exact Finset.prod_eq_one (fun i _ => hg i)
  · rw [finprod_of_infinite_mulSupport h, norm_one]

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
  (p : ℕ) [Fact p.Prime] (hv : (p : 𝓞 F) ∈ v.asIdeal)

def IsLocalNorm (x : w.adicCompletion K) (y : v.adicCompletion F) : Prop :=
  ∀ τ : {τ : v.adicCompletion F →+* PadicAlgCl p // Continuous τ}, τ.1 y =
    ∏ᶠ (σ : {σ : w.adicCompletion K →+* PadicAlgCl p // Continuous σ})
      (_ : (σ.1.comp (algebraMap K (w.adicCompletion K))).comp (algebraMap F K) =
        τ.1.comp (algebraMap F (v.adicCompletion F))), σ.1 x

include hv in
theorem prime_mem_asIdeal_of_over₂ : (p : 𝓞 K) ∈ w.asIdeal := by
  have h := (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal))
  rw [h] at hv
  simpa [Ideal.under, Ideal.mem_comap, map_natCast] using hv

include hv in
theorem isLocalNorm_norm (x : w.adicCompletion K) : IsLocalNorm v w p x (nrm v w x) := by
  intro τ
  refine norm_prod v w (PadicAlgCl p) ⟨(p : v.adicCompletion F)⁻¹, ?_⟩ τ.1 τ.2 x
  rw [norm_inv]; exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 (p_ne_zero v p), norm_p_lt v p hv⟩

include hv in
theorem part2 (x : (w.adicCompletionIntegers K)ˣ) : ∃ y : (v.adicCompletionIntegers F)ˣ,
    IsLocalNorm v w p ((x : w.adicCompletionIntegers K) : w.adicCompletion K)
      ((y : v.adicCompletionIntegers F) : v.adicCompletion F) := by
  classical
  obtain ⟨τ0, hτ0⟩ := exists_emb p v hv
  have hwp := prime_mem_asIdeal_of_over₂ v w p hv
  set X : w.adicCompletion K := ((x : w.adicCompletionIntegers K) : w.adicCompletion K)
  have hX : Valued.v X = 1 := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 x.isUnit
  have hXn : ‖X‖ = 1 := by
    apply le_antisymm
    · have := (vle w X 1).1 (by rw [hX, map_one]); simpa using this
    · have := (vle w 1 X).1 (by rw [hX, map_one]); simpa using this
  set y := nrm v w X
  have hN := isLocalNorm_norm v w p hv X
  have hy : ‖τ0 y‖ = 1 := by
    have e := hN ⟨τ0, hτ0⟩
    dsimp only at e
    rw [e]
    apply norm_finprod_eq_one; intro σ
    rw [finprod_eq_if]; split_ifs
    · exact norm_map_eq_one σ.1 σ.2 (p_ne_zero w p) (norm_p_lt w p hwp) hXn
    · exact norm_one
  have hyn : ‖y‖ = 1 := norm_eq_one_of_map τ0 hτ0 (p_ne_zero v p) (norm_p_lt v p hv) hy
  have hy1 : Valued.v y = 1 := by
    apply le_antisymm
    · have := (vle v y 1).2 (by simpa using hyn.le); simpa using this
    · have := (vle v 1 y).2 (by simpa using hyn.ge); simpa using this
  have hyO : y ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hy1.le
  have hu : IsUnit (⟨y, hyO⟩ : v.adicCompletionIntegers F) :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 hy1
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec]
  exact hN

include hv in
theorem part3 (k : ℕ) : ∃ m : ℕ, ∀ (x : (w.adicCompletionIntegers K)ˣ) (y : (v.adicCompletionIntegers F)ˣ),
    Valued.v (((x : w.adicCompletionIntegers K) : w.adicCompletion K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
    IsLocalNorm v w p ((x : w.adicCompletionIntegers K) : w.adicCompletion K)
      ((y : v.adicCompletionIntegers F) : v.adicCompletion F) →
    Valued.v (((y : v.adicCompletionIntegers F) : v.adicCompletion F) - 1) ≤ WithZero.exp (-(k : ℤ)) := by
  classical
  obtain ⟨τ0, hτ0⟩ := exists_emb p v hv
  have hwp := prime_mem_asIdeal_of_over₂ v w p hv
  set c := Valued.v ((p : w.adicCompletion K) ^ k) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, map_pow]; exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (p_ne_zero w p))
  refine ⟨(-(WithZero.log c)).toNat, ?_⟩
  intro x y hxm hN
  set X : w.adicCompletion K := ((x : w.adicCompletionIntegers K) : w.adicCompletion K)
  set Y : v.adicCompletion F := ((y : v.adicCompletionIntegers F) : v.adicCompletion F)
  have hXc : Valued.v (X - 1) ≤ c := by
    refine hxm.trans ?_
    have hle : -(((-(WithZero.log c)).toNat : ℕ) : ℤ) ≤ WithZero.log c := by
      have := Int.self_le_toNat (-(WithZero.log c)); omega
    exact (WithZero.exp_le_exp.2 hle).trans (WithZero.exp_log hc0).le
  have hXn : ‖X - 1‖ ≤ ‖(p : w.adicCompletion K) ^ k‖ := (vle w _ _).1 hXc
  set r := ‖τ0 ((p : v.adicCompletion F) ^ k)‖ with hr
  have hpk : ∀ σ : {σ : w.adicCompletion K →+* PadicAlgCl p // Continuous σ},
      ‖σ.1 ((p : w.adicCompletion K) ^ k)‖ = r := by
    intro σ; rw [hr, map_pow, map_pow, map_natCast, map_natCast]
  have hr1 : r ≤ 1 := by
    apply le_one_of_le_one τ0 hτ0 (p_ne_zero v p) (norm_p_lt v p hv)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_p_lt v p hv).le
  have hg : ∀ σ : {σ : w.adicCompletion K →+* PadicAlgCl p // Continuous σ},
      ‖(∏ᶠ (_ : (σ.1.comp (algebraMap K (w.adicCompletion K))).comp (algebraMap F K) =
        τ0.comp (algebraMap F (v.adicCompletion F))), σ.1 X) - 1‖ ≤ r := by
    intro σ
    rw [finprod_eq_if]; split_ifs
    · rw [← hpk σ, ← map_one σ.1, ← map_sub]
      exact (norm_le_iff σ.1 σ.2 (p_ne_zero w p) (norm_p_lt w p hwp) _ _
        (pow_ne_zero _ (p_ne_zero w p))).1 hXn
    · simp only [sub_self, norm_zero]; exact norm_nonneg _
  have h1 := norm_finprod_sub_one _ hr1 (norm_nonneg _) hg
  have e := hN ⟨τ0, hτ0⟩
  dsimp only at e
  rw [← e, ← map_one τ0, ← map_sub] at h1
  have h2 := (norm_le_iff τ0 hτ0 (p_ne_zero v p) (norm_p_lt v p hv) _ _
    (pow_ne_zero _ (p_ne_zero v p))).2 h1
  have h3 := (vle v _ _).2 h2
  refine h3.trans ?_
  rw [map_pow]
  have hp1 : Valued.v (p : v.adicCompletion F) ≤ WithZero.exp (-1) := by
    apply v_le_exp_neg_one
    have := (vlt v (p : v.adicCompletion F) 1).2 (by simpa using norm_p_lt v p hv)
    simpa using this
  calc Valued.v (p : v.adicCompletion F) ^ k ≤ WithZero.exp (-1) ^ k :=
        pow_le_pow_left₀ zero_le hp1 k
    _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_nsmul]; congr 1; simp
end Main

end ArtinGaloisProofs.LocalNormPrimesOver
