import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.EpsilonConstituents
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open LocalCorrespondence LocalCorrespondence.LF Matrix

variable {x : LF} {n : ℕ}

theorem dims_sum {V : WD x n} {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (hs : V.tr = ∑ i, (U i).tr) :
    ∑ i, d i = n := by
  have h := congrFun hs 1
  rw [Finset.sum_apply, tr_one] at h
  simp only [tr_one] at h
  exact_mod_cast h.symm

theorem cond_parts {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (hC : WeilDeligneDictionary.Conductor ε) (D : Ms x) {ℓ : ℤ}
    (hℓ : IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} ℓ) {c : ℕ} (V : WD x n)
    (hV : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c) {k : ℕ} (d : Fin k → ℕ) (U : ∀ i, WD x (d i)) (hN : ∀ i, (U i).N = 0)
    (hs : V.tr = ∑ i, (U i).tr) (i : Fin k) : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D (U i) (c + 2 * n * ℓ.natAbs) ∧ d i ≤ n := by
  have hd := dims_sum U hs
  have hdi : d i ≤ n := hd ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  refine ⟨fun Φ hΦ => ?_, hdi⟩
  obtain ⟨aV, cV, -, hcV, hVe⟩ := hC x D n V Φ ℓ hΦ hℓ
  choose aU cU _ hcU hUe using fun j => hC x D (d j) (U j) Φ ℓ hΦ hℓ
  have MV : Mono x.q (fun s => V.eps ε Φ D.ψ s) ((aV : ℤ) + (n : ℤ) * ℓ) :=
    ⟨cV, hcV, fun s => by beta_reduce; rw [hVe s]; push_cast; rfl⟩
  have MU : ∀ j, Mono x.q (fun s => (U j).eps ε Φ D.ψ s) ((aU j : ℤ) + (d j : ℤ) * ℓ) := fun j =>
    ⟨cU j, hcU j, fun s => by beta_reduce; rw [hUe j s]; push_cast; rfl⟩
  have MP := mono_mul (q_one_lt x) (mono_prod (q_one_lt x) Finset.univ _ _ MU) (ratio_mono V Φ)
  have MV' : Mono x.q (fun s => V.eps ε Φ D.ψ s)
      (∑ j, ((aU j : ℤ) + (d j : ℤ) * ℓ) + ((Module.finrank ℂ V.inv : ℤ) - Module.finrank ℂ V.inertiaInvariantsKerMonodromy)) := by
    have e : (fun s => V.eps ε Φ D.ψ s) = fun s => (∏ j, (U j).eps ε Φ D.ψ s) *
        (detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy) :=
      funext fun s => eps_parts hL D V U hN hs Φ s
    rw [e]
    exact MP
  have key := mono_uniq (q_one_lt x) MV MV'
  have he : Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ V.inv := Submodule.finrank_mono inf_le_left
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at key
  have hd' : ∑ j, (d j : ℤ) = n := by exact_mod_cast hd
  rw [hd'] at key
  have hsum : (aU i : ℤ) ≤ ∑ j, (aU j : ℤ) :=
    Finset.single_le_sum (f := fun j => (aU j : ℤ)) (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  have ha : (aU i : ℤ) ≤ aV := by
    have : ((Module.finrank ℂ V.inertiaInvariantsKerMonodromy : ℕ) : ℤ) ≤ Module.finrank ℂ V.inv := by exact_mod_cast he
    linarith
  obtain ⟨b, f, hf, hb⟩ := hV Φ hΦ
  have hb0 : b ≠ 0 := by
    have e := (hb 0).symm.trans (hVe 0)
    simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at e
    rw [e]; exact hcV
  have hfe := mono_uniq (q_one_lt x) MV ⟨b, hb0, hb⟩
  have hl0 : 0 ≤ |ℓ| := abs_nonneg ℓ
  have h3 : (aV : ℤ) ≤ c + n * |ℓ| := by
    have h4 : -(n * |ℓ|) ≤ (n : ℤ) * ℓ := by
      have := neg_abs_le ((n : ℤ) * ℓ)
      rwa [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)] at this
    have h5 : f ≤ c := (le_abs_self f).trans hf
    linarith
  refine ⟨cU i, (aU i : ℤ) + (d i : ℤ) * ℓ, ?_, fun s => by rw [hUe i s]; push_cast; rfl⟩
  have h1 : |(aU i : ℤ) + (d i : ℤ) * ℓ| ≤ aU i + d i * |ℓ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (d i)), abs_of_nonneg (Int.natCast_nonneg (aU i))]
  have h2 : (d i : ℤ) * |ℓ| ≤ n * |ℓ| := mul_le_mul_of_nonneg_right (by exact_mod_cast hdi) hl0
  push_cast
  linarith

end ArtinGaloisProofs.e_st
