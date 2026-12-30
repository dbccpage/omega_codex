import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions

open Filter

noncomputable section
namespace GeneralLinearForms.Proofs₂.LandauExponentialExpansion
open GeneralLinearForms.RankinSelbergIntegrals

theorem hasSum_prod_mul_of_nonneg {ι κ : Type} (a : ι → ℝ) (b : κ → ℝ) (S T : ℝ) (ha : HasSum a S) (hb : HasSum b T)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) : HasSum (fun x : ι × κ => a x.1 * b x.2) (S * T) :=
  ha.mul hb (ha.summable.mul_of_nonneg hb.summable ha0 hb0)

theorem pw {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : ℝ) (h : HasSum a S) :
    ∀ m : ℕ, HasSum (fun p : Fin m → ι => ∏ i, a (p i)) (S ^ m) := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact hasSum_single (fun i => Fin.elim0 i) fun b hb => absurd (funext fun i => Fin.elim0 i) hb
  | succ m ih =>
    have hm : ∀ p : Fin m → ι, 0 ≤ ∏ i, a (p i) := fun p => Finset.prod_nonneg fun i _ => ha _
    have h2 : HasSum (fun x : ι × (Fin m → ι) => a x.1 * ∏ i, a (x.2 i)) (S * S ^ m) :=
      hasSum_prod_mul_of_nonneg a (fun p : Fin m → ι => ∏ i, a (p i)) S (S ^ m) h ih (fun i => ha i) (fun p => hm p)
    rw [pow_succ', ← (Fin.consEquiv fun _ : Fin (m + 1) => ι).hasSum_iff]
    convert h2 using 1
    funext x
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem ex1 (S : ℝ) : HasSum (fun j : ℕ => S ^ (j + 1) / ((j + 1).factorial : ℝ)) (Real.exp S - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp S
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' 1).2 h
  simpa using this

theorem expand {ι : Type} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (S : ℝ) (h : HasSum a S) :
    HasSum (fun jp : (Σ j : ℕ, Fin (j + 1) → ι) => (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ))
      (Real.exp S - 1) := by
  have exists_place_above₆ : ∀ j : ℕ, HasSum (fun p : Fin (j + 1) → ι => (∏ i, a (p i)) / ((j + 1).factorial : ℝ))
      (S ^ (j + 1) / ((j + 1).factorial : ℝ)) :=
    fun j => (pw a ha S h (j + 1)).div_const _
  have hnn : ∀ jp : (Σ j : ℕ, Fin (j + 1) → ι), 0 ≤ (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ) :=
    fun jp => div_nonneg (Finset.prod_nonneg fun i _ => ha _) (Nat.cast_nonneg _)
  have hsum : Summable (fun jp : (Σ j : ℕ, Fin (j + 1) → ι) => (∏ i, a (jp.2 i)) / ((jp.1 + 1).factorial : ℝ)) :=
    (summable_sigma_of_nonneg hnn).2 ⟨fun j => (exists_place_above₆ j).summable,
      (ex1 S).summable.congr fun j => ((exists_place_above₆ j).tsum_eq).symm⟩
  have h3 := hsum.hasSum.sigma exists_place_above₆
  rw [(ex1 S).unique h3]
  exact hsum.hasSum

theorem main : DirichletAnalysis.St_landau → LandauLemmaExponential := by
  intro hL ι Q f g σ hQ hf hg hev x hx
  have hQ0 : ∀ p, 0 < Q p := fun p => lt_trans one_pos (hQ p)
  let f' : (Σ j : ℕ, Fin (j + 1) → ι) → ℝ := fun jp => (∏ i, f (jp.2 i)) / ((jp.1 + 1).factorial : ℝ)
  let Q' : (Σ j : ℕ, Fin (j + 1) → ι) → ℝ := fun jp => ∏ i, Q (jp.2 i)
  have hterm : ∀ y : ℝ, ∀ jp, f' jp * Q' jp ^ (-y) =
      (∏ i, (f (jp.2 i) * Q (jp.2 i) ^ (-y))) / ((jp.1 + 1).factorial : ℝ) := by
    intro y jp
    simp only [f', Q']
    rw [Finset.prod_mul_distrib, Real.finsetProd_rpow Finset.univ (fun i => Q (jp.2 i)) (fun i _ => (hQ0 _).le) (-y)]
    ring
  have hQ' : ∀ jp, 1 < Q' jp := by
    intro jp
    simp only [Q']
    rw [Fin.prod_univ_succ]
    have h1 : (1 : ℝ) ≤ ∏ i : Fin jp.1, Q (jp.2 i.succ) := by
      calc (1 : ℝ) = ∏ _i : Fin jp.1, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => (hQ _).le
    nlinarith [hQ (jp.2 0)]
  have hf' : ∀ jp, 0 ≤ f' jp := fun jp => div_nonneg (Finset.prod_nonneg fun i _ => hf _) (Nat.cast_nonneg _)
  have hg' : ∀ y : ℝ, σ < y → AnalyticAt ℂ (fun s => g s - 1) y := fun y hy => (hg y hy).sub analyticAt_const
  have hev' : ∀ᶠ y : ℝ in atTop, HasSum (fun jp => ((f' jp * Q' jp ^ (-y) : ℝ) : ℂ)) (g y - 1) := by
    filter_upwards [hev] with y hy
    obtain ⟨hs, hgy⟩ := hy
    have ha : ∀ p, 0 ≤ f p * Q p ^ (-y) := fun p => mul_nonneg (hf p) (Real.rpow_nonneg (hQ0 p).le _)
    have he := expand _ ha _ hs.hasSum
    rw [hgy]
    have e2 : ((Real.exp (∑' p, f p * Q p ^ (-y)) : ℝ) : ℂ) - 1 =
        ((Real.exp (∑' p, f p * Q p ^ (-y)) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.hasSum_ofReal]
    convert he using 1
    funext jp
    exact hterm y jp
  have hx' := hL _ Q' f' (fun s => g s - 1) σ hQ' hf' hg' hev' x hx
  have hsR : Summable fun jp => f' jp * Q' jp ^ (-x) := Complex.summable_ofReal.1 hx'.summable
  have h0 := ((summable_sigma_of_nonneg fun jp => mul_nonneg (hf' jp)
    (Real.rpow_nonneg (by linarith [hQ' jp]) _)).1 hsR).1 0
  have e : (fun p : Fin (0 + 1) → ι => f' ⟨0, p⟩ * Q' ⟨0, p⟩ ^ (-x)) =
      (fun i => f i * Q i ^ (-x)) ∘ (Equiv.funUnique (Fin 1) ι) := by
    funext p; simp [f', Q']
  rw [e] at h0
  exact (Equiv.summable_iff _).1 h0

end GeneralLinearForms.Proofs₂.LandauExponentialExpansion
