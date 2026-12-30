import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.IdentityExtensionRamified

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem small_level_of_norm_le_norm {k : Type} [Field k] [NumberField k] {u : Pl k} {n : ℕ} {t t' : u.adicCompletion k} {w : GL (Fin n) (u.adicCompletion k) → ℂ}
    (h : IsCongruenceRightInvariant u t w) (hle : ‖t'‖ ≤ ‖t‖) : IsCongruenceRightInvariant u t' w :=
  fun κ hκ hk g => h κ hκ (fun a b => le_trans (hk a b) hle) g

theorem laurentPolynomial_zero₂ {n : ℕ} : LPf (fun _ : Fin n → ℂ => (0 : ℂ)) := ⟨0, 0, fun β _ => by simp⟩

theorem laurentPolynomial_add₂ {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (hg : LPf g) : LPf (fun β => f β + g β) := by
  obtain ⟨p, N, hp⟩ := hf
  obtain ⟨p', N', hp'⟩ := hg
  refine ⟨p * (∏ i, MvPolynomial.X i) ^ N' + p' * (∏ i, MvPolynomial.X i) ^ N, N + N', fun β hβ => ?_⟩
  simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X]
  rw [← hp β hβ, ← hp' β hβ, pow_add]; ring

theorem laurentPolynomial_smul₂ {n : ℕ} {f : (Fin n → ℂ) → ℂ} (a : ℂ) (hf : LPf f) : LPf (fun β => a * f β) := by
  obtain ⟨p, N, hp⟩ := hf
  refine ⟨MvPolynomial.C a * p, N, fun β hβ => ?_⟩
  simp only [map_mul, MvPolynomial.eval_C]
  rw [← hp β hβ]; ring

theorem laurentPolynomial_act {n : ℕ} {H : Type} [Group H] (μ : H →₀ ℂ) (W : (Fin n → ℂ) → H → ℂ) (h : ∀ g, LPf fun β => W β g) (g : H) : LPf fun β => act μ (W β) g := by
  unfold act Finsupp.sum
  induction μ.support using Finset.induction_on with
  | empty => simpa using laurentPolynomial_zero₂
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact laurentPolynomial_add₂ (laurentPolynomial_smul₂ _ (h _)) ih

theorem gammaIdentity_congr_near_zero {n : ℕ} {lam : ℂ} {Γ₁ Γ₂ : ℂ → ℂ} {P Q : Fin n → ℂ[X]} {β : Fin n → ℂ} {c₀ : ℂ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (h : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ₁ → Γ₁ x = Γ₂ x)
    (hI : GammaPolynomialIdentity lam Γ₁ P Q β c₀) : GammaPolynomialIdentity lam Γ₂ P Q β c₀ := by
  obtain ⟨i, i', ρ, hρ, hx⟩ := hI
  refine ⟨i, i', min ρ ρ₁, lt_min hρ hρ₁, fun x hx0 hxn => ?_⟩
  rw [← h x hx0 (lt_of_lt_of_le hxn (min_le_right _ _))]
  exact hx x hx0 (lt_of_lt_of_le hxn (min_le_left _ _))

theorem main : LocalWhittakerFactorHasLevel → ZariskiDenseDiffZeroLocus → InvolutionPreservesLocalWhittaker → TranslatesPreserveLocalWhittaker → LocalOperatorUniformLevel → LocalWhittakerFactorModerateGrowth → St_Lsf → LaurentCoefficientsWhittakerType → RamifiedIsobaricIdentityParameters → GammaMultiplicativity.St_ext → RamifiedIsobaricIdentityTwisted := by
  intro hfkl hzdN hthl hactl hactU hmgl hLsf hlcp hs7x hext
  intro k _ _ _ _ v m c S ϖ f af e ξ fj e1 B z' Ξ w' κ' o_f o_1 P Q t₀ t₁ μd μv V Wb β₁ hm hv hUn hϖ hCD hSat hGf hG1 hGC ht0 hCut hSw' hMF hSW hβ₁ hw1 β hβ hMglβ
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hc0 : c ≠ 0 := hUn.1
  have hone' : w' 1 * κ' 1 ≠ 0 := by
    have := hCD.fk.1 1
    rw [map_one] at this
    rw [← this]; exact hCD.aa.one
  have hκ' : κ' ≠ 0 := fun h => right_ne_zero_of_mul hone' (by rw [h]; rfl)
  obtain ⟨M', -, hLev⟩ := hCD.aa.lev
  obtain ⟨r', hMG'⟩ := hCD.aa.mg
  have hWw' : IsLocalWhittakerType v (-c) w' := (hfkl k v m (-c) Ξ w' κ' M' hMG'.1 hCD.aa.inv hLev hCD.fk hκ').1
  have hMw' : Mgl v w' := hmgl k v m r' (-c) Ξ w' κ' hMG' hCD.fk hκ'
  obtain ⟨t2, ht2, ht2le, hS2⟩ := hactU k v (m + 1) t₀ μv ht0.1
  have T' := hthl k v m (-c) t2 w'
  have hW'' : IsLocalWhittakerType v (-c) (w' ∘ th) := T'.1 hWw'
  have hS'' : IsCongruenceRightInvariant v t2 (w' ∘ th) := T'.2.1 (small_level_of_norm_le_norm hSw' ht2le)
  have hM'' : Mgl v (w' ∘ th) := T'.2.2.1 hMw'
  have hWS : ∀ β' ∈ Tor (m + 1), IsLocalWhittakerType v c (act μv (act μd (Wb β')) ∘ th) ∧ IsCongruenceRightInvariant v t2 (act μv (act μd (Wb β')) ∘ th) := by
    intro β' hβ'
    have a1 := (hactl k v (m + 1) c t₁ (Wb β') μd hMF.t1).1 (hMF.wh β' hβ').1
    have a2 := (hactl k v (m + 1) c t₀ (act μd (Wb β')) μv ht0.1).1 a1
    have T := hthl k v (m + 1) c t2 (act μv (act μd (Wb β')))
    exact ⟨T.1 a2, T.2.1 (hS2 _ (hSW β' hβ'))⟩
  have hMF' : ∀ β', Mgl v (act μd (Wb β')) → Mgl v (act μv (act μd (Wb β')) ∘ th) := by
    intro β' h
    exact (hthl k v (m + 1) c t2 (act μv (act μd (Wb β')))).2.2.1 ((hactl k v (m + 1) c t₀ (act μd (Wb β')) μv ht0.1).2.1 h)
  have hLP : ∀ g, LPf fun β' => (act μv (act μd (Wb β')) ∘ th) g := fun g =>
    laurentPolynomial_act μv (fun β' => act μd (Wb β')) (fun g' => laurentPolynomial_act μd Wb hMF.lp g') (th g)
  obtain ⟨K, hK⟩ := hLsf k v m c (ϖ v) t2 hc0 hm (hϖ v) ht2
  have hA : ∀ ν : ℕ, LPf fun β' => Lc v (ϖ v) (fun h => (act μv (act μd (Wb β')) ∘ th) (up m.le_succ h) * (w' ∘ th) h * 1) ((ν : ℤ) - K) := fun ν =>
    hlcp k v m c (ϖ v) t2 (fun β' => act μv (act μd (Wb β')) ∘ th) (w' ∘ th) hc0 hm (hϖ v) ht2 hWS hLP hS'' _
  obtain ⟨p₀, N₀, hp₀⟩ := laurentPolynomial_act μd Wb hMF.lp 1
  have hp₀ne : p₀ ≠ 0 := by
    intro h
    have := hp₀ β₁ hβ₁
    rw [h, map_zero] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact hw1 h'
    · exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hβ₁ i)) h'
  obtain ⟨D, hDT, hZD, hD⟩ := hMF.ch
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q v) := Real.sqrt_pos.mpr hq0
    exact_mod_cast this.ne'
  have ser : ∀ β' ∈ Tor (m + 1), Mgl v (act μd (Wb β')) → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, ‖x‖ < ρ →
      Summable (fun ν : ℕ => Lc v (ϖ v) (fun h => (act μv (act μd (Wb β')) ∘ th) (up m.le_succ h) * (w' ∘ th) h * 1) ((ν : ℤ) - K) * x ^ ν) ∧
      (x ≠ 0 → LocalPairPowerSeries v (ϖ v) (act μv (act μd (Wb β')) ∘ th) (w' ∘ th) (fun _ => 1) x =
        (x ^ K)⁻¹ * ∑' ν : ℕ, Lc v (ϖ v) (fun h => (act μv (act μd (Wb β')) ∘ th) (up m.le_succ h) * (w' ∘ th) h * 1) ((ν : ℤ) - K) * x ^ ν) :=
    fun β' hβ' hM => hK _ _ (hWS β' hβ').1 (hWS β' hβ').2 (hMF' β' hM) hW'' hS'' hM''
  obtain ⟨ρβ, hρβ, hserβ⟩ := ser β hβ hMglβ
  obtain ⟨c₀, hI⟩ := hext (m + 1) (fun ν β' => Lc v (ϖ v) (fun h => (act μv (act μd (Wb β')) ∘ th) (up m.le_succ h) * (w' ∘ th) h * 1) ((ν : ℤ) - K)) K P Q
    ((√(q v) : ℝ) : ℂ)⁻¹ {x ∈ D | MvPolynomial.eval x p₀ ≠ 0} (inv_ne_zero hsq) (fun j => (hGC j).1) (fun j => (hGC j).2.1) hA (fun x hx => hDT hx.1) (hzdN _ D p₀ hZD hp₀ne)
    (by
      intro β' hβ'
      have hT := hDT hβ'.1
      obtain ⟨z, Φ, κ, hz, hAA, hFk⟩ := hD β' hβ'.1
      have hone : Wb β' 1 * κ 1 ≠ 0 := by
        have := hFk.1 1
        rw [map_one] at this
        rw [← this]; exact hAA.one
      have hκ : κ ≠ 0 := fun h => right_ne_zero_of_mul hone (by rw [h]; rfl)
      obtain ⟨r, hMG⟩ := hAA.mg
      have hMW : Mgl v (Wb β') := hmgl k v (m + 1) r c Φ _ κ hMG hFk hκ
      have hMd : Mgl v (act μd (Wb β')) := (hactl k v (m + 1) c t₁ (Wb β') μd hMF.t1).2.1 hMW
      have hne : act μd (Wb β') 1 ≠ 0 := by
        intro h
        have := hp₀ β' hT
        simp only [h, zero_mul] at this
        exact hβ'.2 this.symm
      obtain ⟨ρ, hρ, hs⟩ := ser β' hT hMd
      obtain ⟨c₀, hI⟩ := hs7x k v m c S ϖ f af e fj e1 B z' Ξ w' κ' o_f o_1 P Q t₀ μd μv V β' z Φ (Wb β') κ hm hv hUn hϖ hCD hSat hGf hG1 hGC ht0 hCut hSw' hz hAA hFk (hSW β' hT) hne
      exact ⟨⟨ρ, hρ, fun x hx => (hs x hx).1⟩, c₀, gammaIdentity_congr_near_zero hρ (fun x hx0 hxn => (hs x hxn).2 hx0) hI⟩)
    β hβ ⟨ρβ, hρβ, fun x hx => (hserβ x hx).1⟩
  exact ⟨c₀, gammaIdentity_congr_near_zero hρβ (fun x hx0 hxn => ((hserβ x hxn).2 hx0).symm) hI⟩

end GeneralLinearForms.Proofs₂.IdentityExtensionRamified
