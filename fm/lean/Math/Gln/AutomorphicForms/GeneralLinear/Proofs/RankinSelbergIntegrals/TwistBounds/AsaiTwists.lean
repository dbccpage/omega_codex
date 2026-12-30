import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TwistBounds.AsaiTwistsDuality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiTwistBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_ps → EulerProductPoles.St_asai → St_patch → St_I2 → SatakeTheoryBasicProperties → St_chi → St_ext2 → TwistedAsaiEulerProductOfLift := by
  intro _ hps hasai hpatch hI2 hapi0 hchi hext k k' _ _ _ _ _ hfr
  obtain ⟨S₀, hI⟩ := hI2 k k' hfr
  refine ⟨S₀, fun S₁ hS₁ κ l S₁' a hQ hO hcκ ha hra hcl => ?_⟩
  have hapi := hapi0 k
  obtain ⟨f, hf⟩ := hra
  have hfU : ParUp f S₁ (res k' a) := fun w hw => hf w (fun h => hw ((hO w).1 h))
  obtain ⟨χ₀, hχ₀, hχ₀c, -⟩ := hchi k S₁ l hcl
  obtain ⟨χκ, hχκ, hχκc, hχκr⟩ := hchi k S₁ κ hcκ
  have hκ2 : ∀ v ∉ S₁, κ v * κ v = 1 := fun v hv => by
    rcases hQ v hv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hκn : ∀ v ∉ S₁, ‖κ v‖ = 1 := fun v hv => by
    rcases hQ v hv with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
  have hχκ2 : χκ ^ 2 = 1 := hχκr 2 fun v hv => by rw [pow_two]; exact hκ2 v hv
  have hln : ∀ v ∉ S₁, ‖l v‖ = 1 := fun v hv => by
    have := (hapi.nrm S₁ _ hcl v hv).1
    simpa [ch] using this
  obtain ⟨u, σ₀, hσ, hI'⟩ := hI f χ₀ S₁ hS₁ (res k' a) l hfU hχ₀ hχ₀c
  refine ⟨u, fun r R hr hR => ?_⟩
  have h2r : 0 < 2 * r := by omega
  obtain ⟨C, hC⟩ := hI' (2 * r) (max R (σ₀ + 1)) h2r (lt_of_lt_of_le hR (le_max_left _ _))
  refine ⟨C, fun S hS e hce her ε => ?_⟩
  have hv1 : ∀ v ∉ S, v ∉ S₁ := fun v hv h => hv (hS h)
  obtain ⟨χe, hχe, hχec, hχer⟩ := hchi k S e hce
  have hχer' := hχer r her
  have hen : ∀ v ∉ S, ‖e v‖ = 1 := fun v hv => by
    have := (hapi.nrm S _ hce v hv).1
    simpa [ch] using this
  obtain ⟨e', χ, hχ, hχr, hCh, he'n, hγ, hee⟩ : ∃ (e' : Pl k → ℂ) (χ : (Ad k)ˣ →* ℂ), IsChar χ ∧ χ ^ (2 * r) = 1 ∧
      (∀ v ∉ S, IsUnramifiedWithValueAt χ v (e' v)) ∧ (∀ v ∉ S, ‖e' v‖ = 1) ∧
      (∀ v ∉ S, (if ε then asP (a v) (l v * e v) (l v * e v * κ v) else asP (a v) (l v * e v * κ v) (l v * e v)) =
        asP (a v) (l v * e' v) (l v * e' v * κ v)) ∧ ∀ v ∉ S, κ v = 1 → e' v = e v := by
    cases ε
    · refine ⟨fun v => e v * κ v, χe * χκ, isChar_mul hχe hχκ, ?_, fun v hv => ChAt_mul_mul (hχec v hv) (hχκc v (hv1 v hv)),
        fun v hv => by show ‖e v * κ v‖ = 1; rw [norm_mul, hen v hv, hκn v (hv1 v hv), mul_one], fun v hv => ?_, fun v _ h => by show e v * κ v = e v; rw [h, mul_one]⟩
      · rw [mul_pow, mul_comm 2 r, pow_mul, hχer', one_pow, one_mul, mul_comm r 2, pow_mul, hχκ2, one_pow]
      · rw [if_neg (by simp)]
        show _ = asP (a v) (l v * (e v * κ v)) (l v * (e v * κ v) * κ v)
        have : l v * (e v * κ v) * κ v = l v * e v := by rw [mul_assoc, mul_assoc, hκ2 v (hv1 v hv), mul_one]
        rw [this, mul_assoc]
    · exact ⟨e, χe, hχe, by rw [mul_comm, pow_mul, hχer', one_pow], hχec, hen, fun v _ => by rw [if_pos rfl], fun _ _ _ => rfl⟩
  have hAs : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e' v) ∧ AsaiAt 1 (res k' a) (l v * e' v) v
      (eulerFactorPolynomial (if ε then asP (a v) (l v * e v) (l v * e v * κ v) else asP (a v) (l v * e v * κ v) (l v * e v))) := fun v hv => by
    rw [hγ v hv]
    exact ⟨hCh v hv, (hasai k k' κ S₁ a (l v * e' v) hQ v (hv1 v hv)).1⟩
  obtain ⟨H, h1, h2⟩ := core hps hpatch hext hapi S₁ S hS κ l a hκn ha hln u σ₀ hσ e' he'n
    (fun v => if ε then asP (a v) (l v * e v) (l v * e v * κ v) else asP (a v) (l v * e v * κ v) (l v * e v)) hγ C R hR _
    (fun R' hR' => by
      obtain ⟨C', hC'⟩ := hI' (2 * r) R' h2r hR'
      exact ⟨_, hC' S hS χ e' _ hχ hχr hAs⟩)
    (hC S hS χ e' _ hχ hχr hAs)
  exact ⟨H, h1, fun h => concl S₁ S hS κ l e e' a u hQ hee (h2 h)⟩

end GeneralLinearForms.Proofs₂.AsaiTwistBound
