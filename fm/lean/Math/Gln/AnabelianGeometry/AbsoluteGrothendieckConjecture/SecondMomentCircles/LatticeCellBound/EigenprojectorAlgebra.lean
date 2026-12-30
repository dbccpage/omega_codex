import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem commute_aeval_of_commute₄ {ι : Type} (Φ ρ : Module.End ℤ_[p] (Lat p ι)) (h : ρ * Φ = Φ * ρ)
    (q : ℤ_[p][X]) : ρ * aeval Φ q = aeval Φ q * ρ := by
  have hc : Commute ρ Φ := h
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
  | monomial n c =>
    rw [aeval_monomial]
    exact ((Algebra.commute_algebraMap_right c ρ).mul_right (hc.pow_right n)).eq

theorem aeval_mul_apply {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (a b : ℤ_[p][X])
    (x : Lat p ι) : aeval Φ (a * b) x = aeval Φ a (aeval Φ b x) := by
  rw [map_mul, Module.End.mul_apply]

theorem mul_prod_X_sub_C_divByMonic (v t : ℤ_[p]) (T : Finset ℤ_[p]) (ht : t ∈ T) :
    ((X - C v) * ∏ w ∈ T, (X - C w)) /ₘ (X - C t) =
      (X - C v) * ((∏ w ∈ T, (X - C w)) /ₘ (X - C t)) := by
  have hr : (∏ w ∈ T, (X - C w)).IsRoot t := by
    rw [IsRoot, eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  have h1 := mul_divByMonic_eq_iff_isRoot.mpr hr
  conv_lhs => rw [← h1]
  rw [show (X - C v) * ((X - C t) * ((∏ w ∈ T, (X - C w)) /ₘ (X - C t))) =
      (X - C t) * ((X - C v) * ((∏ w ∈ T, (X - C w)) /ₘ (X - C t))) by ring]
  exact mul_divByMonic_cancel_left _ (monic_X_sub_C t)

theorem eq_zero_of_eigenprojectors_eq_zero {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p]) :
    ∀ w : Lat p ι, aeval Φ (∏ v ∈ S, (X - C v)) w = 0 →
      (∀ v ∈ S, aeval Φ ((∏ v ∈ S, (X - C v)) /ₘ (X - C v)) w = 0) → w = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => intro w h0 _; simpa using h0
  | insert v T hv ih =>
    intro w h0 h
    rw [Finset.prod_insert hv] at h0
    have hS : ∏ w ∈ insert v T, (X - C w) = (X - C v) * ∏ w ∈ T, (X - C w) :=
      Finset.prod_insert hv
    have hdv : ((X - C v) * ∏ w ∈ T, (X - C w)) /ₘ (X - C v) = ∏ w ∈ T, (X - C w) :=
      mul_divByMonic_cancel_left _ (monic_X_sub_C v)
    have hw' : aeval Φ (X - C v) w = 0 := by
      apply ih
      · rw [← aeval_mul_apply, mul_comm]; exact h0
      · intro t ht
        have := h t (Finset.mem_insert_of_mem ht)
        rw [hS, mul_prod_X_sub_C_divByMonic v t T ht, aeval_mul_apply] at this
        rw [← aeval_mul_apply, mul_comm, aeval_mul_apply]; exact this
    have hT : aeval Φ (∏ w ∈ T, (X - C w)) w = 0 := by
      have := h v (Finset.mem_insert_self v T)
      rwa [hS, hdv] at this
    by_contra hne
    have hev : Φ.HasEigenvector v w := by
      refine ⟨?_, hne⟩
      rw [Module.End.mem_eigenspace_iff]
      have : aeval Φ (X - C v) w = Φ w - v • w := by simp [Algebra.algebraMap_eq_smul_one]
      rw [this] at hw'; exact sub_eq_zero.mp hw'
    rw [Module.End.aeval_apply_of_hasEigenvector hev, eval_prod] at hT
    have hne0 : ∏ j ∈ T, eval v (X - C j) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun e => hv (e ▸ hj))
    exact hne ((smul_eq_zero.mp hT).resolve_left hne0)

theorem mul_dvd_prod_divByMonic_X_sub_C (S : Finset ℤ_[p]) (u u' v : ℤ_[p]) (hu : u ∈ S) (hu' : u' ∈ S)
    (huu : u ≠ u') (hvS : v ∈ S) (hvu : v ≠ u) (hvu' : v ≠ u') :
    (X - C u) * (X - C u') ∣ (∏ w ∈ S, (X - C w)) /ₘ (X - C v) := by
  classical
  set Q := (∏ w ∈ S, (X - C w)) /ₘ (X - C v)
  have hF : ∀ a ∈ S, (∏ w ∈ S, (X - C w)).IsRoot a := fun a ha => by
    rw [IsRoot, eval_prod]; exact Finset.prod_eq_zero ha (by simp)
  · have hQ : (X - C v) * Q = ∏ w ∈ S, (X - C w) := mul_divByMonic_eq_iff_isRoot.mpr (hF v hvS)
    have hr : ∀ a ∈ S, a ≠ v → Q.IsRoot a := by
      intro a ha hav
      have := hF a ha
      rw [← hQ, IsRoot, eval_mul] at this
      simp only [eval_sub, eval_X, eval_C] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hav)
    obtain ⟨Q1, hQ1⟩ := dvd_iff_isRoot.mpr (hr u hu (Ne.symm hvu))
    have hr' : Q1.IsRoot u' := by
      have := hr u' hu' (Ne.symm hvu')
      rw [hQ1, IsRoot, eval_mul] at this
      simp only [eval_sub, eval_X, eval_C] at this
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm huu))
    obtain ⟨Q2, hQ2⟩ := dvd_iff_isRoot.mpr hr'
    exact ⟨Q2, by rw [hQ1, hQ2, mul_assoc]⟩

theorem X_sub_C_mul_prod_divByMonic (S : Finset ℤ_[p]) (v : ℤ_[p]) (hv : v ∈ S) :
    (X - C v) * ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) = ∏ w ∈ S, (X - C w) := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  rw [IsRoot, eval_prod]; exact Finset.prod_eq_zero hv (by simp)

theorem apply_aeval_prod_divByMonic_eq_smul {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p])
    (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (v : ℤ_[p]) (hv : v ∈ S) (x : Lat p ι) :
    Φ (aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) x) =
      v • aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) x := by
  have h := congrArg (fun q => aeval Φ q x) (X_sub_C_mul_prod_divByMonic S v hv)
  simp only [aeval_mul_apply, hΦ, LinearMap.zero_apply] at h
  have e : aeval Φ (X - C v) = Φ - v • (1 : Module.End ℤ_[p] (Lat p ι)) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [e, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h
  exact sub_eq_zero.mp h

theorem eq_of_two_eigenprojectors_eq {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p])
    (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (u u' : ℤ_[p]) (hu : u ∈ S) (hu' : u' ∈ S)
    (huu : u ≠ u') (x y : Lat p ι) (hx : aeval Φ ((X - C u) * (X - C u')) x = 0)
    (hy : aeval Φ ((X - C u) * (X - C u')) y = 0)
    (h1 : aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C u)) x =
      aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C u)) y)
    (h2 : aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C u')) x =
      aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C u')) y) : x = y := by
  rw [← sub_eq_zero]
  apply eq_zero_of_eigenprojectors_eq_zero Φ S
  · rw [hΦ]; rfl
  · intro v hv
    rw [map_sub]
    by_cases e1 : v = u
    · subst e1; exact sub_eq_zero.mpr h1
    by_cases e2 : v = u'
    · subst e2; exact sub_eq_zero.mpr h2
    obtain ⟨q, hq⟩ := mul_dvd_prod_divByMonic_X_sub_C S u u' v hu hu' huu hv e1 e2
    rw [hq, mul_comm]
    simp only [aeval_mul_apply _ q, hx, hy, map_zero, sub_zero]

theorem exists_third_eigenprojector_ne_zero {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) (S : Finset ℤ_[p])
    (hΦ : aeval Φ (∏ v ∈ S, (X - C v)) = 0) (u u' : ℤ_[p]) (hu : u ∈ S) (hu' : u' ∈ S)
    (huu : u ≠ u') (x : Lat p ι) (hx : aeval Φ ((X - C u) * (X - C u')) x ≠ 0) :
    ∃ v ∈ S, v ≠ u ∧ v ≠ u' ∧ aeval Φ ((∏ w ∈ S, (X - C w)) /ₘ (X - C v)) x ≠ 0 := by
  by_contra hno
  push Not at hno
  apply hx
  apply eq_zero_of_eigenprojectors_eq_zero Φ S
  · rw [hΦ]; rfl
  · intro v hv
    by_cases e1 : v = u
    · subst e1
      rw [← aeval_mul_apply, ← mul_assoc, mul_comm _ (X - C v), X_sub_C_mul_prod_divByMonic S v hv,
        mul_comm, aeval_mul_apply, hΦ]; simp
    by_cases e2 : v = u'
    · subst e2
      rw [← aeval_mul_apply, mul_comm (X - C u), ← mul_assoc, mul_comm _ (X - C v),
        X_sub_C_mul_prod_divByMonic S v hv, mul_comm, aeval_mul_apply, hΦ]; simp
    rw [← aeval_mul_apply, mul_comm, aeval_mul_apply, hno v hv e1 e2, map_zero]

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
