import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem discrete_of
    (h : ∀ a ∈ maxUnramified p, a ≠ 0 → ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ n) :
    ∃ π ∈ completedMaxUnramified p, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hπmem : (p : ℂ_[p]) ∈ completedMaxUnramified p := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p]
    exact algebraMap_mem_completedMaxUnramified _
  refine ⟨p, hπmem, ?_, ?_, ?_⟩
  · rw [padicComplex_norm_prime₄]; exact inv_pos.2 (by linarith)
  · rw [padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ hp1
  intro x hx hx0
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.1 hx ‖x‖ hxpos
  obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hyS
  have hyx : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖x‖ := by
    have hd : ‖(algebraMap (PadicAlgCl p) ℂ_[p]) a - x‖ < ‖x‖ := by
      rw [← dist_eq_norm, dist_comm]; exact hxy
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne'
    rw [add_sub_cancel, max_eq_left hd.le] at this
    exact this
  have hnorm : ‖((algebraMap (PadicAlgCl p) ℂ_[p]) a)‖ = ‖a‖ := by
    rw [← PadicComplex.coe_eq]; exact PadicComplex.norm_extends p a
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hyx
    exact hxpos.ne hyx
  obtain ⟨n, hn⟩ := h a ha ha0
  refine ⟨-n, ?_⟩
  rw [padicComplex_norm_prime₄, inv_zpow', neg_neg, ← hn, ← hnorm, hyx]

variable (p)

structure unramifiedDiscreteProps : Prop where
  K0_discrete : ∀ a ∈ maxUnramified p, a ≠ 0 → ∃ n : ℤ, ‖a‖ = (p : ℝ) ^ n
  K'_res : ∀ P : Polynomial (completedMaxUnramified p), P.Monic → 0 < P.natDegree →
    (∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) →
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
      (∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (completedMaxUnramified p) E) → ℂ_[p], (∀ i, a i ∈ completedMaxUnramified p) ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  galK : ∀ (L : IntermediateField (completedMaxUnramified p) ℂ_[p]), FiniteDimensional (completedMaxUnramified p) L →
    IsGalois (completedMaxUnramified p) L →
    ∀ e : L ≃ₐ[completedMaxUnramified p] L, ∃ σ : padicInertiaSubgroup p, ∀ y : L, σ • (y : ℂ_[p]) = (e y : ℂ_[p])

variable {p}

theorem unramifiedDiscreteProps.toTail (T : unramifiedDiscreteProps p) : completedUnramifiedProps p where
  K'_discrete := discrete_of T.K0_discrete
  K'_res := T.K'_res
  KPrimeExtensionsTotallyRamified := T.KPrimeExtensionsTotallyRamified
  galK := T.galK

def galoisDataOfUnramifiedDiscrete (T : unramifiedDiscreteProps p) : AbsoluteGrothendieck.LeafBundles.LeafBundleExample.discreteValuedGaloisData p ℂ_[p] (padicInertiaSubgroup p) :=
  galoisDataOfCompletedProps T.toTail

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
