import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletionNormal
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.NormalRetract

theorem hom_eq {σ R S : Type} [CommRing R] [CommRing S] [Finite σ] (I : Ideal S) [IsHausdorff I S]
    (f g : MvPowerSeries σ R →+* S) (hC : ∀ r, f (C r) = g (C r)) (hX : ∀ i, f (X i) = g (X i))
    (hI : ∀ i, f (X i) ∈ I) : f = g := by
  let e := toAdicCompletionAlgEquiv σ R
  have hpoly : f.comp (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) =
      g.comp (algebraMap (MvPolynomial σ R) (MvPowerSeries σ R)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simpa [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self] using hC r
    · intro i; simpa [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self] using hX i
  have hFG : (MvPolynomial.idealOfVars σ R).FG := by
    unfold MvPolynomial.idealOfVars
    exact Submodule.fg_span (Set.finite_range _)
  have e1 : ∀ a : MvPolynomial σ R, e.symm (algebraMap (MvPolynomial σ R) _ a) = algebraMap (MvPolynomial σ R) _ a :=
    fun a => e.symm.commutes a
  ext p
  rw [← e.symm_apply_apply p]
  refine sub_eq_zero.1 (ArtinSoluble.CA.eq_zero_of_mem_pow I fun n => ?_)
  obtain ⟨a, ha⟩ := ArtinSoluble.CA.completion_approx hFG n (e p)
  have key : ∀ h : MvPowerSeries σ R →+* S, (∀ i, h (X i) ∈ I) →
      h (e.symm (e p - algebraMap (MvPolynomial σ R) _ a)) ∈ I ^ n := by
    intro h hh
    have hle : Ideal.map (h.comp e.symm.toRingEquiv.toRingHom)
        ((MvPolynomial.idealOfVars σ R).map (algebraMap (MvPolynomial σ R) (AdicCompletion _ (MvPolynomial σ R))) ^ n)
        ≤ I ^ n := by
      rw [Ideal.map_pow, Ideal.map_map]
      apply Ideal.pow_right_mono
      unfold MvPolynomial.idealOfVars
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have := e1 (MvPolynomial.X i)
      simp only [RingHom.coe_comp, Function.comp_apply]
      change h (e.symm _) ∈ I
      rw [this]
      simpa [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self] using hh i
    exact hle (Ideal.mem_map_of_mem _ ha)
  have hfa : f (algebraMap (MvPolynomial σ R) _ a) = g (algebraMap (MvPolynomial σ R) _ a) :=
    RingHom.congr_fun hpoly a
  have := sub_mem (key f hI) (key g fun i => hX i ▸ hI i)
  rw [map_sub, map_sub, map_sub, e1, hfa] at this
  convert this using 1
  ring

theorem retract {B E : Type} [CommRing B] [CommRing E] [IsDomain E] [IsNoetherianRing E] [IsIntegrallyClosed E]
    [IsNoetherianRing B] (G : B →+* E) (H : E →+* B) (hHG : ∀ x, H (G x) = x) :
    IsDomain B ∧ IsIntegrallyClosed B := by
  have hG : Function.Injective G := fun x y h => by simpa [hHG] using congrArg H h
  have : IsDomain B := hG.isDomain G
  refine ⟨this, ?_⟩
  refine (isIntegrallyClosed_iff (FractionRing B)).2 fun {z} hz => ?_
  obtain ⟨b, a, ha0, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  replace ha0 := nonZeroDivisors.ne_zero ha0
  obtain ⟨c, hc, h⟩ := (ArtinSoluble.CA.isIntegral_div_iff ha0 b).1 hz
  obtain ⟨y, hy⟩ := ArtinSoluble.CA.dvd_of_pow_dvd ((map_ne_zero_iff G hG).2 ha0) ((map_ne_zero_iff G hG).2 hc)
    fun n => by simpa using map_dvd G (h n)
  refine ⟨H y, ?_⟩
  have hb : b = a * H y := by simpa [hHG] using congrArg H hy
  rw [hb, map_mul, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 ha0)]

end ArtinGaloisProofs.NormalRetract
