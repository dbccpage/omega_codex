import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.FactorCoefficientBound
set_option autoImplicit false
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem ArtinGalois.DeformationLinkStatements.ptIrr_holds : ArtinGalois.DeformationLinkStatements.PtIrr := by
  intro p _ E d A₀ ι₀ Φ fd h0 hm hirr
  classical
  have : IsDomain A₀.R := h0.inj.isDomain
  have hΦ₀ : (Φ.map ι₀).Monic := hm.map ι₀
  have hD := ArtinGaloisProofs.PointRingIrreducibility.finite_monic_dvd (Φ.map ι₀) hΦ₀
  have triv : ∀ g : (MvPowerSeries (Fin d) E)[X], g.Monic → g ∣ Φ.map ι₀ →
      (∀ k a, ‖((MvPowerSeries.coeff a (g.coeff k) : E) : Ql p)‖ ≤ 1) →
      g.natDegree = 0 ∨ g.natDegree = Φ.natDegree := by
    intro g hgm hgd hgood
    have hlift : g ∈ Polynomial.lifts ι₀ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      exact RingHom.mem_range.1 ((h0.rng (g.coeff k)).2 fun a => by simpa using hgood k a)
    obtain ⟨q, hqmap, hqdeg, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    have hdv : q ∣ Φ := by
      rw [← modByMonic_eq_zero_iff_dvd hqm]
      apply Polynomial.map_injective ι₀ h0.inj
      rw [map_modByMonic _ hqm, hqmap, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd hgm]
      exact hgd
    obtain ⟨r, hr⟩ := hdv
    have hrm : r.Monic := by
      have h := hm
      rw [hr] at h
      exact hqm.of_mul_monic_left h
    have hsum : Φ.natDegree = q.natDegree + r.natDegree := by rw [hr, hqm.natDegree_mul hrm]
    rcases hirr.isUnit_or_isUnit (by rw [hr, Polynomial.map_mul]) with u | u
    · left
      have := natDegree_eq_zero_of_isUnit u
      rw [hqm.natDegree_map] at this
      omega
    · right
      have := natDegree_eq_zero_of_isUnit u
      rw [hrm.natDegree_map] at this
      omega
  have ev : ∀ᶠ t in Filter.atTop, ∀ g ∈ {g : (MvPowerSeries (Fin d) E)[X] | g.Monic ∧ g ∣ Φ.map ι₀},
      (∀ k (a : Fin d →₀ ℕ), ‖((MvPowerSeries.coeff a (g.coeff k) : E) : Ql p)‖ ^ t *
        ‖(p : Ql p)‖ ^ (∑ i, a i) ≤ 1) → g.natDegree = 0 ∨ g.natDegree = Φ.natDegree := by
    refine (Filter.eventually_all_finite hD).2 fun g hg => ?_
    by_cases hgood : ∀ k a, ‖((MvPowerSeries.coeff a (g.coeff k) : E) : Ql p)‖ ≤ 1
    · exact Filter.Eventually.of_forall fun t _ => triv g hg.1 hg.2 hgood
    · push Not at hgood
      obtain ⟨k, a, hka⟩ := hgood
      have hp0 : 0 < ‖(p : Ql p)‖ ^ (∑ i, a i) := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _
      obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((‖(p : Ql p)‖ ^ (∑ i, a i))⁻¹) hka
      refine Filter.eventually_atTop.2 ⟨T, fun t ht hb => absurd (hb k a) ?_⟩
      have h1 := hT.trans_le (pow_le_pow_right₀ hka.le ht)
      have h2 := mul_lt_mul_of_pos_right h1 hp0
      rw [inv_mul_cancel₀ hp0.ne'] at h2
      exact not_le.2 h2
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max T 1, fun t ht A ι j hA hj => ?_⟩
  have : IsDomain A.R := hA.inj.isDomain
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have hjm : (Φ.map j).Monic := hm.map j
  have hΦt : Φ.map ((algebraMap A.R (FractionRing A.R)).comp j) =
      (Φ.map j).map (algebraMap A.R (FractionRing A.R)) := (Polynomial.map_map _ _ _).symm
  have hdeg : (Φ.map ((algebraMap A.R (FractionRing A.R)).comp j)).natDegree = Φ.natDegree :=
    hm.natDegree_map _
  have hpos : Φ.natDegree ≠ 0 := fun h' => hirr.not_isUnit (by
    rw [Polynomial.eq_one_of_monic_natDegree_zero (hm.map (algebraMap A₀.R (FractionRing A₀.R)))
      (by rw [hm.natDegree_map]; exact h')]
    exact isUnit_one)
  rw [(hm.map _).irreducible_iff_natDegree]
  refine ⟨fun h => by have := congrArg natDegree h; rw [hdeg, natDegree_one] at this; omega,
    fun f g hf hg hfg => ?_⟩
  have hd : f ∣ (Φ.map j).map (algebraMap A.R (FractionRing A.R)) := ⟨g, by rw [← hΦt, hfg]⟩
  obtain ⟨f', hf'm, hf'd, hf'deg, hf'c⟩ := ArtinGaloisProofs.PointRingIrreducibility.gaussCoeff ι hA.inj (Φ.map j) hjm f hf hd
  have hmapj : (Φ.map j).map ι = Φ.map ι₀ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext hj
  have hb : ∀ k (a : Fin d →₀ ℕ), ‖((MvPowerSeries.coeff a (f'.coeff k) : E) : Ql p)‖ ^ t *
      ‖(p : Ql p)‖ ^ (∑ i, a i) ≤ 1 := by
    intro k a
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A.R) (f.coeff k)
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hne : algebraMap A.R (FractionRing A.R) y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have hxy' : f.coeff k * algebraMap A.R _ y = algebraMap A.R _ x := by
      rw [← hxy, div_mul_cancel₀ _ hne]
    exact ArtinGaloisProofs.PointRingIrreducibility.bound fd ht1 hA (Φ.map j) hjm f hf hd k x y hy0 hxy' _ (hf'c k x y hxy') a
  have hsum : Φ.natDegree = f.natDegree + g.natDegree := by
    rw [← hdeg, ← hfg, hf.natDegree_mul hg]
  rcases hT t (le_trans (le_max_left _ _) ht) f' ⟨hf'm, hmapj ▸ hf'd⟩ hb with h | h
  · left; omega
  · right; omega
