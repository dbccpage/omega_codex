import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.Separation

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SeparationParameterFiniteness
open GeneralLinearForms GeneralLinearForms.RecurrencesAndSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces

theorem fin_of_pow (a b c : ℂ) (hb : b ≠ 0) (hc : c ≠ 0) (i : ℕ) (hi : 0 < i)
    (h : (a / c) ^ i = (b / c) ^ i) : IsOfFinOrder (a / b) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨i, hi, ?_⟩
  rw [div_pow, div_pow] at h
  have hci : c ^ i ≠ 0 := pow_ne_zero _ hc
  have h2 : a ^ i = b ^ i := by
    field_simp at h
    exact h
  rw [div_pow, h2, div_self (pow_ne_zero _ hb)]

theorem main : EisensteinSums.St_bd → EisensteinSums.St_lim → PlacesOverLevelProperties → St_em → TermsLinearlyIndependent → St_e1 → St_e2 → ActionWithSeparatedPowers → St_e5a := by
  intro hbd hlim hov hem hli he1 he2 he3d F K M _ _ _ _ _ _ _ _ _ o N N₁ S S₀ S₁ SM c D κ Y Dl B 𝒰 u₀ V
    hStg hPrF hStF hStK hKp hFre hV hu₀ hPn hY hLft hfin h𝒰 hLim
  obtain ⟨hN, hdvd, hS0, hS1, hSM⟩ := id hStg
  have hOver : Over S₀ SM := hov.2.2.1 F M N₁ S₀ SM hS0 hSM
  have hLI := hli F M S₀ SM (hPrF N₁ S₀ hS0) hOver (hStF N₁ S₀ SM hS0 hSM)
  have hκ0 : ∀ v, κ v ≠ 0 := fun v h => by
    have := hFre.1 v
    rw [h, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨T, hT, hfix⟩ := he2 F K M o N₁ S₁ SM κ hS1 hSM hStK hKp hκ0
  have hAct : EisensteinSums.Act (fM F SM) (xi SM κ o) T := ⟨hLI, hT⟩
  obtain ⟨bij, -, hpn⟩ := hem F K M o N₁ SM hSM u₀ hu₀ hPn
  have key : ∀ g h : K →ₐ[F] M, g ≠ h → ¬ IsOfFinOrder (κ (gU g u₀) / κ (gU h u₀)) := by
    intro g h hgh
    have hne : gU g u₀ ≠ gU h u₀ := fun e => hgh (bij.injOn (Set.mem_univ g) (Set.mem_univ h) e)
    have h1 := hFre.2 _ (hV g) _ (hV h) hne
    have pg : (gU g u₀).asIdeal.inertiaDeg (𝓞 F) = 1 := hpn _ (bij.mapsTo (Set.mem_univ g))
    have ph' : (gU h u₀).asIdeal.inertiaDeg (𝓞 F) = 1 := hpn _ (bij.mapsTo (Set.mem_univ h))
    simpa only [pg, ph', pow_one] using h1
  have hFr : ∀ g h : K →ₐ[F] M, g ≠ h → EisensteinSums.Fr T g h := fun g h hgh x n hn heq =>
    key g h hgh (hfix g h x n hn heq u₀ hu₀ hPn)
  have hξo : xi SM κ o o = (1 : DegreeOnePlacePairs F SM → ℂ) := by
    funext p
    simp [xi, div_self (hκ0 _)]
  have hlimC := (hbd _ _ Dl hfin).1 𝒰 Y B hLim
  have hL := hlim (ShiftedCuspidalTerm SM) (DegreeOnePlacePairs F SM) (K →ₐ[F] M) (fM F SM) (xi SM κ o) (RecurrencesAndSeparation.ph SM c D o) T o 𝒰
    (fun j => (Y j).bind Dl) (B.bind Dl) hAct hξo (fun g hg => hFr g o hg) h𝒰
    (he1 F K M o N N₁ S S₀ S₁ SM c D κ Y Dl hStg hY hLft) hlimC
  refine ⟨⟨EisensteinSums.DifferenceProduct (xi SM κ o), he3d _ _ _ _ _ T hAct hFr, hL⟩, ?_⟩
  intro p hp
  have hLp := congrFun hL p
  simp only [Pi.mul_apply] at hLp
  refine mul_left_cancel₀ ?_ hLp
  simp only [EisensteinSums.DifferenceProduct, Finset.prod_apply, Pi.sub_apply]
  refine Finset.prod_ne_zero_iff.2 fun g _ => Finset.prod_ne_zero_iff.2 fun h hh => ?_
  have hgh : g ≠ h := fun e => (Finset.mem_filter.1 hh).2 e.symm
  intro h0
  refine key g h hgh (fin_of_pow _ _ (κ (gU o u₀)) (hκ0 _) (hκ0 _) (p.1.2 : ℕ) p.1.2.pos ?_)
  have := sub_eq_zero.1 h0
  simpa only [xi, hp] using this

end GeneralLinearForms.Proofs₂.SeparationParameterFiniteness
