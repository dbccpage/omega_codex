import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.DegreeOneTraceIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlacesAbove

noncomputable section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SatakeFiniteOrderQuotient
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.EisensteinSums

theorem fin_ord (x y : ℂ) (hy : y ≠ 0) (d d' i : ℕ) (hi : 0 < i) (hd : d ∣ i) (hd' : d' ∣ i)
    (h : x ^ (i / d) = y ^ (i / d')) : IsOfFinOrder (x ^ d' / y ^ d) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨i, hi, ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ hy))]
  obtain ⟨m, hm⟩ := hd
  obtain ⟨m', hm'⟩ := hd'
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm; omega
  have hd0' : 0 < d' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hm'; omega
  have e1 : i / d = m := by rw [hm]; exact Nat.mul_div_cancel_left _ hd0
  have e2 : i / d' = m' := by rw [hm']; exact Nat.mul_div_cancel_left _ hd0'
  rw [e1, e2] at h
  calc (x ^ d') ^ i = (x ^ m) ^ (d * d') := by rw [← pow_mul, ← pow_mul, hm]; congr 1; ring
    _ = (y ^ m') ^ (d * d') := by rw [h]
    _ = (y ^ d) ^ i := by
      rw [← pow_mul, ← pow_mul]; congr 1
      calc m' * (d * d') = d * (d' * m') := by ring
        _ = d * i := by rw [← hm']

theorem main : ComplexPlaces.UnramifiedCharactersIndependent → VandermondeMomentUniqueness → St_i0 → DegreeOneTraceLinearIndependence → St_i1 := by
  intro hkG hvd hi0 hiz F L _ _ _ _ _ S₀ S hP hO hSt
  have hup := GeneralLinearForms.Proofs₂.PlacesAbove₅.main F L
  rw [linearIndependent_iff]
  intro a ha
  have hrel : ∀ u ∉ S, HasResidueDegreeOne F u → (a.sum fun x c => c * fn x.1 (u, 1)) = 0 := by
    intro u hu hpn
    have := congrFun ha ⟨u, hu, hpn⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at this
    simpa [Finsupp.sum] using this
  refine (linearIndependent_iff.1 (hi0 L S)) a ?_
  funext p
  obtain ⟨⟨u₀, j⟩, hu₀⟩ := p
  have hu₀ : u₀ ∉ S := hu₀
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  set fd : Pl L → ℕ := fun u => u.asIdeal.inertiaDeg (𝓞 F) with hfd
  have hfp : ∀ u, 0 < fd u := fun u => (hup.2.2 u).1
  set P := u₀.under (𝓞 F) with hPd
  have hPS : P ∉ S₀ := fun h => hu₀ ((hO u₀).2 h)
  obtain ⟨S', hS'⟩ := hup.1 {P}
  have hfin : {w : Pl L | w.under (𝓞 F) = P}.Finite :=
    S'.finite_toSet.subset fun w hw => Finset.mem_coe.2 ((hS' w).2 (Finset.mem_singleton.2 hw))
  obtain ⟨κ, ⟨hn, hfre⟩, hform⟩ := hkG L hfin.toFinset fd fun u _ => hfp u
  have hκ0 : ∀ u, κ u ≠ 0 := fun u h => by have := hn u; rw [h] at this; simp at this
  set i : ℕ := (j : ℕ) * fd u₀ with hi
  have hipos : 0 < i := Nat.mul_pos j.pos (hfp u₀)
  set A : Pl L → ℂ := fun u => (fd u : ℂ) * a.sum fun x c => c * ((ev {x.1} u).map (· ^ (i / fd u))).sum with hA
  have key : ∀ N : ℕ, ∑ u ∈ hfin.toFinset.filter (fun u => fd u ∣ i), (κ u ^ (i / fd u)) ^ N * A u = 0 := by
    intro N
    obtain ⟨μ, hμ⟩ := hform N
    have h := hiz F L S₀ S a (fun v => κ v ^ N) hP hO hSt hrel ⟨μ, fun v _ => hμ v⟩ P hPS i hipos
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    rw [Finset.sum_filter]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hd : fd u ∣ i
    · rw [if_pos hd, if_pos hd, ← pow_mul, ← pow_mul, mul_comm N]
    · rw [if_neg hd, if_neg hd]
  have hinj : Set.InjOn (fun u => κ u ^ (i / fd u)) (hfin.toFinset.filter (fun u => fd u ∣ i) : Finset (Pl L)) := by
    intro u hu u' hu' he
    by_contra hne
    have hu := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu')
    exact hfre u hu.1 u' hu'.1 hne (fin_ord _ _ (hκ0 u') _ _ i hipos hu.2 hu'.2 he)
  have h0 := hvd.1 (Pl L) _ _ A hinj key u₀
    (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 rfl, Dvd.intro_left _ rfl⟩)
  have hdiv : i / fd u₀ = j := Nat.mul_div_cancel _ (hfp u₀)
  simp only [hA, hdiv] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (Nat.cast_eq_zero.1 h) (hfp u₀).ne'
  · simpa [Finsupp.sum, fn, ps] using h

end GeneralLinearForms.Proofs₂.SatakeFiniteOrderQuotient
