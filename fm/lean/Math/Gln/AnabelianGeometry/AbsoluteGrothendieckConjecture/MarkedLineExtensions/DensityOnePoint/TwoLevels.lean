import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.GoodPlaceResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.PointComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LegendreCurvesDensity.DensityOnePrimes

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

theorem d1_fin {k : Type} [Field k] [NumberField k] {m : ℕ}
    (n : ∀ i j : Fin (m + 2), i < j → HeightOneSpectrum (𝓞 k) →₀ ℤ) :
    {v | ¬ ∀ i j : Fin (m + 2), ∀ h : i < j, n i j h v = 0}.Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    Set.finite_iUnion fun h => (n i j h).support.finite_toSet) ?_
  intro v hv
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨i, j, h, hne⟩ := hv
  exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨h, by simpa using hne⟩⟩⟩

theorem d1_main (hEx : MarkedClassesExistUnique) (hL : EigenbasisWeightCount) : LinesAtDensityOne := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e d P hE hBig hε hMk hd hVal hP hgood
  have hElt : IsImageOfUnit (d 0 1) 1 := ((hEx k E pr ε m x hε hMk).2 d d hd hd).2
  choose n hn using hVal
  have hP' : NumberField.Set.HasDirichletDensity {v | v ∈ P ∧ ∀ i j : Fin (m + 2), ∀ h : i < j, n i j h v = 0} 1 :=
    AbsoluteGrothendieck.LegendreCurvesDensity.ae_two (Q := fun v => v ∈ P) (Q' := fun v => ∀ i j : Fin (m + 2), ∀ h : i < j, n i j h v = 0)
      hP (AbsoluteGrothendieck.LegendreCurvesDensity.ae_cof (d1_fin n)) fun _ a b => ⟨a, b⟩
  have hres : ∀ v ∈ {v | v ∈ P ∧ ∀ i j : Fin (m + 2), ∀ h : i < j, n i j h v = 0}, ∃ a : Fin (m + 2) → 𝓞 k,
      a 0 = 0 ∧ a 1 = 1 ∧ ∀ i j, i < j → Res (d i j) v (a j - a i) := by
    intro v hv
    obtain ⟨K, _, _, w, y, hG⟩ := hgood v hv.1
    refine go_res hL hε hMk hd hG fun i j hij M => ?_
    have h1 := (hn i j hij v M).dvd
    rw [hv.2 i j hij, zero_sub] at h1
    exact dvd_neg.1 h1
  obtain ⟨p, hp0, hp1, hpe⟩ := configurationKummerClassTheorem_holds k e m d _ hE hBig hElt (fun i j h => ⟨n i j h, hn i j h⟩) hP' hres
  have hpu : ∀ j : Fin (m + 2), 0 < j → ∃ u : kˣ, (u : k) = p j ∧ IsImageOfUnit (d 0 j) u := by
    intro j hj
    obtain ⟨u, hu, he⟩ := hpe 0 j hj
    exact ⟨u, by rw [hu, hp0, sub_zero], he⟩
  refine ⟨p, hp0, hp1, ?_, hpe, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨u, hu, -⟩ := hpe i j h
      exact u.ne_zero (by rw [hu, hij, sub_self])
    · obtain ⟨u, hu, -⟩ := hpe j i h
      exact u.ne_zero (by rw [hu, hij, sub_self])
  · intro v K _ _ w y hG hv j
    by_cases hj : j = 0
    · subst hj; simp [uu, hp0]
    obtain ⟨u, hu, he⟩ := hpu j (Fin.pos_iff_ne_zero.2 hj)
    have h1 := hv 0 j (Fin.pos_iff_ne_zero.2 hj)
    rw [hp0, sub_zero, ← hu] at h1
    have := pt_cong hL hε hMk hd hG j (Fin.pos_iff_ne_zero.2 hj) u he h1
    rwa [hu] at this
  · intro v K _ _ w y hI hy hl j
    by_cases hj : j = 0
    · subst hj; simp [uu, hp0]
    obtain ⟨u, hu, he⟩ := hpu j (Fin.pos_iff_ne_zero.2 hj)
    rw [← hu]
    exact pt_eq hL hε hMk hd hI hy hl j (Fin.pos_iff_ne_zero.2 hj) u he

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
