import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.TorsorsToCurve.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.OneFormCoordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.FullStatementProof

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.TorsorsToCurve

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.OneFormCoordinates AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

theorem hyp_of_torsor (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (E : Fin (d + 1) → Fin (d + 1) → HH)
    (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (S : gaussFieldSetting p CC) (hg : S.g = d + 1)
    (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p])
    (D : Fin S.g → CC → CC) (j : HH →+* CC)
    (hK : isKummerData S ε r κ) (hD : isLogDerivations S D)
    (hJ2 : ∀ a, j (extensionVar K d HH a) = S.y (Fin.cast hg.symm a))
    (hJ3 : ∀ k a, j (D' k a) = (S.y (Fin.cast hg.symm k))⁻¹ * D (Fin.cast hg.symm k) (j a))
    (hT : hasTorsorData S ε D d hg j E) (hne : ∃ a k, E a k ≠ 0) :
    closedFormMatrixHypotheses D' (extensionVar K d HH) E := by
  obtain ⟨h, P, f, rf, ka, w, la, m', hm', hdat, hlim, hM2, hM3, hJ4⟩ := hT
  have hC := logDerivLimitTheoremOfKummerData_thm p CC S ε r κ D h P f rf ka w hK hD hdat
  obtain ⟨D'', θ, E', hD'', hθ, hE', -, hcl, hsum, hwedge, -, -⟩ :=
    (hC.2 la hlim).2.2.2 hM2 m' hm' hM3 d hg
  have hjE : ∀ a k, j (E a k) = ((E' a k : S.FF) : CC) := fun a k => (hJ4 a k).trans (hE' a k).symm
  have hjD : ∀ k (z : HH) (e : S.FF), j z = e → j (D' k z) = ((D'' k e : S.FF) : CC) := by
    intro k z e hz
    rw [hJ3, hz, hD'']
  have hinj : Function.Injective j := j.injective
  refine ⟨?_, ?_, ?_, hne⟩
  · intro a k l
    apply hinj
    rw [hjD l _ _ (hjE a k), hjD k _ _ (hjE a l), hcl a k l]
  · intro k
    apply hinj
    have h0 := congrArg (fun z : S.FF => (z : CC)) (hsum k)
    simp only [map_sum, map_mul, map_zero, hJ2, hjE, ← hθ]
    exact_mod_cast h0
  · intro a b k l
    apply hinj
    have h0 := congrArg (fun z : S.FF => (z : CC)) (hwedge a b k l)
    simp only [map_mul, hjE]
    exact_mod_cast h0

theorem curveOfTorsors_thm : curveOfTorsors := by
  intro K _ _ _ _ hdisc d HH _ _ _ _ D' I _ m E Γ _ x p _ CC _ _ _ _ _ S hg ε r κ D j
    hD'ext hK hD _ hJ2 hJ3 hE h3 h4 h5
  have hfeed : ∀ i, (∀ a k, E i a k = 0) ∨ closedFormMatrixHypotheses D' (extensionVar K d HH) (E i) := by
    intro i
    by_cases h0 : ∀ a k, E i a k = 0
    · exact Or.inl h0
    · right
      rcases hE i with h1 | hT
      · exact absurd h1 h0
      · push Not at h0
        exact hyp_of_torsor K d HH D' (E i) p CC S hg ε r κ D j hK hD hJ2 hJ3 hT h0
  obtain ⟨yv, ρ, hdat⟩ := rankOneDataOfClosedForms_thm K d HH D' I m E Γ x hD'ext hfeed h3 h4 h5
  exact ⟨yv, ρ, hdat, abAB_whole_thm K hdisc d HH D' I m E yv ρ Γ x hdat⟩

end AbsoluteGrothendieck.GaussFields.TorsorsToCurve

end
