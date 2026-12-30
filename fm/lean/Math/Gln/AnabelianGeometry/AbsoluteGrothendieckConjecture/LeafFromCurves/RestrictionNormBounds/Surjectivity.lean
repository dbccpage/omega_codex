import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.RestrictionNormBounds.PreimageIdentity

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem restriction_surjective_of_openSubgroupInheritsHypotheses (hsub : SubAuxiliaryStatement) (hinv : CoordinateSystemHasInverse) (hN : W4Norm S) (hall : DiscAll S)
    (hk : D.RestrictionMapIdentities₂) : D.Pjt := by
  intro n hT
  have hTm : S.T ⊆ (S.lat (n + S.g) : Set (padicRationalSpace p S.h)) :=
    fun a ha => S.lat_mono (Nat.le_add_right n S.g) (hT ha)
  obtain ⟨_, _, Z', F', hZ', _, _, hrep', hsurj', hnorm', hsm'⟩ := hall (n + S.g) hTm
  obtain ⟨_, _, Z, F, hZ, _, _, hrep, hsurj, hnorm, _⟩ := hall n hT
  obtain ⟨W', hWc, hWZ, hZW⟩ := hinv Cp S.g Z' hZ'
  have hω := fun i => exists_series_subst_eq_scale hall hT hZ.1 hZ'.1 hrep hnorm hsurj' hnorm' hsm' i
  choose ω hωR hωn hωc hωZ using hω
  have hzI := intS_inverseLogScaledFamily (D := D) hN hk hZ'.1 hWc hWZ hrep' hnorm'
  have hzc := constantCoeff_inverseLogScaledFamily (D := D) (m := n + S.g) hWc
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i => gn (ω i)) with hMdef
  have hM1 : M < 1 := (Finset.sup'_lt_iff _).2 fun i _ => hωn i
  obtain ⟨ρ, hρ, hMρ⟩ := radii_above S.norm_p hM1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hρ0 : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hρ.1
  refine ⟨ρ, hρ, fun f hf => ?_⟩
  have hzs := fun i => isRestricted_and_gaussNorm_le_of_intS hρ0 hρ.2.1 (hzI i) (hzc i)
  obtain ⟨h1R, h1n⟩ := hsub Cp (Fin S.g) (Fin S.g) (fun _ => ρ) (fun _ => ρ)
    (inverseLogScaledFamily D (n + S.g) W') f (fun _ => hρ0) (fun _ => hρ0) hzc (fun i => (hzs i).1)
    (fun i => (hzs i).2) hf
  obtain ⟨h2R, h2n⟩ := hsub Cp (Fin S.g) (Fin S.g) (fun _ => ρ) (fun _ => 1) ω _
    (fun _ => hρ0) (fun _ => one_pos) hωc hωR
    (fun i => (Finset.le_sup' (fun i => gn (ω i)) (Finset.mem_univ i)).trans hMρ) h1R
  obtain ⟨x, hx, hxe⟩ := hsurj _ h2R
  refine ⟨x, hx, ?_, ?_⟩
  · show subst (primePowLogFamily D n) (ainfExpMap S x) = f
    rw [hxe]
    exact subst_primePowLog_inverseLogScaledFamily_eq_self hZ.1 hZ'.1 hWc hZW hωc hωZ f
  · rw [hnorm x hx _ h2R hxe]
    exact h2n.trans h1n

end

end AbsoluteGrothendieck.TiltCurvesLeaf
