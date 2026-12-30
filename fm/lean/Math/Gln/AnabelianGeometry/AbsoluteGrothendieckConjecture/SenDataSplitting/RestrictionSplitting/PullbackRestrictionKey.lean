import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.Rescaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SplittingStatement

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {S : W4Base p Cp G} {L : LeafData S}

theorem single_lat (k : Fin S.h) : (Pi.single k (1 : ℚ_[p]) : padicRationalSpace p S.h) ∈ S.lat 0 := by
  show ∀ i, ‖(Pi.single k (1 : ℚ_[p]) : padicRationalSpace p S.h) i‖ ≤ (p : ℝ) ^ 0
  intro i
  rw [pow_zero]
  by_cases hi : i = k
  · subst hi; simp
  · simp [Pi.single_apply, hi]

theorem toV_single_eq_single_rational {h : ℕ} (k : Fin h) :
    toV p (Pi.single k (1 : ℤ_[p])) = (Pi.single k (1 : ℚ_[p]) : padicRationalSpace p h) := by
  funext i
  by_cases hi : i = k
  · subst hi; simp [toV]
  · simp [toV, Pi.single_apply, hi]

theorem single_comp_fin_cast {h h' : ℕ} (hh : h = h') (k : Fin h') :
    (Pi.single k (1 : ℤ_[p]) : Fin h' → ℤ_[p]) ∘ Fin.cast hh = Pi.single (Fin.cast hh.symm k) 1 := by
  subst hh
  rfl

theorem restrictionSplitting_key (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (ξ : Fin S.g → PowerSeries Cp)
    (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hξa : ∀ a : Fin S.h → ℤ_[p], MvPowerSeries.subst ξ (Y.ua (toV p a)) = es (S.be (toV p a)))
    (l : Cp) (β : (Fin (d + 1 + e) → ℤ_[p]) → Cp)
    (hβ : ∀ k : Fin (d + 1 + e), l * S.be (toV p (Pi.single (Fin.cast O.hh.symm k) 1)) = β (Pi.single k 1))
    (f : padicComplexPowerSeries p (d + 1 + e)) :
    PowerSeries.rescale l (MvPowerSeries.subst ξ (iwasawaPullbackCp O Y f)) = onS O.io β f := by
  have hξ : MvPowerSeries.HasSubst ξ := MvPowerSeries.hasSubst_of_constantCoeff_zero hξ0
  have hb : MvPowerSeries.HasSubst
      (fun i : Fin (d + 1 + e) => Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [map_sub, Y.unit_constantCoeff _ (single_lat _), map_one, sub_self]
  have hv : ∀ i : Fin (d + 1 + e), MvPowerSeries.subst ξ (Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1) =
      es (S.be (toV p (Pi.single (Fin.cast O.hh.symm i) 1))) - 1 := by
    intro i
    rw [← MvPowerSeries.coe_substAlgHom hξ, map_sub, map_one, MvPowerSeries.coe_substAlgHom,
      ← toV_single_eq_single_rational, hξa]
  unfold iwasawaPullbackCp onS
  rw [MvPowerSeries.subst_comp_subst_apply hb hξ]
  simp only [hv]
  rw [rescale_subst]
  · congr 1
    funext k
    rw [map_sub, map_one, rescaling_rescale_es, hβ]
  · intro k
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, es, PowerSeries.coeff_rescale]
    simp

end
end AbsoluteGrothendieck.W71.Ti
