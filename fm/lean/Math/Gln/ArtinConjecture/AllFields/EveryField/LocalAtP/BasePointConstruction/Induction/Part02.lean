import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.Height
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem exists_nonunit_chart_deformedCharacter_tau (s : Seeds D) {a n : ℕ} (f : Fin (n + 1) → R0 O n) (hf : ∀ x, MvPowerSeries.constantCoeff (f x) = 0 ∧ f x ≠ 0)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v)) (det : (Matrix.of fun v w : T => γ v.1 (tau w.1)).det ≠ 0)
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (he0 : ∀ w ∈ T, ∀ i, MvPowerSeries.constantCoeff (e w i) = 0)
    (hTa : ∀ w ∈ T, w.place.prime s.F' ⊆ D.all.set)
    {R : Type} [CommRing R] [IsDomain R] [IsCNL R] [Algebra (FirstStepSeriesRing O n T) R] [IsLocalHom (algebraMap (FirstStepSeriesRing O n T) R)]
    (heq : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (frob w)) - 1) ^ i.1)
    (w' : D.K.Prime) (hw' : ¬ Wild w') (hw : ∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') :
    ∃ η : Fin (n + 1) → R, (∀ i, ¬ IsUnit (η i)) ∧ ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (tau w')) =
      1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x (frob w')) - 1) ^ i.1 := by
  have C {z : R0 O n} (h : MvPowerSeries.constantCoeff z = 0) : algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z) ∈ maximalIdeal R := fun u => by
    simpa [h] using ((isUnit_of_map_unit _ _ u).map MvPowerSeries.constantCoeff).map MvPowerSeries.constantCoeff
  have c := DeformedCharacterContinuity.char s a (fun x => (hf x).1) hTa hγ (algebraMap (FirstStepSeriesRing O n T) R) (fun x => C (hf x).1) fun i u => by
    simpa using (isUnit_of_map_unit _ _ u).map MvPowerSeries.constantCoeff
  obtain ⟨w, m, same⟩ := hw
  exact ChartTransfer.chart_move (χ := fun g x => algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n f T γ x g)) s.galois.le (fun g a h b => funext fun x => (c x).1.mul g a h b)
    (fun g a => funext fun x => (c x).1.anti g a) (fun g _ x => (c x).2 g) (fun x => DeformedCharacterContinuity.cont_k (c x).1) (hTa w m) (hT w m) hw' same (fun i => C (he0 w m i)) (heq w m)

end ArtinAllFieldsProofs.GrowthAtP
