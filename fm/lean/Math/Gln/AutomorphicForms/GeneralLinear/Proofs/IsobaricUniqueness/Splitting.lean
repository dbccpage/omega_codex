import Gln.AutomorphicForms.GeneralLinear.Proofs.IsobaricUniqueness.PrimePowerSummability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric Topology
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.IsobaricSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.IsobaricUniqueness

theorem dbl_val {k : Type} [Field k] [NumberField k] (κ : Pl k → ℂ) (v : Pl k) (hv : κ v = -1) (j : ℕ+) :
    ps 1 (dbl (one : Sys k) κ) (v, j) = 1 + (-1) ^ (j : ℕ) := by
  simp [ps, dbl, one, tw, hv]

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → EulerProductPoles.PowerSumPolePushforward → EulerProductPoles.St_pair → St_split := by
  intro hpo hq hq2 hpush hpair Θ hΘ k k' _ _ _ _ _ κ S S' hQL hO
  by_contra hne
  have hκ : ∀ v ∉ S, κ v = -1 := by
    intro v hv
    rcases hQL v hv with ⟨-, w, w', hww, hiff, -, -⟩ | ⟨h1, -⟩
    · exfalso
      have hw : w.under (𝓞 k) = v := (hiff w).mpr (Or.inl rfl)
      have hw' : w'.under (𝓞 k) = v := (hiff w').mpr (Or.inr rfl)
      refine hne ⟨w, fun h => hv ?_, w', hww, hw.trans hw'.symm⟩
      rw [← hw]; exact (hO w).mp h
    · exact h1
  have h1 := hpair Θ hΘ k' S' one one ((hΘ.api k').one S') ((hΘ.api k').one S')
  have h2 : HasSimplePoleOnLogDerivSeries (Ici 1) S' (ps 1 (res k' (one : Sys k))) 1 := by
    have e : (if EqOff S' (one : Sys k') one then (1 : ℂ) else 0) = 1 := if_pos fun _ _ => rfl
    rw [e] at h1
    have e2 : (fun p => ps 1 (one : Sys k') p * conj (ps 1 (one : Sys k') p)) = ps 1 (res k' (one : Sys k)) := by
      funext p; simp [ps, res, one]
    rw [← e2]; exact h1
  have h3 := hpush k k' κ S S' one (Ici 1) 1 hQL hO h2
  have hP := hpo (PlaceExponentPair k) Qp (GeneralLinearForms.Proofs₂.IsobaricSumUniqueness.one_lt_placeNorm₄ hq)
  have hf : ∀ p : PlaceExponentPair k, p.1 ∉ S → ‖ps 1 (dbl (one : Sys k) κ) p‖ ≤ 2 ∧
      ((p.2 : ℕ) = 1 → ps 1 (dbl (one : Sys k) κ) p = 0) := by
    intro p hp
    obtain ⟨v, j⟩ := p
    rw [dbl_val κ v (hκ v hp) j]
    refine ⟨?_, fun hj => ?_⟩
    · calc ‖(1 : ℂ) + (-1) ^ (j : ℕ)‖ ≤ ‖(1 : ℂ)‖ + ‖((-1 : ℂ)) ^ (j : ℕ)‖ := norm_add_le _ _
        _ = 2 := by simp; norm_num
    · simp only at hj
      rw [hj]; norm_num
  have h4 : HasSimplePoleOnLogDerivSeries (Ici 1) S (ps 1 (dbl (one : Sys k) κ)) 0 :=
    hP.mono (Ioi (9 / 10)) (Ici 1) _ _ (fun t (ht : (1 : ℝ) ≤ t) => by show (9 / 10 : ℝ) < t; linarith)
      (hP.conv _ (9 / 10) (fun x hx => summable_higher_prime_powers hq hq2 S _ hf x hx))
  exact one_ne_zero (hP.uniq _ _ _ h3 h4)

end GeneralLinearForms.Proofs₂.IsobaricSplitting
