import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nonarchimedeanAddGroup_mvPowerSeries_padicInt (σ : Type) : NonarchimedeanAddGroup (MvPowerSeries σ ℤ_[p]) where
  toIsTopologicalAddGroup := inferInstance
  is_nonarchimedean := by
    intro U hU
    have hU' : U ∈ Filter.pi fun _ : (σ →₀ ℕ) => nhds (0 : ℤ_[p]) := by
      have h : nhds (0 : MvPowerSeries σ ℤ_[p]) = Filter.pi fun _ : (σ →₀ ℕ) => nhds (0 : ℤ_[p]) :=
        nhds_pi
      rw [← h]; exact hU
    obtain ⟨I, hI, t, ht, hsub⟩ := Filter.mem_pi.1 hU'
    choose W hW using fun i : σ →₀ ℕ => NonarchimedeanAddGroup.is_nonarchimedean (t i) (ht i)
    let H : AddSubgroup (MvPowerSeries σ ℤ_[p]) :=
      AddSubgroup.pi (f := fun _ : σ →₀ ℕ => ℤ_[p]) I (fun i => (W i).toAddSubgroup)
    have hH : (H : Set (MvPowerSeries σ ℤ_[p])) = I.pi fun i => (W i : Set ℤ_[p]) :=
      AddSubgroup.coe_pi (f := fun _ : σ →₀ ℕ => ℤ_[p]) I _
    refine ⟨⟨H, ?_⟩, ?_⟩
    · show IsOpen (H : Set (MvPowerSeries σ ℤ_[p]))
      rw [hH]
      exact isOpen_set_pi hI (fun i _ => (W i).isOpen)
    · intro x hx
      have hx' : x ∈ (H : Set (MvPowerSeries σ ℤ_[p])) := hx
      rw [hH] at hx'
      exact hsub fun i hi => hW i (hx' i hi)

theorem subst_cont {σ τ : Type} {a : σ → MvPowerSeries τ ℤ_[p]} (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.subst a : MvPowerSeries σ ℤ_[p] → MvPowerSeries τ ℤ_[p]) := by
  apply continuous_pi
  intro e
  let c : (σ →₀ ℕ) → ℤ_[p] := fun d => MvPowerSeries.coeff e (d.prod fun s n => a s ^ n)
  have hfin := MvPowerSeries.coeff_subst_finite ha (fun _ => (1 : ℤ_[p])) e
  have hc : (fun d : σ →₀ ℕ => MvPowerSeries.coeff d (fun _ => (1 : ℤ_[p])) •
      MvPowerSeries.coeff e (d.prod fun s n => a s ^ n)) = c := funext fun d => one_mul _
  rw [hc] at hfin
  have hT : (Function.support c).Finite := hfin
  have key : ∀ f : MvPowerSeries σ ℤ_[p], MvPowerSeries.coeff e (MvPowerSeries.subst a f) =
      ∑ d ∈ hT.toFinset, MvPowerSeries.coeff d f • c d := by
    intro f
    rw [MvPowerSeries.coeff_subst ha]
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Set.Finite.coe_toFinset]
    intro h
    apply hd
    simp [c, h]
  show Continuous fun f => MvPowerSeries.coeff e (MvPowerSeries.subst a f)
  rw [funext key]
  exact continuous_finsetSum _ fun d _ =>
    (MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] d).smul continuous_const

theorem bin_cont :
    Continuous (fun a : ℤ_[p] => (PowerSeries.binomialSeries ℤ_[p] a : MvPowerSeries Unit ℤ_[p])) := by
  apply continuous_pi
  intro s
  show Continuous fun a : ℤ_[p] => Ring.choose a (s ()) • (1 : ℤ_[p])
  simpa using PadicInt.continuous_choose (s ())

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings
