import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GenericRadiusEigenvalues

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W72.TorsionTranslation Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem e1_tor_mul {ζ ξ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (hξ : IsPrimePowerTorsionPoint p ξ) : IsPrimePowerTorsionPoint p (ξ * ζ) := by
  obtain ⟨n, hn⟩ := hζ
  obtain ⟨k, hk⟩ := hξ
  refine ⟨n + k, fun i => ?_⟩
  rw [Pi.mul_apply, mul_pow, pow_add, pow_mul', pow_mul, hn, hk]
  simp

theorem e1_shift_shift {ζ ξ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (hξ : IsPrimePowerTorsionPoint p ξ) {f : padicComplexPowerSeries p h} (hf : ConvergesOnOpenPolydisc₂ p f) :
    shift p ξ (shift p ζ f) = shift p (ξ * ζ) f := by
  have h0 := e1_tor_mul hζ hξ
  obtain ⟨r1, hr1, -, hz1⟩ := exists_admissibleRadius_of_torsionPoint h0 (s := 0) zero_lt_one
  obtain ⟨r2, hr2, h12, hz2⟩ := exists_admissibleRadius_of_torsionPoint hζ hr1.2.1
  obtain ⟨r, hr, h23, hz⟩ := exists_admissibleRadius_of_torsionPoint hξ hr2.2.1
  refine eq_on_convergent_of_gaussNorm_bounded (fun f => shift p ξ (shift p ζ f)) (fun f => shift p (ξ * ζ) f)
    (fun f g hf hg => ⟨?_, torsionShift_add h0 hf hg⟩) (fun f g hf hg => ⟨?_, torsionShift_mul h0 hf hg⟩) (fun a => ?_)
    (fun j => ?_) hr (fun f hf => ⟨?_, ?_⟩) hf
  · rw [torsionShift_add hζ hf hg, torsionShift_add hξ (Hd_shift₂ hζ hf) (Hd_shift₂ hζ hg)]
  · rw [torsionShift_mul hζ hf hg, torsionShift_mul hξ (Hd_shift₂ hζ hf) (Hd_shift₂ hζ hg)]
  · simp only [torsionShift_C]
  · rw [torsionShift_X hζ, torsionShift_add hξ (Hd_C _) (Hd_mul₂ (Hd_C _) (Hd_X j)),
      torsionShift_mul hξ (Hd_C _) (Hd_X j), torsionShift_C, torsionShift_C, torsionShift_X hξ, torsionShift_X h0]
    simp only [Pi.mul_apply, map_sub, map_mul, map_one]
    ring
  · obtain ⟨m1, g1⟩ := shift_mem_and_gaussNorm_le hζ (rs_pos hr) (fun i => (hz2 i).trans h23) (hf r hr)
    obtain ⟨m2, g2⟩ := shift_mem_and_gaussNorm_le hξ (rs_pos hr) hz m1
    exact ⟨m2, g2.trans g1⟩
  · exact shift_mem_and_gaussNorm_le h0 (rs_pos hr) (fun i => ((hz1 i).trans h12).trans h23) (hf r hr)

theorem e1_root {CC : Type} [Field CC] (io : ℂ_[p] →+* CC) {x : CC} {n : ℕ} (hx : x ^ p ^ n = 1) :
    ∃ z : ℂ_[p], x = io z := by
  have hn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hs := (IsAlgClosed.splits (Polynomial.X ^ p ^ n - Polynomial.C (1 : ℂ_[p])))
  have h0 : (Polynomial.X ^ p ^ n - Polynomial.C (1 : ℂ_[p])).map io ≠ 0 :=
    Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero hn 1)
  have hm : x ∈ ((Polynomial.X ^ p ^ n - Polynomial.C (1 : ℂ_[p])).map io).roots :=
    (Polynomial.mem_roots h0).mpr (by simp [hx])
  rw [hs.roots_map] at hm
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp hm
  exact ⟨z, hz.symm⟩

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

theorem e1_tau (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : W72.Lin io β) {ψ : AddChar (Fin h → ℤ_[p]) CC} (hψ : Tors β ψ) :
    ∃ (τ : PowerSeries CC → PowerSeries CC) (ξ : Fin h → ℂ_[p]), IsPrimePowerTorsionPoint p ξ ∧
      (∀ f, τ (PowerSeries.derivative (R := CC) f) = PowerSeries.derivative (R := CC) (τ f)) ∧
      (∀ f g, Hol β f → Hol β g → τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g) ∧
      τ PowerSeries.X = PowerSeries.X ∧ (∀ c, τ (PowerSeries.C c) = PowerSeries.C c) ∧
      (∀ f, PowerSeries.constantCoeff (τ f) = val β ψ f) ∧
      ∀ ζ f, IsPrimePowerTorsionPoint p ζ → ConvergesOnOpenPolydisc₂ p f → τ (res p io β ζ f) = res p io β (ξ * ζ) f := by
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h10⟩ := W71.Fn.fn_fun CC io h β hio hβ
  obtain ⟨⟨r0, hz0⟩, hval, hvam, hvC, hvX, -⟩ := h2 ψ hψ
  have hc := e1_cl hio hβ
  have hPD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F) := fun F hF => hol_deriv hc hF
  have hPadd : ∀ f g, Hol β f → Hol β g → Hol β (f + g) := fun f g hf hg => (holomorphicSubring hc).add_mem hf hg
  have hPmul : ∀ f g, Hol β f → Hol β g → Hol β (f * g) := fun f g hf hg => (holomorphicSubring hc).mul_mem hf hg
  have hPC : ∀ c, Hol β (PowerSeries.C c) := hol_C₂ hc.zero
  have hadd : ∀ f g, Hol β f → Hol β g → val β ψ (f + g) = val β ψ f + val β ψ g := fun f g hf hg =>
    (hvam f g hf hg).1
  have hmul : ∀ f g, Hol β f → Hol β g → val β ψ (f * g) = val β ψ f * val β ψ g := fun f g hf hg =>
    (hvam f g hf hg).2
  obtain ⟨n, hn⟩ := hψ.1
  choose ξ hξ using fun i : Fin h => e1_root io (hn (Pi.single i 1))
  have hξ' : IsPrimePowerTorsionPoint p ξ := ⟨n, fun i => io.injective (by rw [map_pow, ← hξ, hn, map_one])⟩
  refine ⟨tuG (val β ψ), ξ, hξ', valueTaylorSeries_derivative _, fun f g hf hg =>
    ⟨valueTaylorSeries_add (Hol β) _ hPD hadd f g hf hg, valueTaylorSeries_mul (Hol β) _ hPD hadd hPmul hmul f g hf hg⟩,
    valueTaylorSeries_X _ hvC hvX, valueTaylorSeries_C _ hvC, fun f => ?_, fun ζ f hζ hf => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_valueTaylorSeries]
    simp
  · have hz := tau_root io hio ψ hψ.1 ξ hξ
    rw [res, res, ← e1_shift_shift hζ hξ' hf]
    exact th_eq io β ψ ξ _ (th_iter io β ψ ξ hz hPD hPadd hPmul hPC hadd hmul hvC
      (fun g hg => (h10 g hg).1) (fun g hg => (h10 g hg).2 ψ ξ hψ hξ) · _ (Hd_shift₂ hζ hf))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
