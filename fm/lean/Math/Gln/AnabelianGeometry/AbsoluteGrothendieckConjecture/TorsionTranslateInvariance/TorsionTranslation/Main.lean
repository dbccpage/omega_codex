import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslation.TranslationFormula

namespace AbsoluteGrothendieck.W72.TorsionTranslation
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem tau_root {CC : Type} [NontriviallyNormedField CC] {p : ℕ} [Fact p.Prime] {h : ℕ}
    (io : ℂ_[p] →+* CC) (hio : ∀ a, ‖io a‖ = ‖a‖) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (hn : ∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) (ζ : Fin h → ℂ_[p]) (hζ : ∀ i, ψ (Pi.single i 1) = io (ζ i)) :
    ∀ i, ‖ζ i - 1‖ < 1 := by
  obtain ⟨n, hn⟩ := hn
  intro i
  have hinj : Function.Injective io := fun x y hxy => by
    have e := hio (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at e
    exact sub_eq_zero.1 (norm_eq_zero.1 e.symm)
  have e1 : io (ζ i ^ p ^ n) = io 1 := by rw [map_pow, ← hζ, hn, map_one]
  exact AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ n (ζ i) (hinj e1)

theorem tau_main (p : ℕ) [Fact p.Prime] : TorsionTranslationReduction p := by
  intro hFun CC _ _ _ _ _ io h β hio hLin ψ hψ
  obtain ⟨h1, h2, -, -, -, -, -, -, -, h10⟩ := hFun CC io h β hio hLin
  obtain ⟨⟨r0, hz0⟩, hval, hvam, hvC, hvX, -⟩ := h2 ψ hψ
  have hPD : ∀ F, Hol β F → Hol β (PowerSeries.derivative (R := CC) F) := fun F hF r hr =>
    (h1 r hr F F (hF r hr) (hF r hr)).2.2.1
  have hPadd : ∀ f g, Hol β f → Hol β g → Hol β (f + g) := fun f g hf hg r hr =>
    (h1 r hr f g (hf r hr) (hg r hr)).1
  have hPmul : ∀ f g, Hol β f → Hol β g → Hol β (f * g) := fun f g hf hg r hr =>
    (h1 r hr f g (hf r hr) (hg r hr)).2.1
  have hβ0 : β 0 = 0 := by rw [hLin 0]; simp
  have hPC : ∀ c, Hol β (PowerSeries.C c) := fun c r hr =>
    ⟨{0}, fun _ => PowerSeries.C c, by simp [hβ0, expSeries_zero₅], fun _ _ => conv_C c⟩
  have hadd : ∀ f g, Hol β f → Hol β g → val β ψ (f + g) = val β ψ f + val β ψ g := fun f g hf hg =>
    (hvam f g hf hg).1
  have hmul : ∀ f g, Hol β f → Hol β g → val β ψ (f * g) = val β ψ f * val β ψ g := fun f g hf hg =>
    (hvam f g hf hg).2
  refine ⟨tuG (val β ψ), fun f hf => ⟨hol_valueTaylorSeries hz0 hval hPD hf, valueTaylorSeries_derivative _ _, fun g hg =>
    ⟨valueTaylorSeries_add (Hol β) _ hPD hadd f g hf hg, valueTaylorSeries_mul (Hol β) _ hPD hadd hPmul hmul f g hf hg⟩⟩,
    valueTaylorSeries_X _ hvC hvX, valueTaylorSeries_C _ hvC, fun f ζ hf hζ => ?_⟩
  have hz := tau_root io hio ψ hψ.1 ζ hζ
  refine ⟨shift_tate hz hf, th_eq io β ψ ζ f (th_iter io β ψ ζ hz hPD hPadd hPmul hPC hadd hmul hvC
    (fun g hg => (h10 g hg).1) (fun g hg => (h10 g hg).2 ψ ζ hψ hζ) · f hf)⟩


end
end AbsoluteGrothendieck.W72.TorsionTranslation
