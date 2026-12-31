import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicMaassFormWithCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem main : ConverseTheoremPreliminaries.St_base → TwistsAndSmoothing.IntegerLevelIdeleExists → ClassicalMaassForms.ClassicalCuspFunctionProperties → ClassicalMaassForms.St_ext → ClassicalMaassForms.AdelisationInfinitesimalCharacter → ClassicalMaassForms.AdelisationBoundedInvariant → ClassicalMaassForms.AdelisationContinuous → ClassicalMaassForms.ClassicalCuspidalImpliesAdelic → ClassicalMaassForms.St_q0 → ClassicalMaassForms.St_y1 → ClassicalHecke.St_k0 → ClassicalHecke.MaassFormAdelicFunction := by
  intro hb hlv hcf hext h1 h2 h3 hcu hq0 hy1 hk0 _ n N χ l φ τ e hM
  obtain ⟨hn0, ⟨hn, hN, hC, hI⟩, hχ⟩ := hM
  obtain ⟨_, hcuR, hrot, hsc, hx⟩ := hcf (n + 1) N φ hC
  have hinv : ∀ σ, GaR {Fin.last n} N σ → ∀ g, φ (integralToRealGL σ * g) = φ g := by
    intro σ hσ g
    have hr := hσ (Fin.last n) rfl
    have ha : ∀ b : Fin n, (N : ℤ) ∣ σ.val (Fin.last n) b.castSucc := by
      intro b
      have := hr b.castSucc
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last b).ne', sub_zero] at this
    have hl : ((σ.val (Fin.last n) (Fin.last n) : ℤ) : ZMod N) = 1 := by
      have := hr (Fin.last n)
      rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 this
      push_cast at h'
      exact sub_eq_zero.1 h'
    rw [hχ σ ha g, hl, map_one, one_mul]
  obtain ⟨Φ, hX⟩ := hext (n + 1) τ {Fin.last n} N φ hN hinv
  obtain ⟨⟨M, hMi, hMv⟩, _⟩ := hlv ℚ N hN
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2 (n + 1) τ e {Fin.last n} N φ Φ hX
  have hlev := b4 M hMv
  have hcont := h3 (n + 1) τ {Fin.last n} N φ Φ M hX hI.2.1 hlev
  refine ⟨M, Φ, ⟨hMi, ?_, fun v hv => absurd (Set.mem_univ v) hv⟩, hMv,
    ⟨hcont, b1 hC.bdd, hcu (n + 1) τ {Fin.last n} N φ Φ hN hX hcont hcuR, b3 hsc, hlev, b2 hrot, h1 (n + 1) τ e {Fin.last n} N φ Φ l hX hI⟩,
    hk0 n N χ τ e φ Φ hn0 hN hχ hX, ?_⟩
  · intro v
    rw [hMv v]
    exact ((hb.bas ℚ).nrm v _).1.2 (natCast_mem _ N)
  · intro x hx'
    rw [hX.2.1 _ ((hy1 (n + 1) τ e {Fin.last n} N).2.2.2.1 x hx'), ((hq0 (n + 1) τ e).1 x).1]

end GeneralLinearForms.Proofs₂.AdelicMaassFormWithCharacter
