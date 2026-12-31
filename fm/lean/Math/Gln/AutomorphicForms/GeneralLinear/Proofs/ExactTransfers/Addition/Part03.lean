import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.MaximalParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_addS
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

theorem main : LocalZetaFunction.LevelIffLocalLevel → ExactTransfers.St_max → ExactTransfers.ClassInfinitesimalCharacterUnique₂ → ExactTransfers.AdditivityOfAdditiveExponents := by
  intro levj mx inU k _ _ ⟨p, p1, p2, p3, _⟩ c d W τ l l' L hW h1 h2 ⟨b, h3, e⟩
  have key : ∀ (f : Form k) l, Eigen f → HasInfinitesimalCharacter τ f.φ l → p f τ = l := fun f l hE hl => by
    obtain ⟨g, -, g2, ⟨_, -, M, -, hL⟩, g4, -⟩ := mx k f hE
    choose m hm using g4
    obtain ⟨S, a, hP⟩ := ExactTransfers_max.par (f := g) (g2.mono fun _ ⟨r, _, r2⟩ => ⟨r, r2⟩)
    obtain ⟨ε, e0, e1⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ S, ε ≤ ‖pv v M.val‖ := by
      have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ S, ε ≤ ‖pv v M.val‖ := (eventually_all_finset S).2 fun v _ =>
        nhdsWithin_le_nhds (eventually_le_nhds (norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero))
      exact (eventually_mem_nhdsWithin.and this).exists
    rw [p1 f g g2, p2 S ε g a m e0 hP (fun v hv x hx hn y => (levj k v _ M g.φ).1 (fun y g hy => hL y g ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩) x
      ⟨hx, fun a b => (hn a b).trans (e1 v hv)⟩ y) hm]
    exact (inU k f g τ _ _ g2 hl (hm τ)).symm
  have := p3 c d W hW τ
  rw [key c l (hW.mono fun v ⟨a, _, ha, _⟩ => ⟨a, ha⟩) h1, key d l' (hW.mono fun v ⟨_, a, _, ha, _⟩ => ⟨a, ha⟩) h2] at this
  rw [e, ← this]
  exact Finset.sum_congr rfl fun i _ => by rw [key (W.f i) (b i) (hW.mono fun v ⟨_, _, _, _, b, hb, _⟩ => ⟨b i, hb i⟩) (h3 i)]

end GeneralLinearForms.Proofs₂.ExactTransfers_addS
