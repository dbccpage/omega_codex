import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Matching
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedCharacterUniqueness
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)

theorem ShintaniIdentity.chr {π π' : Rp (GLv (Fin n) u)} {P : Rp (GLv (Fin n) w)} (hd : 0 < d) (good : P.Good) (sc : AutomorphicRepresentationsGL.SC π) (sc' : AutomorphicRepresentationsGL.SC π') (h : ShintaniIdentity e π P) (h' : ShintaniIdentity e π' P)
    (op : IsOpen {g : GLv (Fin n) u | IsNorm e g.val.det})
    (norm : ∀ γ : GLv (Fin n) u, SimpleTraceFormula.Ell γ → IsNorm e γ.val.det → ∃ δ, Commute δ (e.j n γ) ∧ SimpleTraceFormula.nrm (e.θ n) d δ = e.j n γ) :
    ∃ c : ℂ, (∀ g, SimpleTraceFormula.Ell g → IsNorm e g.val.det → SimpleTraceFormula.chr π' g = c * SimpleTraceFormula.chr π g) ∨ ∀ g, SimpleTraceFormula.Ell g → IsNorm e g.val.det → SimpleTraceFormula.chr π g = c * SimpleTraceFormula.chr π' g := by
  obtain ⟨Λ, t, h⟩ := h
  obtain ⟨Λ', t', h'⟩ := h'
  have S := (SimpleTraceFormula.supercuspidalCoefficients_holds F u n (SimpleTraceFormula.SpectralComparison.mv n u) sc.1).2
  have val : ∀ γ, SimpleTraceFormula.Ell γ → IsNorm e γ.val.det → (∀ᶠ g : GLv (Fin n) u in 𝓝 γ, IsNorm e g.val.det) →
      ∃ φ, ∃ c ≠ 0, IsLocallyConstantCompactSupport₂ φ ∧ Λ φ = c * SimpleTraceFormula.chr π γ ∧ Λ' φ = c * SimpleTraceFormula.chr π' γ := fun γ ell nm near => by
    obtain ⟨δ, a, b⟩ := norm γ ell nm
    obtain ⟨V, φ, o, c, m, sub, mt⟩ := exists_matches e sc.1 hd ell a b
      ((near.and ((SimpleTraceFormula.conjugationProperFinitePlace_holds F u n sc.1).2.1.eventually_mem ell)).and (((S π sc).2.2.1 γ ell).2.2.and ((S π' sc').2.2.1 γ ell).2.2))
    have tr : ∀ ρ, AutomorphicRepresentationsGL.SC ρ → (∀ g ∈ V, SimpleTraceFormula.chr ρ g = SimpleTraceFormula.chr ρ γ) → trR (SimpleTraceFormula.SpectralComparison.mv n u) ρ (V.indicator 1) = (SimpleTraceFormula.SpectralComparison.mv n u).real V * SimpleTraceFormula.chr ρ γ := fun ρ s k => by
      rw [(S ρ s).2.2.2.1 _ mt.down fun g m => (sub (closure_minimal Set.support_indicator_subset c.isClosed m)).1.2, ← Complex.real_smul,
        ← integral_indicator_const _ o.measurableSet]
      exact integral_congr_ae (.of_forall fun g => by by_cases m : g ∈ V; exacts [by simp [m, k g m], by simp [m]])
    have sp := fun g (ne : V.indicator (1 : GLv (Fin n) u → ℂ) g ≠ 0) => (sub (Set.mem_of_indicator_ne_zero ne)).1.1
    exact ⟨φ, _, Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨o.measure_ne_zero (SimpleTraceFormula.SpectralComparison.mv n u) ⟨γ, m⟩, c.measure_ne_top⟩), mt.up,
      (h _ _ mt sp).trans (tr π sc fun _ m => (sub m).2.1), (h' _ _ mt sp).trans (tr π' sc' fun _ m => (sub m).2.2)⟩
  by_cases z : ∀ g, SimpleTraceFormula.Ell g → IsNorm e g.val.det → SimpleTraceFormula.chr π g = 0
  · exact ⟨0, .inr (by simpa using z)⟩
  push Not at z
  obtain ⟨γ, ell, nm, z⟩ := z
  refine ⟨SimpleTraceFormula.chr π' γ / SimpleTraceFormula.chr π γ, .inl fun g a b => ?_⟩
  obtain ⟨φ, c, c0, l, e1, e2⟩ := val γ ell nm (op.eventually_mem nm)
  obtain ⟨ψ, c', c1, l', e3, e4⟩ := val g a b (op.eventually_mem b)
  have := t.unique e sc.1 good t' l l'
  rw [e1, e2, e3, e4] at this
  rw [div_mul_eq_mul_div, eq_div_iff z]
  exact mul_left_cancel₀ (mul_ne_zero c0 c1) (by linear_combination this)

end ArtinSoluble.X.CyclicBaseChange₂
