import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedCharacterUniqueness
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.EllipticNorms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedTrace.OneLevel
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedTrace.Generators
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TwistedTrace.Isolation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}

theorem Marked.shintaniIdentity_of_marked (hd : d.Prime) (tc : IsTotallyComplex k) {hn : 0 < n} {τ T} (h : Marked C hn τ T) {e : SimpleTraceFormula.LocalCyclicExtension v w d} (o : Over C e) :
    ShintaniIdentity e (τ.loc v) (T.loc w) := by
  letI := (AutomorphicRepresentationsGL.incl C.le).toAlgebra
  obtain ⟨_, fr, -, -, hsp, -⟩ := SimpleTraceFormula.eta k k' d s σ η C hd tc
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := hd.pos; omega⟩
  have ex : SimpleTraceFormula.IsExt e.ι := ⟨o.cont, o.ext⟩
  obtain ⟨ns, σ', ord, gen⟩ := Tr.exists_gen hd fr hn e ex
  obtain ⟨v₁, t, l, sp, hl⟩ := h.ssc
  choose Λ tw eq using Tr.level hd fr ord hn ex ns gen h.down (BaseChangeAndInduction.Main.glob k n τ v hn).2.2.2.2.2.2.2.2.2.2.2.2 ((hsp _).1 sp) hl (Tr.eventually_isNorm e)
    (fun _ => Tr.up_eq hd tc h) fun _ un iso => (Tr.down_eq hd tc h un (iso.mono fun u a b => a ((hsp u).1 b)) o).imp_left fun i => SimpleTraceFormula.SpectralComparison.BaseChangeLocalConclusion.in_iso (i _ sp) hl
  by_cases! z : ∀ φ f, Matches e φ f → (∀ g, f g ≠ 0 → IsNorm e g.val.det) → 0 = trR (SimpleTraceFormula.SpectralComparison.mv n v) (τ.loc v) f
  · exact ⟨0, Tr.isTw_zero .., z⟩
  obtain ⟨φ₀, f₀, M₀, o₀, ne⟩ := z
  have bi {F : Type} [Field F] [NumberField F] {u : Pl F} {f : GLv (Fin n) u → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : ∃ U : OpenSubgroup _, SimpleTraceFormula.BiInv U.1 f :=
    ((SimpleTraceFormula.operatorDatum _ (SimpleTraceFormula.SpectralComparison.mv n u) SimpleTraceFormula.lGrp_GLv).1 f h).elim fun U k => ⟨⟨U, k.1⟩, k.2.2⟩
  obtain ⟨⟨U₀, a₀⟩, V₀, b₀⟩ := bi M₀.down, bi M₀.up
  refine ⟨_, tw U₀ V₀, fun φ f M o => mul_right_cancel₀ ne.symm ?_⟩
  obtain ⟨⟨U, a⟩, V, b⟩ := bi M.down, bi M.up
  have := ((tw U₀ V₀).unique e hn (BaseChangeAndInduction.Main.glob k' n T w hn).1 (tw (U₀ ⊓ U) (V₀ ⊓ V)) M.up M₀.up).trans (mul_comm _ _)
  rwa [eq _ _ _ _ M₀ o₀ a₀ b₀, eq (U₀ ⊓ U) (V₀ ⊓ V) _ _ M₀ o₀ (fun g m => a₀ g m.1) fun g m => b₀ g m.1,
    eq (U₀ ⊓ U) (V₀ ⊓ V) _ _ M o (fun g m => a g m.2) fun g m => b g m.2] at this

end ArtinSoluble.X.CyclicBaseChange₂
