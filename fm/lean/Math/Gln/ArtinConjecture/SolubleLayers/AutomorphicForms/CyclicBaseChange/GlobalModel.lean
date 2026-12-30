import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.CMRealisation
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.MarkedForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.TraceIdentity
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.LocalModel
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction LocalLanglandsCorrespondence
open AutomorphicTensorProduct hiding Pl
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k] [NumberField k'] {d n : ℕ} {s σ η} (C : AutomorphicRepresentationsGL.CycExt k k' d s σ η) {v : Pl k} {w : Pl k'}
  {P : Ideal Zb} (hP : P.IsMaximal)

theorem shintani_of_restriction (hd : d.Prime) (tc : IsTotallyComplex k) {e : SimpleTraceFormula.LocalCyclicExtension (pl k hP) (pl k' hP) d} (o : Over C e)
    {π : Rp (GLv (Fin n) (PolarisedDeformation.pt k P hP).v)} (h : AutomorphicRepresentationsGL.SC π) {T : Cusp k' (Fin n)} (u : T.Unitary)
    (eq : wI (PolarisedDeformation.pt k' P hP) ({cf T h.1} : Isob k') = restrictConjCharacter (PolarisedDeformation.pt k' P hP).W 1 (wc (PolarisedDeformation.pt k P hP) (cl π))) : ShintaniIdentity e π (T.loc (pl k' hP)) := by
  obtain ⟨l, l', _, _, c, c', s', σ', η', C', e', m, ⟨ta, tb⟩, o', -, W, ha, hb⟩ := exists_cm C hP hd tc o
  refine Model.main (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt k' P hP) (x' := PolarisedDeformation.pt l P hP) (y' := PolarisedDeformation.pt l' P hP) h.1 C.le rfl hd.pos m ta tb W ha hb h u eq
    fun ρ sc un => ?_
  obtain ⟨τ, S, mk, i⟩ := exists_marked C' (v := pl l hP) hd inferInstance (π := ρ) sc un
  exact ⟨τ, S, i, Marked.shintaniIdentity_of_marked C' hd inferInstance mk o', (CyclicBaseChange.Top.o3.X2' l l' C'.le (Or.inr c) (Or.inr c') {AutomorphicTensorProduct.cf τ h.1} {AutomorphicTensorProduct.cf S h.1}
    (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact mk.down) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact mk.up)).1 mk.bc P hP⟩

end ArtinSoluble.X.CyclicBaseChange₂
