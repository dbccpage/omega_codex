import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.LocalDegreesAndTwists
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem heckeM_iso {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    (h : IsIsomorphicRep ρ ρ') (α) : HeckeM ρ α ↔ HeckeM ρ' α := by
  have key : ∀ {a b : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}, IsIsomorphicRep a b → HeckeM a α → HeckeM b α := by
    rintro a b ⟨e, he⟩ ⟨⟨y, y0, hy⟩, z, q, hz⟩
    exact ⟨⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩, z, Lc.subquotient_of_iso q ⟨e, he⟩, hz⟩
  exact ⟨key h, key (Loc.RIso.symm h)⟩
theorem sat_iso {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {n : ℕ} {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    (h : IsIsomorphicRep ρ ρ') : sat ρ = sat ρ' := by
  have : (fun t => ∃ α, HeckeM ρ α ∧ t = ms α) = fun t => ∃ α, HeckeM ρ' α ∧ t = ms α := by
    funext t; simp only [heckeM_iso h]
  rw [sat, sat, this]
theorem cuspForm_isobaric_injective {k : Fld} [NumberField k] {n : ℕ} {π π' : Cusp k (Fin n)} {h h' : 0 < n} (e : cf π h = cf π' h') : π = π' := by
  have := congrArg Subtype.val e
  simpa using this
end SimpleTraceFormula.LocalDegreesAndTwists
namespace SimpleTraceFormula
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem strongMultiplicityOne_of_isobaric₄ (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (_hG : BaseChangeAndInduction.Glob) : AutomorphicRepresentationsGL.StrongMultiplicityOne₃ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.strongMultiplicityOne_of_unitary LocalHarmonicAnalysis.flathAll fun k _ n π π' hn u u' h =>
  LocalDegreesAndTwists.cuspForm_isobaric_injective (h := hn) (h' := hn) (Multiset.singleton_inj.1 (hS k {cf π hn} {cf π' hn} (by simpa [AutomorphicTensorProduct.Unit] using u) (by simpa [AutomorphicTensorProduct.Unit] using u')
    (h.mono fun v e => by simpa [satI] using LocalDegreesAndTwists.sat_iso e)))
end SimpleTraceFormula
