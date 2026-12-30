import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.GaussianFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.LocalFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeExponents
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open BaseChangeAndInduction.Cp
theorem converseTheoremGL2Polynomial_holds : ConverseTheoremGL2Polynomial := by
  intro k _ _ S φ om x₀ 𝒲C γC hS hom hloc hCo hN
  obtain ⟨c, c', c0, hN⟩ := hN
  have hE : IsEmpty (AutomorphicRepresentationsGL.RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n, c n ≠ 0 := by simpa using DFunLike.ne_iff.1 c0
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ n ∈ c.support, ∀ u, -(R : ℤ) ≤ n u - n₀ u :=
    ⟨c.support.sup fun n => Finset.univ.sup fun u => (n u - n₀ u).natAbs, fun n hn u => by
      have a := Finset.le_sup (f := fun n => Finset.univ.sup fun u => (n u - n₀ u).natAbs) hn
      have b := Finset.le_sup (f := fun u => (n u - n₀ u).natAbs) (Finset.mem_univ u)
      have := b.trans a
      omega⟩
  obtain ⟨τ, hτ⟩ := LaurentConverseDatum.exists_tau S R
  choose WC hWC using fun w => (hCo w).1.ne
  let D : LaurentConverseDatum.Dat k :=
    { S := S, φ := φ, ω := om, α := 0, x₀ := x₀, 𝒲R := fun _ => ∅, 𝒲C := 𝒲C, γR := fun _ _ _ _ => 1, γC := γC,
      ne := hS, a0 := le_rfl, a1 := by norm_num, uh := hom, loc := hloc, re := fun w => hE.elim w, co := hCo,
      WR := fun _ _ => 0, WC := WC, hWR := fun w => hE.elim w, hWC := hWC, c := c, c' := c', n₀ := n₀, hc := hn₀, R := R, τ := τ,
      hτ := hτ, hR := hR,
      nice := fun μ e t l r a b d => by
        obtain ⟨E, Ed, h1, h2, h3, h4, H⟩ := hN μ e t l r a b d
        refine ⟨E, Ed, h1, h2, h3, h4, fun P Pd ε le => ⟨(H P Pd ε le).1, fun s p q => ?_⟩⟩
        have := (H P Pd ε le).2 s p (by simpa using q)
        simpa using this }
  have hF := LaurentConverseDatum.localFamily_datum D
  obtain ⟨r, Ψ, hΨ⟩ := LaurentConverseDatum.exists_automorphic_extension_whittakerSeries (fun χ u => (BaseChangeAndInduction.tate_thesis_unitary_hecke k χ u).1) D hF
  obtain ⟨ξ, hξ, g, hg, hU⟩ := LaurentConverseDatum.nz D hF
  have hA : UnitaryConverseTheorem.AutFam (WhittakerSpan D.φ) Ψ := by
    refine ⟨fun ξ hξ => ⟨(hΨ ξ hξ).1, (hΨ ξ hξ).2.1, (hΨ ξ hξ).2.2.1, (hΨ ξ hξ).2.2.2.1⟩, ξ, hξ, fun h0 => hU ?_⟩
    rw [← (hΨ ξ hξ).2.2.2.2 g (by rw [hg]; exact inCongruenceSubgroup_one _ _), h0]; rfl
  obtain ⟨l, ρ, R', H, hH⟩ := UnitaryConverseTheorem.existsCuspidalRealisation UnitaryConverseTheorem.tSpec k S 2 (WhittakerSpan D.φ) (by norm_num) hF Ψ hA
  obtain ⟨z, hz⟩ := UnitaryConverseTheorem.heckeRelationsLocalMaps k S 2 (WhittakerSpan D.φ) (by norm_num) hF l ρ R' H hH
  exact LaurentConverseDatum.classe D ⟨l, ρ, z, fun i => ⟨0, rfl, R'.cen i⟩, hz⟩
end CyclicBaseChange.E
