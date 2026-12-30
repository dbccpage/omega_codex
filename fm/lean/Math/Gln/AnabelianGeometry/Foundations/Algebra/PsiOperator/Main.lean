import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.Main
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusDecomposition.BaseCase
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.TeichmuellerUnit
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.MultiplicationBound
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.BaseCompatibility
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.GeneratorBound

noncomputable section

namespace PadicSections
namespace G
namespace PsiOperatorMain

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem psiOperator_statement_holds : PadicSections.G.GeoOfAxPl.PsiContractsFiltration := by
  classical
  intro p _ k _ _ _ om q _ hq Fs Fb hm h0 hf κ
  obtain ⟨f, hf1, hpf⟩ : ∃ f, 1 ≤ f ∧ q = p ^ f := by
    have := Fintype.ofFinite k
    obtain ⟨n, _, hn⟩ := FiniteField.card k p
    exact ⟨n, n.pos, by rw [hq, Nat.card_eq_fintype_card, hn]⟩
  have hpk : (p : WittLevelRing om q κ) ^ κ = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om q) ^ κ})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hY : ∀ a ∈ TeichmullerLiftedPoints om q κ Fs, a ^ (p ^ f) = a ∧ IsUnit a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
    refine ⟨?_, (TeichmullerLiftPowers.isUnit_tk om q hq b hb0).map _⟩
    rw [← hpf, ← map_pow, TeichmullerLiftPowers.tk_pow_card_eq_self om q hq]
  obtain ⟨si0, hsy, hsc, hbij⟩ :=
    PadicSections.G.FrobeniusDecompositionBase.dec0_holds (WittLevelRing om q κ) p f κ Fact.out hf1 hpk _ hY
  subst hpf
  let D0 : PsiSemilinearData.Dat (A0k om (p ^ f) κ Fs) (p ^ f) := ⟨si0, yA _ _, hbij⟩
  have hs := PsiFc.modTwoSections_comp_adjoinRoot_of om hf κ si0 hsy hsc
  have hpo := PsiFc.psi_of om hf κ D0 rfl hs
  obtain ⟨C0, hC0⟩ := FrobeniusContractionMain.contra0_holds (WittLevelRing om (p ^ f) κ) p f κ Fact.out hf1 hpk _ hY D0
    hsy hsc rfl
  choose u hu using fun l : ℕ => (LevelFrobeniusLiftData om hf κ).dec.2 (levelAdjoinedRoot om (p ^ f) κ Fs Fb ^ l)
  choose cu hcu using fun (l : ℕ) (i : Fin (p ^ f)) => PsiFb.exists_mul_mem_filtration_add₂ om (p ^ f) κ Fs Fb hm (u l i)
  refine ⟨C0 + 1 + ∑ l ∈ Finset.range Fb.natDegree, ∑ i, cu l i, fun m a ha => ?_⟩
  have hT : ∀ x, PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) x = PsiMultiplicationOperator om hf κ 1 x := fun x => by
    show _ = PsiSemilinearData.psi _ (1 * x); rw [one_mul]
  rw [hT]
  suffices hle : LevelAlgebraFiltration om (p ^ f) κ Fs Fb m ≤
      (LevelAlgebraFiltration om (p ^ f) κ Fs Fb (m / p ^ f + (C0 + 1 + ∑ l ∈ Finset.range Fb.natDegree, ∑ i, cu l i))).comap
        (PsiMultiplicationOperator om hf κ 1) from hle ha
  unfold LevelAlgebraFiltration
  rw [Submodule.span_le]
  rintro _ ⟨c, hc, l, hl, rfl⟩
  have hl' : l < Fb.natDegree := hl
  simp only [SetLike.mem_coe, Submodule.mem_comap]
  rw [← hT]
  refine PsiFb.adjoinRoot_filtration_mono om _ κ Fs Fb ?_ (PsiFd.gen om hf κ D0 hpo C0 hC0 l (u l) (hu l) (cu l)
    (fun i => hcu l i) m c hc)
  have h2 : ∑ i, cu l i ≤ ∑ l ∈ Finset.range Fb.natDegree, ∑ i, cu l i :=
    Finset.single_le_sum (f := fun l => ∑ i, cu l i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hl')
  omega

end PsiOperatorMain
end G
end PadicSections
