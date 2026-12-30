import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
open AutomorphicRepComparison (Fin' IsAdelicLieCompactSubmodule InIndI)
namespace IndS
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}
theorem exists_section_eq_convolution (hOp : OpAlg) (hFlatSectionsExistence : FlatSectionsExistence) (hFlatSectionsOperators : FlatSectionsOperators) (hm : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
    {Hf : G K (∑ i, m i) → Fin r → ℝ} (hH : IsIwasawaLogHeight m Hf) {T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)} (hT : GoodT T)
    {f : Fa K (∑ i, m i)} (hf : IsContinuousInducedSection π 0 f) (hTf : HasKTypesIn T f) :
    ∃ (η f' : Fa K (∑ i, m i)), Kern η ∧ IsContinuousInducedSection π 0 f' ∧ HasKTypesIn T f' ∧ IsBorelLocallyBounded f' ∧ f = cvK η f' := by
  obtain ⟨⟨d, sec, hS⟩, -⟩ := hFlatSectionsExistence K r m π hm T Hf hT hH
  obtain ⟨w, rfl⟩ := (hS.2.2 f).2 ⟨hf, hTf⟩
  obtain ⟨η, o, A, hη, ho, -, hP, hb⟩ := (hFlatSectionsOperators K r m π hm T Hf d sec hT hH hS).1 0
  obtain ⟨w', rfl⟩ := hb.2 w
  have h' := (hS.2.2 (sec 0 w')).1 ⟨w', rfl⟩
  have hl : IsBorelLocallyBounded (sec 0 w') := (hOp K (∑ i, m i)).1 _ h'.1.1
  refine ⟨η, sec 0 w', hη, h'.1, h'.2, hl, ?_⟩
  rw [← hP.2 0 w', ho _ hl]
end IndS
theorem inducedModuleOfInputs_holds : InducedModuleOfInputs := by
  intro hBas hOp hLev hHex hBig hSm hCvK hKop hExistsKTypeSpace hWFd hWInd hWInt hFlatSectionsExistence hFlatSectionsOperators K _ _ r m π hm
  obtain ⟨Hf, hH⟩ := hHex hBas hLev K r m hm
  obtain ⟨hS1, hS2, hS3, hS4, -, -⟩ := hSm K (∑ i, m i)
  have hC := hCvK hOp hSm K (∑ i, m i)
  have hTF := hExistsKTypeSpace hBas K (∑ i, m i)
  have hW := hWFd K r m π hm
  have part2 : ∀ (T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)) (f : Fa K (∑ i, m i)), GoodT T → IsContinuousInducedSection π 0 f → HasKTypesIn T f →
      InIndI π f := by
    intro T f hT hf hTf
    obtain ⟨η, f', hη, -, -, hl, he⟩ := IndS.exists_section_eq_convolution hOp hFlatSectionsExistence hFlatSectionsOperators hm π hH hT hf hTf
    have hsm := (hC.2 η hη).2 f' hl
    rw [← he] at hsm
    exact ⟨(hS2 _ hsm.1 hsm.2).2.2 (hTF.2.1 T _ hT.fd hTf).1, ((hW T hT.fd).2 _ hf hTf).1⟩
  let I : Submodule ℂ (Fa K (∑ i, m i)) :=
    { carrier := {f | InIndI π f}
      add_mem' := by
        intro a b ha hb
        refine ⟨(hS1 _).1 (add_mem ((hS1 a).2 ha.1) ((hS1 b).2 hb.1)), fun k hk => ?_⟩
        obtain ⟨Φ, hΦ, h1⟩ := ha.2 k hk
        obtain ⟨Ψ, hΨ, h2⟩ := hb.2 k hk
        refine ⟨Φ + Ψ, add_mem hΦ hΨ, fun p y hy => ?_⟩
        simp only [Pi.add_apply, h1 p y hy, h2 p y hy, mul_add]
      zero_mem' := by
        refine ⟨(hS1 _).1 (zero_mem _), fun k hk => ⟨0, zero_mem _, fun p y hy => ?_⟩⟩
        simp only [Pi.zero_apply, mul_zero]
      smul_mem' := by
        intro c a ha
        refine ⟨(hS1 _).1 (Submodule.smul_mem _ c ((hS1 a).2 ha.1)), fun k hk => ?_⟩
        obtain ⟨Φ, hΦ, h1⟩ := ha.2 k hk
        refine ⟨c • Φ, Submodule.smul_mem _ c hΦ, fun p y hy => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, h1 p y hy, mul_left_comm] }
  refine ⟨⟨I, fun f => Iff.rfl, (hS4 I).2 fun D hD f hf => ?_⟩, part2⟩
  have hf : InIndI π f := hf
  have hc := hS2 f hf.1.sm hf.1.lev
  obtain ⟨T, hT, hTf, -⟩ := hTF.1 f hc.1 (hc.2.1 hf.1)
  have hfW := hWInd K r m π hm f hf
  obtain ⟨η, f', hη, hf', hTf', hl, he⟩ := IndS.exists_section_eq_convolution hOp hFlatSectionsExistence hFlatSectionsOperators hm π hH hT hfW hTf
  obtain ⟨hKD, hDc⟩ := (hC.2 η hη).1 D hD
  obtain ⟨o, ho, -⟩ := hKop hBas hOp hSm K (∑ i, m i) (D η) hKD
  have hact : D f = o.act f' := by rw [he, hDc f' hl, ho f' hl]
  obtain ⟨x, hx⟩ : ∃ x : Fin r → ℝ, ∀ i, HasSplitExponentRealPart (π i) (x i) := by
    choose x hx using fun i => (hBig hBas K (m i) (hm i) (π i)).1
    exact ⟨x, hx⟩
  have hbd := ((hW T hT.fd).2 f' hf' hTf').2 hT.cont x hx
  have hInW : IsContinuousInducedSection π 0 (D f) := by
    rw [hact]
    refine (hWInt K r m π hm Hf hH 0 f' hf').2 x hx ?_ o
    simpa using hbd
  obtain ⟨d, hd⟩ := hS3 D hD
  have hmem : D f ∈ SmoothKFiniteSpan K (∑ i, m i) := by
    rw [← hd ⟨f, (hS1 f).2 hf.1⟩]
    exact (d _).2
  have hfin := (hS1 _).1 hmem
  have hc' := hS2 _ hfin.sm hfin.lev
  obtain ⟨T', hT', hTD, -⟩ := hTF.1 _ hc'.1 (hc'.2.1 hfin)
  exact part2 T' _ hT' hInW hTD
end IsobaricSumTheory
end
