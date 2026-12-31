import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.LatticeHeights
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter Module Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange TwistedTraceFormula.C
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage)
open AutomorphicCohomology (GfN eN KfN)
open ArtinGalois.ArchimedeanStandardDatum (A0 LatticeDatumChoices₃ GiN SymmetricSpaceGL₂ eH)
open scoped ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.CuspConditionTotallyComplex
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem archCoord_one_eq_snd (x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1)) (i : AutomorphicRepresentationsGL.CP E) : ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 x i = x.2 i := by
  refine (ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply (A0 E n) 1 x i).trans ?_
  show 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one, sw0, wI0]
theorem smooth_comp_archCoord_of_compactSupport {a : (A0 E n).ArchGeneralLinear → ℂ} (hc : HasCompactSupport a)
    (h : ∀ x, ∃ G : ((A0 E n).I → Fin (n + 1) → Fin (n + 1) → ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ᶠ y in 𝓝 x, a y = G fun i a b => (y i).val a b) :
    SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) => a (ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 x) := by
  have oe : Topology.IsOpenEmbedding (fun (x : (A0 E n).ArchGeneralLinear) (i : (A0 E n).I) (a b : Fin (n + 1)) => (x i).val a b) :=
    Topology.IsOpenEmbedding.piMap fun _ => RankinSelbergTheory.GodementJacquetTestFunction₂.isOpenEmbedding_vL (𝕜 := ℂ) (n := n + 1)
  obtain ⟨Ψ, hΨ, e⟩ := UnitaryBaseChange.SmoothedCuspFormBound.ext_zero oe hc h
  refine ⟨hc.comp_homeomorph (ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1).toHomeomorph, fun p => Ψ p.2, hΨ.comp contDiff_snd, fun x => ?_⟩
  show a (ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 x) = Ψ fun w i j => (x.2 w).val i j
  rw [e]
  congr 1
  funext i a b
  exact congrArg (fun g : GL (Fin (n + 1)) ℂ => g.val a b) (archCoord_one_eq_snd x i)
def matrixFamilyOfEntries₂ (I : Type) (N : ℕ) : (I → Fin N → Fin N → ℂ) →ₗ[ℝ] (I → Matrix (Fin N) (Fin N) ℂ) where
  toFun M i := Matrix.of (M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option maxHeartbeats 800000 in
theorem czDec [LG (GiN E n)] [LG (GfN E n)] (d : LatticeDatumChoices₃ E n) (C : Cusps (SymmetricSpaceGL₂ E n) (latticeImage d.g) (KfN E n) n) : AutomorphicCohomology.SmoothedCuspFormRapidDecay d.g C := by
  intro a f hc ha hf N0 hN0
  have hL : ContDiff ℝ (⊤ : ℕ∞) (matrixFamilyOfEntries₂ (AutomorphicRepresentationsGL.CP E) (n + 1)) :=
    (LinearMap.toContinuousLinearMap (matrixFamilyOfEntries₂ (AutomorphicRepresentationsGL.CP E) (n + 1))).contDiff
  have sa : SmI fun x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1) => a (ArtinGalois.ArchimedeanStandardDatum.eI (A0 E n) 1 x) := by
    refine smooth_comp_archCoord_of_compactSupport hc fun x => ?_
    obtain ⟨F, hF, ev⟩ := ha x
    exact ⟨F ∘ matrixFamilyOfEntries₂ (AutomorphicRepresentationsGL.CP E) (n + 1), hF.comp hL, ev.mono fun y hy => by
      rw [hy]
      rfl⟩
  have sf : IsLocallyConstantCompactSupport₂ fun x => f ((UnitaryTraceFormula.e0 E (n + 1)).symm x) :=
    ⟨hf.1.comp_continuous (UnitaryTraceFormula.e0 E (n + 1)).symm.continuous, hf.2.comp_homeomorph (UnitaryTraceFormula.e0 E (n + 1)).symm.toHomeomorph⟩
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  obtain ⟨B0, hB0⟩ := AutomorphicCohomology.LatticeHeightWordBound.heights_uniformly_bddAbove_on_lattice C
  have lip : ∀ Q : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1))), IsCompact Q → ∃ c, ∀ j x, ∀ q ∈ Q,
      |C.b j (d.g.e (x * q)) - C.b j (d.g.e x)| ≤ c := fun Q hQ => by
    obtain ⟨c, hc⟩ := C.lip (d.g.e '' Q) (hQ.image d.g.e.continuous)
    refine ⟨c, fun j x q hq => ?_⟩
    rw [map_mul]
    exact hc j _ _ ⟨q, hq, rfl⟩
  obtain ⟨B, H⟩ := AutomorphicCohomology.CuspidalDecayBound.convolution_exponential_decay (K := E) (Nat.succ_pos n) d.hS (c := Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.D (d.hD _) _ _ sa sf
    (fun j y => C.b j (d.g.e y)) lip B0 (fun j γ hγ => hB0 j _ (Subgroup.mem_map.2 ⟨γ, hγ, rfl⟩)) N0 hN0
  refine ⟨B, fun φ y => ?_⟩
  obtain ⟨h1, h2⟩ := H φ.1 φ.2 y
  rw [EisensteinContinuation.N.norm_hilbertEmbedding]
  exact ⟨h1, h2⟩
end ArtinGaloisProofs.CuspConditionTotallyComplex
