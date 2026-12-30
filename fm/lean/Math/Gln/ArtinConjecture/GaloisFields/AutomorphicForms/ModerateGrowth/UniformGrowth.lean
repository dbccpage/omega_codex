import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.Smoothing
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
set_option autoImplicit false
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open UnitaryBaseChange UnitaryTraceFormula TwistedTraceFormula TwistedTraceFormula.S SymplecticTransfer EisensteinContinuation.N UnitaryBaseChange.MatrixLatticeDatum
open LocalHarmonicAnalysis.FlathNumberField UnitaryConverseTheorem.A EisensteinContinuation.K TwistedTraceFormula.S.ArchimedeanSmoothing TwistedTraceFormula.S.BlockUnipotentRadical
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem eH_fst_eq_eI (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : (ArtinGalois.ArchimedeanStandardDatum.eH E n x).1 = ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) 1 x.1 := rfl
theorem eH_snd_eq_symm_snd (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : (ArtinGalois.ArchimedeanStandardDatum.eH E n x).2 = (UnitaryTraceFormula.e0 E (n + 1)).symm x.2 := rfl
theorem standardDatum_placeMap_eq_self (i : AutomorphicRepresentationsGL.CP E) : ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
theorem standardDatum_index_eq_self (i : AutomorphicRepresentationsGL.CP E) : ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i = i := by
  have := ArtinGalois.ArchimedeanStandardDatum.placeIndex_indexedPlace (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i
  rwa [show ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i = i from standardDatum_placeMap_eq_self i] at this
theorem standardDatum_swap_eq_self (i : AutomorphicRepresentationsGL.CP E) (g : GL (Fin (n + 1)) ℂ) : ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i g = g := by
  have : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).φ i = AutomorphicRepresentationsGL.coE (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) := by
    rw [show ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i = i from standardDatum_placeMap_eq_self i]; rfl
  unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
  rw [if_pos this]
  rfl
theorem detParameter_of_archComponent {w : GL (Fin (n + 1)) (AdeleRingProduct E)} (h : pI (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w = 1) :
    tG w = ((1, pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun v => Units.ext (Matrix.ext fun a b => ?_))) rfl
  have e := congrArg (fun g : GL (Fin (n + 1)) (ArchimedeanCompletionProduct E) => (g.val a b).2 v) h
  refine e.trans ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]
def archimedeanMatrixCoordinates₃ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i => (x i).val
theorem isOpenEmbedding_coordinates : Topology.IsOpenEmbedding (archimedeanMatrixCoordinates₃ E n) :=
  Topology.IsOpenEmbedding.piMap fun _ => Units.isOpenEmbedding_val
theorem exists_contDiff_extension₂ (k : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ)
    (h : ∀ x, ∃ F : ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, k y = F (archimedeanMatrixCoordinates₃ E n y))
    (cs : HasCompactSupport k) : ∃ a : ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧ ∀ x, a (archimedeanMatrixCoordinates₃ E n x) = k x := by
  have ce := isOpenEmbedding_coordinates (E := E) (n := n)
  let a : ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ := Function.extend (archimedeanMatrixCoordinates₃ E n) k 0
  have av : ∀ x, a (archimedeanMatrixCoordinates₃ E n x) = k x := fun x => ce.injective.extend_apply _ _ x
  refine ⟨a, contDiff_iff_contDiffAt.2 fun m => ?_, av⟩
  by_cases hm : m ∈ range (archimedeanMatrixCoordinates₃ E n)
  · obtain ⟨u, rfl⟩ := hm
    obtain ⟨F, hF, he⟩ := h u
    refine hF.contDiffAt.congr_of_eventuallyEq ?_
    have he2 : ∀ᶠ y in map (archimedeanMatrixCoordinates₃ E n) (𝓝 u), a y = F y := eventually_map.2 (he.mono fun y hy => (av y).trans hy)
    exact (ce.map_nhds_eq u).ge he2
  · have cC : IsClosed (archimedeanMatrixCoordinates₃ E n '' tsupport k) := (cs.image ce.continuous).isClosed
    have hmC : m ∉ archimedeanMatrixCoordinates₃ E n '' tsupport k := by rintro ⟨u, -, rfl⟩; exact hm ⟨u, rfl⟩
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cC.isOpen_compl.mem_nhds hmC] with m' h'
    by_cases hu : m' ∈ range (archimedeanMatrixCoordinates₃ E n)
    · obtain ⟨u, rfl⟩ := hu
      rw [av]
      exact image_eq_zero_of_notMem_tsupport fun hs => h' ⟨u, hs, rfl⟩
    · exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => hu ⟨x, hx⟩)
variable (d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n)
def jH : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear →* GL (Fin (n + 1)) (AdeleRingProduct E) := jG.comp d.g.j1
theorem j1_eq (a : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : d.g.j1 a = ((ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) (1 : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → GL (Fin (n + 1)) ℂ)).symm a, 1) :=
  Prod.ext rfl (map_one (e0 E (n + 1)))
theorem j1_cont : Continuous d.g.j1 := d.g.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem continuous_archimedeanEmbedding₇ : Continuous (jH d) := isClosedEmbedding_jG.continuous.comp (j1_cont d)
theorem finiteProj_archimedeanEmbedding (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d x) = 1 := by
  show (d.g.j1 x).2 = 1
  rw [j1_eq]
theorem transport_mul_archimedeanEmbedding (g : GL (Fin (n + 1)) (AdeleRingProduct E)) (z : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : tG g * d.g.j1 z = tG (g * jH d z) := by
  rw [toGLAdeles_mul]; rfl
theorem archimedeanEmbedding_surj_of_finiteProj {y : GL (Fin (n + 1)) (AdeleRingProduct E)} (h : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) y = 1) : ∃ x, jH d x = y := by
  refine ⟨ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) (1 : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → GL (Fin (n + 1)) ℂ) (tG y).1, ?_⟩
  have : d.g.j1 (ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) (1 : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → GL (Fin (n + 1)) ℂ) (tG y).1) = tG y := by
    rw [j1_eq]
    exact Prod.ext (by simp) h.symm
  show jG _ = _
  rw [this, jG_tG_eq_self]
theorem e_j1 (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : d.g.e (d.g.j1 x) = (x, 1) := d.g.e.apply_symm_apply _
theorem coord (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) (i : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).I) : (d.g.j1 x).1.2 i = x i := by
  rw [j1_eq]
  show ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 E n) (ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) ((1 : GL (Fin (n + 1)) ℂ)⁻¹ * x (ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) * 1) = _
  refine (standardDatum_swap_eq_self (ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i) _).trans ?_
  have hx : ArtinGalois.ArchimedeanStandardDatum.ix (ArtinGalois.ArchimedeanStandardDatum.A0 E n) i = i := standardDatum_index_eq_self i
  rw [hx]
  simp
def prj : (Fin (n + 1) → Fin (n + 1) → ArchimedeanCompletionProduct E) →ₗ[ℝ] ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) where
  toFun m i := Matrix.of fun a b => (m a b).2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem proj_archimedeanEmbedding (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) : prj (matL (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d x)) = archimedeanMatrixCoordinates₃ E n x := by
  funext i
  ext a b
  show ((d.g.j1 x).1.2 i).val a b = (x i).val a b
  rw [coord]
theorem exists_nhds_preimage_archimedeanEmbedding_subset (V : Set (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) (hV : V ∈ 𝓝 (1 : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear)) :
    ∃ V' ∈ 𝓝 (1 : GL (Fin (n + 1)) (AdeleRingProduct E)), jH d ⁻¹' V' ⊆ V := by
  have c : Continuous fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => (d.g.e (tG g)).1 :=
    continuous_fst.comp (d.g.e.continuous.comp continuous_toGLAdeles)
  have e : ∀ x, (d.g.e (tG (jH d x))).1 = x := fun x => by
    show (d.g.e (d.g.j1 x)).1 = x
    rw [e_j1]
  refine ⟨_, c.continuousAt.preimage_mem_nhds (?_ : V ∈ 𝓝 ((d.g.e (tG (1 : GL (Fin (n + 1)) (AdeleRingProduct E)))).1)), fun x hx => ?_⟩
  · have := e 1
    rw [map_one] at this
    rwa [this]
  · have : (d.g.e (tG (jH d x))).1 ∈ V := hx
    rwa [e] at this
theorem kernel_of_archimedeanEmbedding {α : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ} (ac : Continuous α) (as : HasCompactSupport α)
    (hs : ∀ x, ∃ F : ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, α y = F (archimedeanMatrixCoordinates₃ E n y)) :
    LocalHarmonicAnalysis.CuspFormDecay.Ker (Fin (n + 1) → Fin (n + 1) → ArchimedeanCompletionProduct E) ((pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (jH d)).ker
      (fun g => dL (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (jH d g)) α := by
  have := d.lgH
  obtain ⟨a, sa, ea⟩ := exists_contDiff_extension₂ α hs as
  have e : ((pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (jH d)).ker = ⊤ := by
    ext x
    simp [MonoidHom.mem_ker, finiteProj_archimedeanEmbedding]
  rw [e]
  have hp : ContDiff ℝ (⊤ : ℕ∞) ⇑(prj (E := E) (n := n)) := (LinearMap.toContinuousLinearMap (prj (E := E) (n := n))).contDiff
  exact ker_of (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (continuous_archimedeanEmbedding₇ d) (finiteProj_archimedeanEmbedding d) ac as (exists_nhds_preimage_archimedeanEmbedding_subset d) (a ∘ prj)
    (sa.comp hp) fun x => by
      simp only [Function.comp, proj_archimedeanEmbedding, ea]
variable {d} {P : Type} [Fintype P] {G : d.g.H → P → ℂ}
theorem hUm (hc : ∀ p, Continuous fun a => G a p) (hm : ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hU : U ∈ 𝓝 1) (jn : ∀ y ∈ U, ∀ a p, G (a * d.g.j2 y) p = G a p)
    {α : P → P → (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (αm : ∀ p q x, ∃ F : ((ArtinGalois.ArchimedeanStandardDatum.A0 E n).I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ᶠ y in 𝓝 x, α p q y = F (archimedeanMatrixCoordinates₃ E n y))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) (p : P) :
    TwistedTraceFormula.S.HUm (K := E) (n := n + 1) fun a => G a p := by
  have := d.lgH
  have := d.lgF
  have := d.hG
  have := d.hS.lgA
  have gc : ∀ q, Continuous fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) q := fun q => (hc q).comp continuous_toGLAdeles
  have key : HasDifferenceBoundsAlong (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin (n + 1)) {y | pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) y = 1} fun g => G (tG g) p := by
    have e : (fun g : GL (Fin (n + 1)) (AdeleRingProduct E) => G (tG g) p) = fun g => ∑ q, cj (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin (n + 1)) (jH d) d.μG (α p q) (fun g => G (tG g) q) g := by
      funext g
      rw [hv (tG g) p]
      exact Finset.sum_congr rfl fun q _ => integral_congr_ae (.of_forall fun z => by
        show _ = α p q z * G (tG (g * jH d z)) q
        rw [← transport_mul_archimedeanEmbedding])
    rw [e]
    exact HasDifferenceBoundsAlong.sum _ fun q _ => fun Ω₁ Ω₂ h1 h2 => norm_iteratedDifference_subgroupConvolution_le (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (continuous_archimedeanEmbedding₇ d) (fun y hy => archimedeanEmbedding_surj_of_finiteProj d hy)
      (kernel_of_archimedeanEmbedding d (αc p q) (αs p q) (αm p q)) (gc q) (mod_of (hm q)) Ω₁ Ω₂ h1 h2
  refine ⟨gc p, ?_, fun Ω₁ Ω₂ h1 h2 => key Ω₁ Ω₂ h1 h2⟩
  have pc : Continuous fun w : GL (Fin (n + 1)) (AdeleRingProduct E) => (e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) :=
    (e0 E (n + 1)).symm.continuous.comp (SymplecticTransfer.glMap_cont continuous_snd)
  have m1 : U ∈ 𝓝 ((e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 : GL (Fin (n + 1)) (AdeleRingProduct E)))) := by
    rw [map_one, map_one]
    exact hU
  filter_upwards [pc.continuousAt.preimage_mem_nhds m1] with w hw h1 x
  have e : UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w)) =
      ((1, pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) w) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) := by
    apply (ArtinGalois.ArchimedeanStandardDatum.eH E n).injective
    refine ((ArtinGalois.ArchimedeanStandardDatum.eH E n).apply_symm_apply _).trans ?_
    exact Prod.ext (by simp [eH_fst_eq_eI]) (by simp [eH_snd_eq_symm_snd])
  show G (tG (x * w)) p = G (tG x) p
  rw [toGLAdeles_mul, detParameter_of_archComponent h1, ← e]
  exact jn _ hw _ p
end ArtinGaloisProofs.ReproducedFormModerateGrowth
