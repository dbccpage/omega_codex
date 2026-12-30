import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.OuterIntegrability
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.WeightedConvergence
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem ev_pt' {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) (μ : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) :
    LocalCorrespondence.ev f (diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val) = f (ptG D μ k) := ev_pt D f μ k

theorem continuous_pairChar (r' : ℕ) : Continuous fun z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) => lastCoordinateWeightCharacter Q z := by
  unfold lastCoordinateWeightCharacter
  exact continuous_subtype_val.comp (Q.D.cont.comp (by fun_prop))

theorem norm_pairChar (r' : ℕ) (z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) : ‖lastCoordinateWeightCharacter Q z‖ = 1 := by
  unfold lastCoordinateWeightCharacter
  exact Circle.norm_coe _

theorem pt_borel (n r : ℕ) : BorelSpace (OrbitalParameterSpace Q n r) := by
  unfold OrbitalParameterSpace
  have : BorelSpace Q.x.K := ⟨rfl⟩
  have : SecondCountableTopology Q.x.K := inferInstance
  have a : BorelSpace (QL.TA n r → Q.x.K) := Pi.borelSpace
  have b : BorelSpace (QL.UpperTriangularTailIndex n r → Q.x.K) := Pi.borelSpace
  have c : BorelSpace (Fin r × Fin (n - r - 1) → Q.x.K) := Pi.borelSpace
  have d : BorelSpace ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) := Prod.borelSpace
  have e : BorelSpace (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))) := Prod.borelSpace
  exact Prod.borelSpace

theorem sFinite_om (n r : ℕ) : SFinite (om Q n r) := by
  have h1 : SigmaFinite Q.D.dx := inferInstance
  have := ArtinGaloisProofs.a5x_xs2.isAddHaarMeasure_qmeas Q
  have h2 : SigmaFinite Q.splitQuotientMeasure := inferInstance
  unfold om
  infer_instance

theorem sFinite_zm (r' : ℕ) : SFinite (zm Q r') := by
  have h1 : SigmaFinite Q.D.dx := inferInstance
  unfold zm
  infer_instance

theorem main : SplitFubiniOfWeightedConvergent := by
  intro F k _ _ _ _ _ habs G m r' hmr Q hD hDy
  obtain ⟨M₀, hM⟩ := habs G m r' hmr Q hD hDy
  refine ⟨M₀, fun ω Φ hT hU σ₁ σ₂ g₁ g₂ e₁ e₂ W₁ hW₁ W₂ hW₂ L s hs => ?_⟩
  have hN := hM ω Φ hT hU σ₁ σ₂ g₁ g₂ e₁ e₂ W₁ hW₁ W₂ hW₂ s hs
  have hr : r' + 1 ≤ m + 1 := by omega
  have := sFinite_om Q (m + 1) (r' + 1)
  have := sFinite_zm Q r'
  set c : ℂ := s - (((m + 1 : ℕ) : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2 with hc
  have hcre : c.re = s.re - ((m + 1 : ℝ) - (r' + 1) - 1) / 2 := by
    rw [hc]; simp
  have hB : Continuous fun q : TT Q (m + 1) r' => translatedOrbitalIntegrand Q (m + 1) r' Φ q.2.1.val q.2.2.1.val q.1 q.2.2.2 :=
    continuous_orbitalIntegrand Q (m + 1) r' hr Φ hT.1
  have hW₁c := continuous_of_mem_whittaker σ₁ Q.D.ψ⁻¹ W₁ hW₁
  have hW₂c := continuous_of_mem_whittaker σ₂ Q.D.ψ W₂ hW₂
  have hψ := continuous_pairChar Q r'
  have hψ1 := norm_pairChar Q r'
  have := pt_borel Q (m + 1) (r' + 1)
  have hNν : ∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand Q.D (om Q (m + 1) (r' + 1))
      (fun z (a₁ a₂ : Q.x.G (r' + 1)) p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p) W₁ W₂ c z μ₁ k₁ μ₂ k₂
      ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂((zm Q r').restrict (box Q r' L)) < ⊤ := by
    show (∫⁻ z, ∑' μ₁, ∑' μ₂, ∫⁻ k₁, ∫⁻ k₂, IteratedBoundIntegrand (Z := (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K))
      (P := OrbitalParameterSpace Q (m + 1) (r' + 1)) Q.D (om Q (m + 1) (r' + 1))
      (fun z (a₁ a₂ : Q.x.G (r' + 1)) p => translatedOrbitalIntegrand Q (m + 1) r' Φ a₁.val a₂.val z p) W₁ W₂ c z μ₁ k₁ μ₂ k₂
      ∂Q.D.dk (r' + 1) ∂Q.D.dk (r' + 1) ∂((zm Q r').restrict (box Q r' L))) < ⊤
    refine lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self fun z => le_of_eq ?_) hN
    refine tsum_congr fun μ₁ => tsum_congr fun μ₂ => lintegral_congr fun k₁ => lintegral_congr fun k₂ => ?_
    simp only [IteratedBoundIntegrand, hcre]
    erw [ev_pt' Q.D W₁ μ₁ k₁, ev_pt' Q.D W₂ μ₂ k₂]
    rfl
  exact latAvg_fubini_of_absolutely_convergent Q (m + 1) r' L Φ W₁ W₂ s
    (H1g (Z := (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (P := OrbitalParameterSpace Q (m + 1) (r' + 1)) Q.D _ _ _ W₁ W₂ (lastCoordinateWeightCharacter Q) c hB hW₁c hW₂c hψ hψ1 hNν)
    (fun μ₁ => (H3g (Z := (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (P := OrbitalParameterSpace Q (m + 1) (r' + 1)) Q.D _ _ _ W₁ W₂ (lastCoordinateWeightCharacter Q) c hB hW₁c hW₂c hψ hψ1 hNν μ₁).mono fun k₁ h a₁ ha₁ => by
      obtain rfl : a₁ = ptG Q.D μ₁ k₁ := Units.ext ha₁
      exact h)
    (fun μ₁ => (integrable_prod_of_iterated_bound (Z := (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) (P := OrbitalParameterSpace Q (m + 1) (r' + 1)) Q.D _ _ _ W₁ W₂ (lastCoordinateWeightCharacter Q) c hB hW₁c hW₂c hψ hψ1 hNν μ₁).mono fun k₁ h μ₂ =>
      (h μ₂).mono fun k₂ h' a₁ a₂ ha₁ ha₂ hW => by
        obtain rfl : a₁ = ptG Q.D μ₁ k₁ := Units.ext ha₁
        obtain rfl : a₂ = ptG Q.D μ₂ k₂ := Units.ext ha₂
        exact h' hW)

end ArtinGaloisProofs.SplitLatticeFubini

theorem ArtinGalois.EllipticWhittakerLocal.splitFubiniOfWeightedConvergent_holds : ArtinGalois.EllipticWhittakerLocal.SplitFubiniOfWeightedConvergent := ArtinGaloisProofs.SplitLatticeFubini.main
