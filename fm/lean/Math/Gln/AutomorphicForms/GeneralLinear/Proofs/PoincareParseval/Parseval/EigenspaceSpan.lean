import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.Parseval.JointEigenvectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.SelfAdjointConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.JointEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.EigenformOrthogonality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_par
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation
open GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition (linear_levelSubspace_condition vm_rightTranslate_dia exists_coe_eq_hecke_and_vm near_finEmbed_of_mem_maximalCompact convolution_central_translate hecke_smul mem_map_eigenspace_iff_convolution)
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (orb_fin)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem aeM (B : AdeleComponentProperties k) (M : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  filter_upwards [B.ae M.val, B.ae (M⁻¹).val] with v h1 h2
  have h3 : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (pv v M.val), norm_nonneg (pv v (M⁻¹).val)]

variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem gf (B : AdeleComponentProperties k) (h : 0 < m) (hM : IsModulus₂ Set.univ M) {φ : G k m → ℂ} (hc : IsCuspForm φ) (hz : IsPositiveScalarInvariant φ) (hl : Lev Set.univ M φ)
    (hs : ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u φ a) : IsCuspidalEigenform₂ h φ :=
  ⟨hc, ⟨hc, (aeM B M).mono fun v hv => (hs v hv).imp fun _ ha => ⟨ha, ha⟩, M, hM, hl⟩, hz⟩

theorem hyV (hb : St_base) (hrt : SmoothVectors₃.AllRightTranslationProperties) (hcm : SphericalHeckeGeneratorsCommute) (V : Submodule ℂ (AdelicBoundedContinuous k m)) (hV : ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ) : Hy V M :=
  ⟨fun φ hφ => (hV φ).1 hφ, fun φ hφ z => (hV _).2 (vm_rightTranslate_dia (hrt k m) ((hV φ).1 hφ) z), fun φ hφ v ϖ hv hϖ i hi => by
    obtain ⟨ψ, e1, e2⟩ := exists_coe_eq_hecke_and_vm hb.avg hb.cos hcm (hb.bas k) (hb.cmp k m) (hrt k m) ((hV φ).1 hφ) v ϖ hv hϖ i hi
    exact ⟨ψ, (hV _).2 e2, e1⟩⟩

theorem isCuspForm_of_common_eigenvector (hb : St_base) {E : Submodule ℂ (AdelicBoundedContinuous k m)} (H : Hy E M) (x : E) (hx0 : x ≠ 0)
    (hx : ∀ T : Module.End ℂ E, IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T → ∃ c : ℂ, T x = c • x) : IsCuspForm (⇑x.1) := by
  refine (hb.cusp k m x.1).2 x.1.continuous (H.vm _ x.2).1 (fun z => ?_) ⟨‖x.1‖, x.1.norm_coe_le_norm⟩
    fun h0 => hx0 (Subtype.ext (DFunLike.coe_injective h0))
  obtain ⟨T, hT⟩ := exZ H z
  obtain ⟨c, hc⟩ := hx T (Or.inl ⟨z, hT⟩)
  refine ⟨c, fun g => ?_⟩
  have e : (T x).1 g = c * x.1 g := by rw [hc]; rfl
  rw [hT, rightTranslate_apply₅] at e
  rw [GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]; exact e

theorem mem_span_joint_eigenvectors_of_mem_eigenspace (hb : St_base) (hrt : SmoothVectors₃.AllRightTranslationProperties) (hcm : SphericalHeckeGeneratorsCommute) (h1 : KernelsHeckeCharacters.KernelConvolutionProperties) (heig : ClassicalHecke.HeckeEigenformsSpanFiniteDim) (hm : 0 < m) (hM : IsModulus₂ Set.univ M) (K : KernelsHeckeCharacters.Ker M α)
    (V : Submodule ℂ (AdelicBoundedContinuous k m)) (hV : ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ) (A : V →ₗ[ℂ] V) (hA : ∀ φ : V, ⇑(A φ).1 = cv α φ.1) (c : ℂ) (hc0 : c ≠ 0)
    (hfd : FiniteDimensional ℂ (Module.End.eigenspace A c)) (x : V) (hx : x ∈ Module.End.eigenspace A c) :
    x ∈ Submodule.span ℂ (JointEigenvectors₂ {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A) := by
  have B := hb.bas k
  have C := hb.cmp k m
  have R := hrt k m
  have mE := mem_map_eigenspace_iff_convolution V hV A hA c
  have hle := heig k m hm M ((Module.End.eigenspace A c).map V.subtype) (Module.Finite.map _ _) hM (fun φ hφ => ((mE φ).1 hφ).1)
    (fun φ hφ => by
      obtain ⟨hv, hc⟩ := (mE φ).1 hφ
      obtain ⟨-, -, -, -, -, c6⟩ := h1 k m M α φ K φ.continuous
      refine ⟨fun z => (mE _).2 ⟨vm_rightTranslate_dia R hv z, fun g => ?_⟩, fun v ϖ hMv hϖ i hi => ?_⟩
      · have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal m z) φ) = fun g => φ (g * blockScalarDiagonal m z) := funext fun g => R.app _ g φ
        rw [e1, convolution_central_translate, hc]
      · obtain ⟨χ, e1, e2⟩ := exists_coe_eq_hecke_and_vm hb.avg hb.cos hcm B C R hv v ϖ hMv hϖ i hi
        refine ⟨χ, (mE χ).2 ⟨e2, fun g => ?_⟩, e1⟩
        have e3 : cv α ⇑φ = fun g => c * φ g := funext hc
        rw [e1, c6 v ϖ hϖ i hi (fun x hx g => hv.2.2 _ g (near_finEmbed_of_mem_maximalCompact B C v M hMv x hx)), e3,
          hecke_smul (orb_fin hb.cos v i ϖ hϖ hi)]) (Submodule.mem_map_of_mem hx)
  have h2 : V.subtype x ∈ (Submodule.span ℂ (JointEigenvectors₂ {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A)).map V.subtype := by
    refine Submodule.span_le.2 ?_ hle
    rintro _ ⟨⟨y, hy, rfl⟩, hc, hs⟩
    refine Submodule.mem_map_of_mem (Submodule.subset_span ⟨?_, c, hc0, Module.End.mem_eigenspace_iff.1 hy⟩)
    rintro T (⟨z, hT⟩ | ⟨v, ϖ, i, hv, hϖ, hi, hT⟩)
    · obtain ⟨d, hd⟩ := hc.cen z
      refine ⟨d, Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)⟩
      rw [hT, rightTranslate_apply₅, ← GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]; exact hd g
    · obtain ⟨a, ha⟩ := hs v hv
      refine ⟨√(q v) ^ (i * (m - i)) * a.esymm i, Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)⟩
      rw [hT]; exact ha.2.2 ϖ hϖ i hi g
  obtain ⟨y, hy, e⟩ := h2
  rwa [← (Subtype.ext e : y = x)]

end GeneralLinearForms.Proofs₂.PoincareParseval_par
