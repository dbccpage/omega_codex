import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.NonzeroEigenform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ConvolutionEigenfunction

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0 cv IsBoundedCuspidalOfLevel)
open GeneralLinearForms.NoTransfers (Splits Eta)
open GeneralLinearForms.GodementJacquet (ip)
open RamanujanBound.Statement (HasSatake)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

open GeneralLinearForms.Proofs₂.ConvolutionEigenfunction GeneralLinearForms.Proofs₂.MaassNonvanishing

theorem eig_in (hm : 0 < m) {M} {α : G k m → ℝ} (hM : IsModulus₂ Set.univ M) (hK : KernelsHeckeCharacters.Ker M α) (V : Submodule ℂ (AdelicBoundedContinuous k m))
    (clV : IsClosed (V : Set (AdelicBoundedContinuous k m))) (hV : ∀ φ ∈ V, IsBoundedCuspidalOfLevel M φ) (hcv : ∀ φ ∈ V, ∀ ψ : AdelicBoundedContinuous k m, ⇑ψ = cv α φ → ψ ∈ V)
    (kv : ∀ v, ‖pv v M.val‖ = 1 → ∀ κ ∈ KO v m, Near Set.univ 0 M (finitePlaceEmbedding v κ : G k m))
    (hk : ∀ φ ∈ V, (∀ z, RightTranslationOperator₂ (blockScalarDiagonal m z) φ ∈ V) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ m, ∃ ψ ∈ V, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ)
    {w : AdelicBoundedContinuous k m} (hw : w ∈ V) (hne : cv α (cv α w) ≠ 0) :
    ∃ φ ∈ V, IsCuspForm (⇑φ : G k m → ℂ) ∧ (∀ u, ‖pv u M.val‖ = 1 → ∃ b, Sat u (⇑φ : G k m → ℂ) b) ∧ ip w φ ≠ 0 := by
  have fin := (slice_measure_integration k m hm).1
  have cv1 := s_KernelsHeckeCharacters_St_cv1 k m M α
  obtain ⟨Cg, hg⟩ := s_KernelsHeckeCharacters_godementBound k m M α hm hK
  have bd : ∀ w ∈ V, ∀ g, ‖cv α w g‖ ≤ max Cg 0 * ∫ x, ‖w x‖ ∂mu0 k m := fun w hw g => by
    have h1 := hg w w.continuous (hV w hw).1 (hV w hw).2.1 g
    have iw : Integrable w (mu0 k m) := w.integrable _
    rw [← ofReal_integral_norm_eq_lintegral_enorm iw, ← ofReal_norm_eq_enorm] at h1
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans ?_)
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    gcongr
    exact le_max_left _ _
  let Af := fun x : V => BoundedContinuousFunction.ofNormedAddCommGroup (cv α x.1) (cv1 _ hK x.1.continuous).1 _ (bd _ x.2)
  let A : V →ₗ[ℂ] V :=
    { toFun := fun x => ⟨Af x, hcv _ x.2 _ rfl⟩
      map_add' := fun x y => Subtype.ext (DFunLike.coe_injective (kernelConvolution_add hK x.1.continuous y.1.continuous))
      map_smul' := fun c x => Subtype.ext (DFunLike.coe_injective (kernelConvolution_smul α c x.1)) }
  have hA : ∀ x : V, ⇑(A x).1 = cv α x.1 := fun x => rfl
  obtain ⟨hfd, hzero⟩ := s_converseTheoremPreliminaries_St_hs (G k m) (mu0 k m) V A (max Cg 0) clV
    (fun x => (BoundedContinuousFunction.norm_le (by positivity)).2 (bd _ x.2)) fun x y => by
      obtain ⟨cx, zx, -⟩ := hV _ x.2
      obtain ⟨cy, zy, -⟩ := hV _ y.2
      have := (s_KernelsHeckeCharacters_St_sa2 k m x.1 (star y.1) hm x.1.continuous cx.1 zx (x.1.integrable _) (fun γ g hγ => by
        show conj (y.1 _) = conj (y.1 _); rw [cy.1 γ g hγ]) (fun t g => by
        show conj (y.1 _) = conj (y.1 _); rw [zy t g])).2.2 M α hK
      refine this.trans (integral_congr_ae (.of_forall fun g => ?_))
      beta_reduce
      rw [hA, ← kernelConvolution_conj]; rfl
  by_contra hcon
  refine hne (congrArg (fun z : V => ⇑z.1) (hzero ⟨w, hw⟩ fun c hc e he => ?_))
  have := hfd c hc
  have hE : ∀ φ, φ ∈ (Module.End.eigenspace A c).map V.subtype ↔ φ ∈ V ∧ cv α φ = c • ⇑φ := fun φ =>
    ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, congrArg (fun z : V => ⇑z.1) (Module.End.mem_eigenspace_iff.1 hx)⟩,
      fun h => ⟨⟨φ, h.1⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext (DFunLike.coe_injective h.2)), rfl⟩⟩
  have R := smooth_vectors_aux_one k m
  have hsp := s_ClassicalHecke_St_eigS k m hm M _ inferInstance hM (fun φ hφ => hV φ ((hE φ).1 hφ).1) (fun φ hφ => by
    obtain ⟨h1, h2⟩ := (hE φ).1 hφ
    refine ⟨fun z => (hE _).2 ⟨(hk φ h1).1 z, funext fun g => ?_⟩, fun v ϖ hv hϖ i hi => ?_⟩
    · have h2 := congrFun h2 (g * blockScalarDiagonal m z)
      simp only [Pi.smul_apply, R.app] at h2 ⊢
      rw [← h2]
      simp only [cv, R.app]
      congr 1; funext y
      rw [mul_assoc g y, ← scalarMatrix_mul_comm₈, ← mul_assoc]
    · obtain ⟨ψ, hψ, e⟩ := (hk φ h1).2 v ϖ hv hϖ i hi
      refine ⟨ψ, (hE _).2 ⟨hψ, ?_⟩, e⟩
      rw [e, (cv1 φ hK φ.continuous).2.2.2.2.2 v ϖ hϖ i hi (fun x hx g => (hV φ h1).2.2 _ g (kv v hv x hx)), h2, hecke_smul])
    (Submodule.mem_map_of_mem he)
  refine Submodule.span_induction (p := fun (x : AdelicBoundedContinuous k m) _ => ip (⇑w) (⇑x) = 0) ?_ ?_ ?_ ?_ hsp
  · rintro x ⟨hx, hcu, hs⟩
    exact by_contra fun h => hcon ⟨x, ((hE x).1 hx).1, hcu, hs, h⟩
  · simp [ip]
  · intro x y _ _ hx hy
    rw [innerProduct_add_right₂, hx, hy, add_zero]
  · intro a x _ hx
    rw [innerProduct_smul_right, hx, mul_zero]

end GeneralLinearForms.TwistedTrace
