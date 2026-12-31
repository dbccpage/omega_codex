import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.ConvolutionSymmetric

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (Lin lin_all lin_and lin_eq lin_congr e av cont_uni orb_fin comm1 comm2)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}
variable [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem hecke_smul {v : Pl k} {t : GL (Fin m) (v.adicCompletion k)} (hf : (MulAction.orbit (KO v m) (t : _ ⧸ KO v m)).Finite)
    (c : ℂ) (F : G k m → ℂ) (g : G k m) : hecke v t (fun x => c * F x) g = c * hecke v t F g := by
  simp only [hecke]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.mul_sum]

theorem mem_map_eigenspace_iff_convolution (V : Submodule ℂ (AdelicBoundedContinuous k m)) (hV : ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ) (A : V →ₗ[ℂ] V) (hA : ∀ φ : V, ⇑(A φ).1 = cv α φ.1) (c : ℂ)
    (φ : AdelicBoundedContinuous k m) : φ ∈ (Module.End.eigenspace A c).map V.subtype ↔ IsBoundedCuspidalOfLevel M φ ∧ ∀ g, cv α φ g = c * φ g := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(hV _).1 x.2, fun g => ?_⟩
    have h3 : ⇑(A x).1 = ⇑(c • x).1 := by rw [Module.End.mem_eigenspace_iff.1 hx]
    rw [hA] at h3
    exact congrFun h3 g
  · rintro ⟨hv, hc⟩
    refine ⟨⟨φ, (hV _).2 hv⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext (DFunLike.coe_injective ?_)), rfl⟩
    rw [hA]; funext g; exact hc g

theorem orth (hb : St_base) (hrt : SmoothVectors₃.AllRightTranslationProperties) (h1 : ConvolutionLevelProperties) (hcm : SphericalHeckeGeneratorsCommute) (heig : St_eig) (hm : 0 < m) (hM : IsModulus₂ Set.univ M)
    (K : Ker M α) (D : G k m → ℂ) (hint : Integrable D (mu0 k m))
    (hpure : ∀ φ hφ, Pure ⟨m, hm, φ, hφ⟩ → IsPositiveScalarInvariant φ → ∫ g, D g * φ g ∂mu0 k m = 0)
    (V : Submodule ℂ (AdelicBoundedContinuous k m)) (hV : ∀ φ, φ ∈ V ↔ IsBoundedCuspidalOfLevel M φ) (A : V →ₗ[ℂ] V) (hA : ∀ φ : V, ⇑(A φ).1 = cv α φ.1) (c : ℂ)
    (hfd : FiniteDimensional ℂ (Module.End.eigenspace A c)) (ψ : AdelicBoundedContinuous k m) (hψ : IsBoundedCuspidalOfLevel M ψ) (hcψ : ∀ g, cv α ψ g = c * ψ g) :
    ∫ g, D g * ψ g ∂mu0 k m = 0 := by
  have B := hb.bas k
  have C := hb.cmp k m
  have R := hrt k m
  have mE := mem_map_eigenspace_iff_convolution V hV A hA c
  have hle := heig k m hm M ((Module.End.eigenspace A c).map V.subtype) (Module.Finite.map _ _) hM (fun φ hφ => ((mE φ).1 hφ).1)
    (fun φ hφ => by
      obtain ⟨hv, hc⟩ := (mE φ).1 hφ
      obtain ⟨-, -, -, -, c5, c6⟩ := h1 k m M α φ K φ.continuous
      refine ⟨fun o ho => (mE _).2 ⟨vm_rightTranslate_jE C R hv o, fun g => ?_⟩, fun z => (mE _).2 ⟨vm_rightTranslate_dia R hv z, fun g => ?_⟩,
        fun v ϖ hMv hϖ i hi => ?_⟩
      · have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (jE o) φ) = fun g => φ (g * jE o) := funext fun g => R.app _ g φ
        rw [e1, c5 o g ho, hc]
      · have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal m z) φ) = fun g => φ (g * blockScalarDiagonal m z) := funext fun g => R.app _ g φ
        rw [e1, convolution_central_translate, hc]
      · obtain ⟨χ, e1, e2⟩ := exists_coe_eq_hecke_and_vm hb.avg hb.cos hcm B C R hv v ϖ hMv hϖ i hi
        refine ⟨χ, (mE χ).2 ⟨e2, fun g => ?_⟩, e1⟩
        have e3 : cv α ⇑φ = fun g => c * φ g := funext hc
        rw [e1, c6 v ϖ hϖ i hi (fun x hx g => hv.2.2 _ g (near_finEmbed_of_mem_maximalCompact B C v M hMv x hx)), e3,
          hecke_smul (orb_fin hb.cos v i ϖ hϖ hi)])
  have int : ∀ x : AdelicBoundedContinuous k m, Integrable (fun g => D g * x g) (mu0 k m) := fun x =>
    hint.mul_bdd (c := ‖x‖) x.continuous.aestronglyMeasurable (Eventually.of_forall fun g => x.norm_coe_le_norm g)
  refine Submodule.span_induction (p := fun ψ _ => ∫ g, D g * ψ g ∂mu0 k m = 0) ?_ ?_ ?_ ?_ (hle ((mE ψ).2 ⟨hψ, hcψ⟩))
  · rintro φ ⟨hφE, hφ, hp⟩
    exact hpure φ hφ hp ((mE φ).1 hφE).1.2.1
  · simp
  · intro x y _ _ hx hy
    show ∫ g, D g * (x g + y g) ∂mu0 k m = 0
    simp only [mul_add]
    rw [integral_add (int x) (int y), hx, hy, add_zero]
  · intro a x _ hx
    show ∫ g, D g * (a * x g) ∂mu0 k m = 0
    have : (fun g => D g * (a * x g)) = fun g => a * (D g * x g) := by funext g; ring
    rw [this, integral_const_mul, hx, mul_zero]

theorem main : St_base → SmoothVectors₃.AllRightTranslationProperties → SliceMeasureIntegration → ConvolutionLevelProperties → GodementBound → ConvolutionPairingAdjoint → St_hs → SphericalHeckeGeneratorsCommute → St_eig → CuspidalSpectralCompletenessStep := by
  intro hb hrt hslz h1 hg h2 hhs hcm heig k _ _ _ m hm M α D hM K hD hcu hzi hint hpure
  haveI : IsFiniteMeasure (mu0 k m) := (hslz k m hm).1
  obtain ⟨V, hVc, hV⟩ := linear_levelSubspace_condition (k := k) (m := m) hb.avg M
  obtain ⟨A, hA⟩ := exA hg h1 hm K V hV
  obtain ⟨C0, hC0, hC⟩ := godement_convolution_bound hg hm K
  have vm : ∀ φ : V, IsBoundedCuspidalOfLevel M φ.1 := fun φ => (hV _).1 φ.2
  obtain ⟨hfd, hker⟩ := hhs (G k m) (mu0 k m) V A C0 hVc
    (fun φ => (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (integral_nonneg fun _ => norm_nonneg _))).2 fun g => by
      rw [hA]; exact hC φ.1 φ.1.continuous (vm φ).1 (vm φ).2.1 (φ.1.integrable _) g)
    (fun φ ψ => by
      simp only [hA]
      exact sa h2 hm K φ.1 φ.1.continuous (vm φ).1 (vm φ).2.1 (φ.1.integrable _) ψ.1 (vm ψ))
  obtain ⟨ψ0, e0, v0⟩ := cvB hg h1 hm K D hD hcu hzi hint
  have fin := hker ⟨ψ0, (hV _).2 v0⟩ (fun c hc e he => by
    show ∫ x, ψ0 x * conj (e.1 x) ∂mu0 k m = 0
    rw [e0, sa h2 hm K D hD hcu hzi hint e.1 (vm e)]
    have h3 : ⇑(A e).1 = ⇑(c • e).1 := by rw [Module.End.mem_eigenspace_iff.1 he]
    rw [hA] at h3
    have h4 : ∀ g, cv α ⇑(star e.1) g = conj c * (star e.1) g := fun g => by
      have : cv α ⇑(star e.1) g = conj (cv α e.1 g) := convolution_conj₂ e.1 g
      rw [this, h3]
      exact map_mul _ _ _
    have h5 := orth hb hrt h1 hcm heig hm hM K D hint hpure V hV A hA (conj c)
      (hfd _ (by simpa using hc)) (star e.1) (vm_star_of_vm (vm e)) h4
    have h6 : (fun g => D g * conj (cv α e.1 g)) = fun g => conj c * (D g * (star e.1) g) := by
      funext g
      have : conj (cv α e.1 g) = conj c * (star e.1) g := by rw [← h4]; exact (convolution_conj₂ e.1 g).symm
      rw [this]; ring
    rw [h6, integral_const_mul, h5, mul_zero])
  have e1 : ⇑(A (A ⟨ψ0, (hV _).2 v0⟩)).1 = cv α (cv α (cv α D)) := by rw [hA, hA, e0]
  rw [← e1, fin]; rfl

end GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition
