import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.MinimalPolynomialFiniteness
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open Matrix Polynomial NumberField MeasureTheory SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UnitaryGeometricSide
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : UnitaryBaseChange.Arc (E := E) 𝔅 N}
theorem sigH_eq (μ : Measure (FiniteAdelicUnits₃ E 𝔅)) (χ : E[X] → ℂ) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ)
    (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * rat b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b))
    (hgood : ∀ b : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b) → A.EllI (twistedNorm₂ b) → ¬ A.Good (twistedNorm₂ b) →
      discreteQuotientIntegral ((twC b).map rat) μ (fun x => φ (star x * rat b * x)) = 0)
    (CF : Finset (Quotient (twS 𝔅)))
    (hCF : ∀ q, q ∈ CF ↔ IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ q.out) ∧ A.EllI (twistedNorm₂ q.out) ∧
      ∃ x, star x * rat q.out * x ∈ tsupport φ) :
    A.TwistedGeometricSum μ χ φ = ∑ q ∈ CF, χ (minpoly E (twistedNorm₂ q.out).val) *
      discreteQuotientIntegral ((twC q.out).map rat) μ fun x => φ (star x * rat q.out * x) := by
  rw [Arc.TwistedGeometricSum, finsum_eq_sum_of_support_subset (s := CF)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    split_ifs with h
    · rfl
    · rw [hgood _ ((hCF q).1 hq).1 ((hCF q).1 hq).2.1 h, mul_zero]
  · intro q hq
    rw [Function.mem_support] at hq
    split_ifs at hq with h
    · have hx : ∃ x, φ (star x * rat q.out * x) ≠ 0 := by
        by_contra H
        push Not at H
        apply hq
        simp only [discreteQuotientIntegral, H, integral_zero, mul_zero]
      obtain ⟨x, hx⟩ := hx
      exact (hCF q).2 ⟨hreg _ x hx, h.2.2, x, subset_tsupport _ hx⟩
    · exact absurd rfl hq
theorem unfold {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H) [IsTwoSidedHaarMeasure μ]
    (Γ : Subgroup H) [Countable Γ] (D : Set H) (hD : IsFundamentalDomain Γ D μ) (hΓ : Ct.MeetsCompactsFinitely Γ) (θ : H →* H)
    (hθ : Continuous θ) (hθΓ : ∀ γ ∈ Γ, θ γ ∈ Γ) (F : H → ℂ) (mF : Measurable F) {J : Type} [Fintype J] (d : J → H)
    (hd : ∀ k, d k ∈ Γ)
    (hI : ∀ k, Integrable (fun x => F ((θ x)⁻¹ * d k * x)) (qm (stab Γ θ (d k)).subtype Measure.count μ))
    (hdis : ∀ k k', ∀ b ∈ Γ, (θ b)⁻¹ * d k * b = d k' → k = k')
    (hcov : ∀ γ ∈ Γ, ∀ x, F ((θ x)⁻¹ * γ * x) ≠ 0 → ∃ k, ∃ b ∈ Γ, γ = (θ b)⁻¹ * d k * b) :
    ∫ x in D, ∑' γ : Γ, F ((θ x)⁻¹ * γ * x) ∂μ =
      ∑ k, discreteQuotientIntegral (stab Γ θ (d k)) μ fun x => F ((θ x)⁻¹ * d k * x) := by
  have hT : ∀ k, Ct.MeetsCompactsFinitely (stab Γ θ (d k)) := fun k Q hQ => (hΓ Q hQ).subset fun _ hx => ⟨hx.1, hx.2.1⟩
  have i1 : ∀ k, DiscreteTopology (stab Γ θ (d k)) := fun k => (hT k).disc
  have cl : ∀ k, IsClosed (stab Γ θ (d k) : Set H) := fun k => Subgroup.isClosed_of_discrete
  have i2 : ∀ k, LG (stab Γ θ (d k)) := fun k => LG.sub _ (cl k)
  have i3 : ∀ k, IsTwoSidedHaarMeasure (Measure.count : Measure (stab Γ θ (d k))) := fun k => Ct.uh_count_of_discreteTopology _
  rw [SimpleTraceFormula.geo H μ Γ D hD θ hθ hθΓ F mF J (fun k => stab Γ θ (d k)) (fun _ => Measure.count)
    (fun k => (stab Γ θ (d k)).subtype) (fun _ => ⊤) (fun _ => {1}) d
    (fun k => ⟨(cl k).isClosedEmbedding_subtypeVal, fd_top, by simp, hd k, fun s => s.2.2, fun b => ?_, hI k⟩)
    hdis hcov]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Measure.real, Measure.count_singleton]
    simp only [ENNReal.toReal_one, Complex.ofReal_one, one_mul]
    rfl
  · rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]; rfl
variable [LG A.ArchimedeanGLProduct] [LG (FiniteAdelicUnits₃ E 𝔅)]
  {A' ι κ δ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι]
  [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
theorem geoH (hN : 0 < N) (hlef : EulerPoincareLefschetz) (hs : SoftAt A) (hP : EllipticOrbitsProperAt A) (hF : FinAt A)
    (g : Glob A.ArchimedeanGLProduct (FiniteAdelicUnits₃ E 𝔅)) (S : Sym A.ArchimedeanGLProduct A' ι κ) (w : S.CoefficientSystem δ) (s₀ : A.ArchimedeanGLProduct) (t : A.I → GL (Fin N) ℂ → ℂ)
    (hS : TwistedSetting A g S w s₀ t) (φ : FiniteAdelicUnits₃ E 𝔅 → ℂ) (hφ : IsLocallyConstantCompactSupport₂ φ)
    (hreg : ∀ (b : 𝔅ˣ) x, φ (star x * rat b * x) ≠ 0 → IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b))
    (hgood : ∀ b : 𝔅ˣ, IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ b) → A.EllI (twistedNorm₂ b) → ¬ A.Good (twistedNorm₂ b) →
      discreteQuotientIntegral ((twC b).map rat) g.μf (fun x => φ (star x * rat b * x)) = 0) :
    ∃ V, IsOpen V ∧ (S.K : Set A.ArchimedeanGLProduct) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) →
      ∫ x in g.D, AutomorphicKernel g.Γ (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) φ) (g.θ x) x ∂g.μ = 2 * A.TwistedGeometricSum g.μf (A.chi t) φ := by
  have := hs.1
  have := g.hG
  have hst := cont_star_units (R := FiniteAdelicAlgebra E 𝔅) hs.2.1
  have hinj := hs.2.2.2.2.2.2.1
  have hc : Continuous φ := hφ.1.continuous
  let CF := (hF.1 _ hφ.2).toFinset
  have hCF : ∀ q, q ∈ CF ↔ IsRegularSemisimpleUnit (E := E) N (twistedNorm₂ q.out) ∧ A.EllI (twistedNorm₂ q.out) ∧
      ∃ x, star x * rat q.out * x ∈ tsupport φ := fun q => Set.Finite.mem_toFinset _
  have ar : ∀ (q : CF) (j : ℤ), ∃ y k, (S.θ y)⁻¹ * (s₀⁻¹ * gk A q.1.out j) * y = k ∧ S.Ell k ∧
      (w.I * w.W k).trace = ∏ i, t i (A.gl i (twistedNorm₂ q.1.out)) := fun q j =>
    archH A hS hN _ _ ((hCF q).1 q.2).1 ((hCF q).1 q.2).2.1 (conjTranspose_inv_mul_eq_nrmT hS _ j)
  choose yy kk hk hE htr using ar
  have hTf : ∀ q : CF, Ct.MeetsCompactsFinitely ((twC q.1.out).map (rat (E := E))) := fun q =>
    dsc_Tf_of_injective hS hN hinj _ (arch_cpt _ _ _ (hk q 0) (hE q 0) isCompact_singleton)
  obtain ⟨V, hVo, hKV, hV, hV1⟩ := exV hS hN hs (hlef _ _ _ _ S g.μG inferInstance inferInstance) hφ.2
    (Finset.univ.image fun p : CF × Fin 2 => kk p.1 (p.2 : ℕ)) (fun k hk' => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hk'; exact hE _ _)
  refine ⟨V, hVo, hKV, fun Φ hΦ hΦV => ?_⟩
  have mF : Measurable (g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) φ) :=
    (((cont_phi w hΦ).comp (continuous_const.mul (continuous_fst.comp g.e.continuous))).mul
      (hc.comp (continuous_snd.comp g.e.continuous))).measurable
  have key := unfold g.μ g.Γ g.D g.hD g.disc g.θ.toMonoidHom g.θ.continuous (fun γ h => (g.aut.lat γ).2 h) _ mF
    (fun p : CF × Fin 2 => rep g p.1.1 p.2) (fun p => mem_gam hS _ _)
    (fun p => orbitalIntegral_integrable hS hN hinj hst _ _ (hTf p.1)
      (hP.1 _ ((hCF p.1).1 p.1.2).1 ((hCF p.1).1 p.1.2).2.1) hΦ hc hφ.2 _ _ (hk p.1 _) (hE p.1 _))
    (fun p p' b hb h => Prod.ext (Subtype.ext (disj hS hN hinj _ _ _ _ b hb h).1) (disj hS hN hinj _ _ _ _ b hb h).2)
    (fun γ hγ x h => cover hS hinj hV hΦV hreg CF (fun q a b c => (hCF q).2 ⟨a, b, c⟩) γ hγ x h)
  refine key.trans ?_
  rw [sigH_eq g.μf _ φ hreg hgood CF hCF, ← Finset.sum_coe_sort CF, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : ∀ j : Fin 2, (discreteQuotientIntegral (stab g.Γ g.θ.toMonoidHom (rep g q.1 j)) g.μ fun x =>
      g.tensorTestFunction₂ (fun x => w.φ Φ (s₀⁻¹ * x)) φ ((g.θ.toMonoidHom x)⁻¹ * rep g q.1 j * x)) =
      A.chi t (minpoly E (twistedNorm₂ q.1.out).val) *
        discreteQuotientIntegral ((twC q.1.out).map rat) g.μf fun x => φ (star x * rat q.1.out * x) := fun j => by
    rw [chi_eq A hN t hS.cls _ ((hCF q).1 q.2).1.1 ((hCF q).1 q.2).1.2, ← htr q (j : ℕ)]
    exact orbitalIntegral_class hS hN hinj hst _ _ (hTf q) hΦ hc _ _ (hk q _)
      (hV1 _ (Finset.mem_image.2 ⟨(q, j), Finset.mem_univ _, rfl⟩) Φ hΦ hΦV)
  rw [Fin.sum_univ_two, e 0, e 1, two_mul]
end UnitaryBaseChange.UnitaryGeometricSide
end
end
section
namespace UnitaryBaseChange
theorem geo : Geo := by
  intro hlef hs E _ _ _ 𝔅 _ _ _ _ _ N A hN hP hF _ _ _ _ A' ι κ δ _ _ _ _ _ _ _ _ _
  exact ⟨UnitaryGeometricSide.geoH hN hlef (hs E 𝔅 N A hN) hP hF, UnitaryGeometricSide.geoU A hN hlef (hs E 𝔅 N A hN) hP hF A' ι κ δ⟩
end UnitaryBaseChange
end
