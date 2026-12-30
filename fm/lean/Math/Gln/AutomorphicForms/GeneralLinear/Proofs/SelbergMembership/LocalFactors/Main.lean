import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.LocalFactors.Polynomials

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_loc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.SelbergMembership GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem main : NumberFieldPlaces.St_q1 → LocalZetaFunction.St_chr → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → LocalZetaFunction.SeriesQuotientWithOrders → LocalZetaFunction.LocalTransformsPreserveTestFunctions → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_cau → LocalZetaFunction.St_pi → LocalZetaFunction.LocalFunctionalEquationEigenform → LocalZetaFunction.CongruenceIndicatorIsTestFunction → LocalZetaFunction.EigenformClassNonempty → WhittakerRays.St_o0 → WhittakerRays.St_o1 → WhittakerRays.St_o4 → SelbergMembership.St_loc := by
  intro hq1 hchr hgs1 hgs2 hgso hloc2 hstR hlevj hcau hpi hlfe hik hclne ho0 ho1 ho4 k _ _ _ v μ _ f hf
  obtain ⟨φ₀, hφ₀⟩ := hclne k f hf
  obtain ⟨o, hg⟩ := ho0 k v f hf
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k v μ f φ₀ hφ₀
  have hG := hgs2 k v μ f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := hgso k v μ f o c φ₀ hφ₀ hg hG
  have hRg : Rep v f.n c P Q := ⟨hQ, σ, hS⟩
  obtain ⟨-, M, φ, -, hlt, ht0, hCl, hSmp, C, hC, hid⟩ := hlfe k v μ f c 1 hf hG
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨hIKT, hIKB, V, hV, hIo⟩ := hik k v f.n μ (pv v M.val) ht0 hlt
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, -⟩ := hloc2 k v f.n μ (pv v M.val) ρ hρ ht0 hlt
  set t := pv v M.val with htdef
  set IKf : Mx f.n (v.adicCompletion k) → ℂ := fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0 with hIKf
  set R₁ := ρ / ‖t‖ with hR₁
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) t φ := (hlevj k v f.n M φ).1 hSmp.1
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have htR : ‖t‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have sa0 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e IKf) φ g = (if e = 0 then (V : ℂ) else 0) * φ g := by
    intro e g; rw [hIo (G k f.n) (finitePlaceEmbedding v) φ hLj]; split_ifs <;> simp
  have sa1 : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) φ g = c e * φ g := by
    intro e g
    obtain ⟨R, hRR, hRge⟩ := ((hG.2 φ hCl).and (eventually_ge_atTop R₁)).exists
    have := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ _ ρ t Cb R₁ R hρ ht0 hlt hLj hCb htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
    rw [ballChar_eq_indicatorChar, this, ← ballChar_eq_indicatorChar]; exact hRR e g
  have sa0b : ∀ e g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (ConjTransposeFourierTransform v μ IKf)) φ g = (c₁ * c e) * φ g := by
    intro e g; rw [hF0, ioC, sa1]; ring
  set N := TranslatedInnerProduct φ φ 1 with hN
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hA := hAu φ hφs
  obtain ⟨-, -, -, -, hnz, -⟩ := hpi k f.n ω φ φ φ f.pos hω hA hA hA
  have hN0 : N ≠ 0 := fun h => hcf.ne (hnz h)
  have t0 : tc v μ IKf φ = fun e => if e = 0 then (V : ℂ) * N else 0 := by
    rw [tcS μ IKf φ _ sa0]; funext e; rw [← hN]; split_ifs <;> simp
  have t0b : tc v μ (ConjTransposeFourierTransform v μ IKf) φ = fun e => c e * (c₁ * N) := by
    rw [tcS μ _ φ _ sa0b]; funext e; ring
  have r0 : Rep v f.n (tc v μ IKf φ) (Polynomial.C ((V : ℂ) * N)) 1 := by rw [t0]; exact rationalRepresentation_single v f.n _
  have r0b : Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ IKf) φ) (Polynomial.C (c₁ * N) * P) Q := by rw [t0b]; exact rationalRepresentation_mul_const hRg _
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hq : 0 < q v := by linarith
  have hVc : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have hc₁c : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
  have hO := fun z (hz : z ≠ 0) => GeneralLinearForms.Proofs₂.LocalZetaRootMultiplicities.rootMultiplicity_reflected_eq P Q hP hQ (C * (V * N)) (conj (c₁ * N)) (mul_ne_zero hC (mul_ne_zero hVc hN0)) (by simpa using mul_ne_zero hc₁c hN0) (q v) hq z hz (by
    intro X hX
    have := hid φ ⟨hφs, hSmp.1⟩ IKf hIKT hIKB _ _ _ _ P Q r0 r0b hRg X hX
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, map_mul] at this ⊢
    linear_combination this)
  obtain ⟨β, C', j, hβ0, hβ, hC', hE⟩ := core P Q hP hQ (q v) hq hO
  obtain ⟨α, p, -, -, hα, -, hop⟩ := ho4 k v f o hg hf
  have hz0 : ∀ z ∈ β, z ≠ 0 := fun z hz e => hβ0 (e ▸ hz)
  refine ⟨c, P, Q, β, C', j, hG, hRg, hP, ?_, fun z hz => ?_, hC', hE⟩
  · have : β ≤ (α : Multiset ℂ) := by
      refine Multiset.le_iff_count.2 fun z => ?_
      by_cases hz : z = 0
      · subst hz; rw [Multiset.count_eq_zero_of_notMem hβ0]; exact Nat.zero_le _
      · have h1 := hop z hz
        have h2 := ho z hz
        rw [hβ z hz, Multiset.coe_count]
        omega
    exact (Multiset.card_le_card this).trans (by simpa using hα)
  · refine ((ho1 k v f o hf hg z (hz0 z hz)).1).1 ?_
    have h1 := Multiset.count_pos.2 hz
    rw [hβ z (hz0 z hz)] at h1
    rw [ho z (hz0 z hz)]
    omega

end GeneralLinearForms.Proofs₂.SelbergMembership_loc
