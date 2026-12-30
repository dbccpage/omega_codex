import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.GenericDimensionStatement

noncomputable section

open Classical

namespace PadicSections.G.CartierProductFamilyPart01

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.CartierIterateStablePart PadicSections.G.StablePartMultiplication PadicSections.G.BiformFamilyDimension

theorem m_of (hFamilyDimensionConstant : FamilyDimensionConstant) (hMst : Mst) (hCartierSurjectiveIffInjective : CartierSurjectiveIffInjective) (hMnz : Mnz) (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement)
    (hDe2 : DerivationStatementTwo) (hPp : MultiplicationByIntegerProperty) (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) :
    PadicSections.G.CartierProductFamilyReduction.M := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU hN
  obtain ⟨a₀, D₀, hG₀, hK₀, hN₀⟩ := hN
  refine ⟨0, fun c _ a hGa D hK => ?_⟩
  set G₁ : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂) :=
    fun a D => U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) with hG₁
  set G₂ : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂) :=
    fun _ D => TensorDifferentials Δ₁ Δ₂ D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) with hG₂
  have hF1 : Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ G₁ := fam_meet hTn2 hCa0 hDe2 hp hUm h1 h2 Δ₁ Δ₂ hU
  have hF2 : Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ G₂ :=
    fam_meet hTn2 hCa0 hDe2 hp hUm h1 h2 Δ₁ Δ₂ (unramifiedTowerFamily_biforms hTn2 hCa0 hDe2 hp hUm h1 h2 Δ₁ Δ₂ π₁ π₂)
  have hn : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
  set b := p ^ c • a with hb
  have hGb : T.Gen h (k0 K k Ω) b := PadicSections.G.GenericPrimePowerMultiple.gen_pow hPp p K k Ω hp hUm h T hT a hGa c
  have hKb : K2 T π₁ π₂ b D :=
    ⟨PadicSections.G.GenericPrimePowerMultiple.kc_nsmul_of_kc_nsmul_map hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm C₁ h1 h T hT π₁ hm1 _ hn a D.1 hK.1,
     PadicSections.G.GenericPrimePowerMultiple.kc_nsmul_of_kc_nsmul_map hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm C₂ h2 h T hT π₂ hm2 _ hn a D.2 hK.2⟩
  have hGpb : T.Gen h (k0 K k Ω) (p • b) := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hUm h T hT b hGb
  have hKpb : K2 T π₁ π₂ (p • b) (p • D) :=
    ⟨point_divisor_relation_nsmul hKtc hp hUm h1 hT hm1 hKb.1 p hp.one_lt.le,
     point_divisor_relation_nsmul hKtc hp hUm h2 hT hm2 hKb.2 p hp.one_lt.le⟩
  have hspo : ∀ E : C₁.Dv × C₂.Dv, Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ E) ≤ TensorDifferentials Δ₁ Δ₂ E := fun E =>
    Submodule.span_le.mpr fun t ht => mem_biforms_of_mem_stablePart Δ₁ Δ₂ E ht
  have hfin : ∀ E : C₁.Dv × C₂.Dv, FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ E) := fun E =>
    biformSpaceFiniteDimensional_holds K Ω C₁ C₂ h1 h2 Δ₁ Δ₂ E
  have hfinS : ∀ E : C₁.Dv × C₂.Dv, FiniteDimensional Ω (Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ E)) :=
    fun E => have := hfin E; Submodule.finiteDimensional_of_le (hspo E)
  have hfin1 : ∀ a E, FiniteDimensional Ω (G₁ a E) := fun a E =>
    have := hfinS E; Submodule.finiteDimensional_of_le inf_le_right
  have hG2e : ∀ E, G₂ b E = Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ E) := fun E => inf_eq_right.mpr (hspo E)
  have hdim2 := hFamilyDimensionConstant p K k Ω hp hUm h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 G₂ hF2 (p • b) b (p • D) D
    hGpb hGb hKpb hKb
  have hG2e' : G₂ (p • b) (p • D) = Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ (p • D)) := inf_eq_right.mpr (hspo _)
  rw [hG2e', hG2e] at hdim2
  have hinj2 := (hCartierSurjectiveIffInjective p K k Ω hp hUm C₁ C₂ h1 h2 Δ₁ Δ₂ _ _ (hfinS _) (hfinS _)
    (fun t ht => Submodule.subset_span (tensorCartier_mem_stablePart hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D
      (mem_stablePart_of_mem_span hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ _ ht))) hdim2).mp (fun t ht => by
        obtain ⟨t', ht', e⟩ := hMst p K k Ω hp hUm C₁ C₂ h1 h2 Δ₁ Δ₂ D t
          (mem_stablePart_of_mem_span hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D ht)
        exact ⟨t', Submodule.subset_span ht', e⟩)
  have hdim1 := hFamilyDimensionConstant p K k Ω hp hUm h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 G₁ hF1 (p • b) b (p • D) D
    hGpb hGb hKpb hKb
  have honto := (hCartierSurjectiveIffInjective p K k Ω hp hUm C₁ C₂ h1 h2 Δ₁ Δ₂ (G₁ (p • b) (p • D)) (G₁ b D) (hfin1 _ _)
    (hfin1 _ _) ((hF1 b D hGb hKb).2.2.2.2) hdim1).mpr (fun t ht h0 =>
      hinj2 t (Submodule.mem_inf.mp ht).2 h0)
  have hnz0 := hMnz p K k Ω hp hUm h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ U hU a₀ D₀ hG₀ hK₀ hN₀
  have hdim0 := hFamilyDimensionConstant p K k Ω hp hUm h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 G₁ hF1 b a₀ D D₀
    hGb hG₀ hKb hK₀
  have hne : G₁ b D ≠ ⊥ := by
    intro h0
    apply hnz0
    have := hfin1 a₀ D₀
    rw [← Submodule.finrank_eq_zero, ← hdim0, h0, finrank_bot]
  refine ⟨hne, fun t ht => mem_stablePart_of_mem_span hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D (Submodule.mem_inf.mp ht).2,
    fun t ht => ?_⟩
  obtain ⟨t', ht', e⟩ := honto t ht
  refine ⟨t', ?_, e⟩
  show t' ∈ U (p ^ c • (p • a)) (p • D) ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ (p • D))
  rw [smul_comm (p ^ c) p a]
  exact ht'

end PadicSections.G.CartierProductFamilyPart01
