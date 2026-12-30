import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.Stabilization

noncomputable section

open Classical

namespace PadicSections.G.StablePartNonzero

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DoubleCartierSemilinear PadicSections.G.GaloisActionBiforms PadicSections.G.CartierIterateStablePart PadicSections.G.StablePartMultiplication PadicSections.G.BiformFamilyDimension

theorem inf_span_stable_ne_bot_of_not_nilpotent (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hPp : MultiplicationByIntegerProperty) (hKtc : Ktc) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hUm : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C₁ C₂ : Cv K Ω}
    (h1 : C₁.IsCurveModel) (h2 : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hm1 : Mor k C₁ T π₁) (hm2 : Mor k C₂ T π₂)
    {U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)} (hU : Fam p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U)
    {a : T.M} {D : C₁.Dv × C₂.Dv} (ha : T.Gen h (k0 K k Ω) a) (hK : K2 T π₁ π₂ a D)
    (hN : ¬ DichotomyFirstCase p Δ₁ Δ₂ T U a D) : U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) ≠ ⊥ := by
  have hGe : ∀ e : ℕ, T.Gen h (k0 K k Ω) (p ^ e • a) := fun e =>
    PadicSections.G.GenericPrimePowerMultiple.gen_pow hPp p K k Ω hp hUm h T hT a ha e
  have hKe : ∀ e : ℕ, K2 T π₁ π₂ (p ^ e • a) (p ^ e • D) := fun e =>
    ⟨point_divisor_relation_nsmul hKtc hp hUm h1 hT hm1 hK.1 (p ^ e) (Nat.one_le_pow _ _ hp.pos),
     point_divisor_relation_nsmul hKtc hp hUm h2 hT hm2 hK.2 (p ^ e) (Nat.one_le_pow _ _ hp.pos)⟩
  have hsm : ∀ (e : ℕ) {X : Type} [AddMonoid X] (x : X), p ^ (e + 1) • x = p • (p ^ e • x) := by
    intro e X _ x; rw [pow_succ', mul_smul]
  have hstep : ∀ e : ℕ, ∀ s ∈ U (p ^ (e + 1) • a) (p ^ (e + 1) • D),
      C2 p Δ₁ Δ₂ s ∈ U (p ^ e • a) (p ^ e • D) := by
    intro e s hs
    rw [hsm e a, hsm e D] at hs
    exact (hU _ _ (hGe e) (hKe e)).2.2.2.2 s hs
  have hinU : ∀ e : ℕ, ∀ s ∈ U (p ^ e • a) (p ^ e • D), (C2 p Δ₁ Δ₂)^[e] s ∈ U a D := by
    intro e
    induction e with
    | zero => intro s hs; simpa using hs
    | succ e ih =>
      intro s hs
      rw [Function.iterate_succ_apply]
      exact ih _ (hstep e s hs)
  set V : ℕ → Submodule Ω (TensorFunctionField C₁ C₂) := fun e =>
    Submodule.span Ω ((C2 p Δ₁ Δ₂)^[e] '' (U (p ^ e • a) (p ^ e • D) : Set (TensorFunctionField C₁ C₂))) with hVdef
  have hVe : ∀ e, (V e : Set (TensorFunctionField C₁ C₂)) =
      (C2 p Δ₁ Δ₂)^[e] '' (U (p ^ e • a) (p ^ e • D) : Set (TensorFunctionField C₁ C₂)) := fun e =>
    Set.Subset.antisymm (fun z hz => PadicSections.G.CartierImageStabilization.img_sub hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ e _ z hz)
      Submodule.subset_span
  have hfin : FiniteDimensional Ω (TensorDifferentials Δ₁ Δ₂ D) := biformSpaceFiniteDimensional_holds K Ω C₁ C₂ h1 h2 Δ₁ Δ₂ D
  have hanti : ∀ e, V (e + 1) ≤ V e := fun e => by
    rw [← SetLike.coe_subset_coe, hVe, hVe]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨C2 p Δ₁ Δ₂ s, hstep e s hs, by rw [Function.iterate_succ_apply]⟩
  have hle : ∀ e, V e ≤ TensorDifferentials Δ₁ Δ₂ D := fun e => by
    rw [← SetLike.coe_subset_coe, hVe]
    rintro _ ⟨s, hs, rfl⟩
    exact (hU a D ha hK).1 (hinU e s hs)
  obtain ⟨E, hE⟩ := PadicSections.G.CartierImageStabilization.stab (TensorDifferentials Δ₁ Δ₂ D) V hanti hle
  have hN' : ∃ t ∈ U (p ^ E • a) (p ^ E • D), (C2 p Δ₁ Δ₂)^[E] t ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hN ⟨E, hc⟩
  obtain ⟨t₀, ht₀, hz⟩ := hN'
  set z := (C2 p Δ₁ Δ₂)^[E] t₀
  have hzU : z ∈ U a D := hinU E t₀ ht₀
  have hzS : z ∈ StableTensorDifferentials p Δ₁ Δ₂ D := by
    intro e'
    rcases le_total e' E with h | h
    · exact PadicSections.G.CartierImageStabilization.tensorCartier_iterate_image_antitone hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D e' E h
        ⟨t₀, (hU _ _ (hGe E) (hKe E)).1 ht₀, rfl⟩
    · have hzV : z ∈ (V E : Set (TensorFunctionField C₁ C₂)) := by rw [hVe]; exact ⟨t₀, ht₀, rfl⟩
      rw [← hE e' h, hVe] at hzV
      obtain ⟨s, hs, hs'⟩ := hzV
      exact ⟨s, (hU _ _ (hGe e') (hKe e')).1 hs, hs'⟩
  rw [Submodule.ne_bot_iff]
  exact ⟨z, Submodule.mem_inf.mpr ⟨hzU, Submodule.subset_span hzS⟩, hz⟩

theorem m_holds (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hPp : MultiplicationByIntegerProperty) (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hKtg : Ktg) : PadicSections.G.CartierProductFamilyReduction.M := by
  have hFamilyDimensionConstant := PadicSections.G.FamilyDimensionConstancy.multiCubeCohomologyDim_holds hTn2 hKtb hKtc hKtf hKtg
  have hMst := PadicSections.G.CartierImageStabilization.cartier_stabilization_holds hTn2 hCa0
  have hCartierSurjectiveIffInjective := PadicSections.G.TensorMapInjectivity.cartierSurjectiveIffInjective_holds hTn2 hCa0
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
  have hnz0 := inf_span_stable_ne_bot_of_not_nilpotent hTn2 hCa0 hPp hKtc hp hUm hT h1 h2 Δ₁ Δ₂ hm1 hm2 hU hG₀ hK₀ hN₀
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


end PadicSections.G.StablePartNonzero
