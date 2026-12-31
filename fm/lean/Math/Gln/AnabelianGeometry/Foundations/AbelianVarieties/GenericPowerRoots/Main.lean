import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.StatementModuloLattice
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.DescendingChain

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sumMapGenericallyInjective_nsmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω}
    {L : IntermediateField K Ω} {T : ThetaVarietyData K Ω} {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hO : SumMapGenericallyInjective C₁ C₂ L T π₁ π₂) (q : ℕ) (hq : q ≠ 0) :
    SumMapGenericallyInjective C₁ C₂ L T (fun V => q • π₁ V) (fun V => q • π₂ V) := by
  intro n hn P₁ V₁ P₂ V₂ hG he
  apply hO (n * q) (mul_ne_zero hn (by exact_mod_cast hq)) P₁ V₁ P₂ V₂ hG
  rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  simpa only [smul_add] using he

theorem fnt_nsmul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω}
    {T : ThetaVarietyData K Ω} {π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hF : HasFiniteMultipleSumFibres C₁ C₂ T π₁ π₂) (q : ℕ) (hq : q ≠ 0) :
    HasFiniteMultipleSumFibres C₁ C₂ T (fun V => q • π₁ V) (fun V => q • π₂ V) := by
  intro n hn x
  refine (hF (n * q) (mul_ne_zero hn (by exact_mod_cast hq)) x).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV ⊢
  rw [mul_smul, natCast_zsmul, smul_add]
  exact hV

theorem multipleMapAssembly_glue (hSh : TensorDifferentialAuxiliaryC) (hSn1 : CurvePairStatementThree) (hSc : CurvePairStatementOne) (hSd : CurvePairStatementFour) (hpre : GenericPowerRootModuloLattice)
    (hkc : DivisorClassAlongMultiple) (hmor : MorphismAlongMultiple) (hg2 : ExistsGenericPointPair) (hom : BiformSpaceFiniteDimensional)
    (hfin : DivisionPointsFinite) (hh1 : PositiveDimensionOfOne) : CurveJacobianStatementD := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hT8 hCz C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ π₁ π₂ hπ₁ hπ₂ U hOn hFn hFam
    a D ha hK
  by_cases hNl : DichotomyFirstCase p Δ₁ Δ₂ T U a D
  · exact Or.inl hNl
  right
  have h1 : 1 ≤ h := hh1 p K k Ω hp hU h T hT C₁ C₂ hC₁ hC₂ π₁ π₂ hOn
  obtain ⟨c, hGd⟩ := hSh p K k Ω hp hU h T hT hT8 hCz C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ π₁ π₂ hπ₁ hπ₂ U hFam
    ⟨a, D, ha, hK, hNl⟩
  have hq : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
  have hq0 : p ^ c ≠ 0 := by omega
  have hπ₁' : Mor k C₁ T (fun V => p ^ c • π₁ V) := hmor p K k Ω hp hU C₁ hC₁ h T hT π₁ hπ₁ (p ^ c)
  have hπ₂' : Mor k C₂ T (fun V => p ^ c • π₂ V) := hmor p K k Ω hp hU C₂ hC₂ h T hT π₂ hπ₂ (p ^ c)
  obtain ⟨c₁, hN1⟩ := hSn1 p K k Ω hp hU h T hT hT8 C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ _ _ hπ₁' hπ₂' _ hGd
  obtain ⟨c₂, j₀, hW⟩ := hSd p K k Ω hp hU h T hT hCz C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ _ _ hπ₁' hπ₂'
  obtain ⟨a', ha', hy⟩ := hpre p K k Ω hp hU h T hT c a ha
  have hK' : K2 T (fun V => p ^ c • π₁ V) (fun V => p ^ c • π₂ V) a' D :=
    ⟨hkc p K k Ω hp hU C₁ hC₁ h T hT π₁ hπ₁ (p ^ c) a a' D.1 hq hK.1 hy,
     hkc p K k Ω hp hU C₂ hC₂ h T hT π₂ hπ₂ (p ^ c) a a' D.2 hq hK.2 hy⟩
  have hUeq : U (p ^ c • a') D = U a D := by
    have := (hFam a D ha hK).2.1 (p ^ c • a' - a) hy
    simpa using this
  have hOn' := sumMapGenericallyInjective_nsmul hOn (p ^ c) hq0
  have hFn' := fnt_nsmul hFn (p ^ c) hq0
  have hfinO : Module.Finite Ω (TensorDifferentials Δ₁ Δ₂ D) := hom K Ω C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ D
  have hsub : Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) ≤ TensorDifferentials Δ₁ Δ₂ D := by
    rw [Submodule.span_le]
    intro t ht
    obtain ⟨t', ht', he⟩ := ht 0
    simp only [pow_zero, one_smul, Function.iterate_zero, id_eq] at ht' he
    rw [← he]; exact ht'
  have : Module.Finite Ω (Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) :=
    Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  have key : ∀ j : ℕ, j₀ ≤ j → 2 ≤ j → ¬ p ∣ j →
      Module.finrank Ω (Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) * (j ^ 2) ^ (2 * h) ≤
        Module.finrank Ω ↥(U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) * ((j ^ 2) ^ 2 + c₁) ^ h +
          c₂ * (j ^ 2) ^ (2 * h - 1) := by
    intro j hj hj2 hpj
    have hpm : ¬ p ∣ j ^ 2 := fun hd => hpj (hp.dvd_of_dvd_pow hd)
    obtain ⟨P₁, P₂, hG2⟩ := hg2 p K k Ω hp hU C₁ C₂ hC₁ hC₂
    have hXf := hfin p K k Ω hp hU h T hT (j ^ 2) hpm (p ^ c • π₁ P₁ + p ^ c • π₂ P₂)
    obtain ⟨b₀, hb₀, hϑ⟩ := hT.o11 (hXf.toFinset.image (fun x => Quotient.out x)) {1} (by
      intro n hn
      rw [Finset.mem_singleton] at hn
      subst hn
      intro hd
      have h1' : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) hd
      have : p = 1 := by exact_mod_cast h1'
      exact hp.one_lt.ne' this)
    let S : Sf T C₁ C₂ := ⟨Δ₁, Δ₂, fun V => p ^ c • π₁ V, fun V => p ^ c • π₂ V, j ^ 2, P₁, P₂, b₀⟩
    have hS : S.IsAdmissible₂ k p := by
      refine ⟨hC₁, hC₂, hπ₁', hπ₂', hpm, hG2, hb₀, ?_⟩
      intro x
      have hx : Quotient.out x.1 ∈ hXf.toFinset.image (fun x => Quotient.out x) :=
        Finset.mem_image_of_mem _ (hXf.mem_toFinset.2 x.2)
      have := hϑ _ hx 1 (Finset.mem_singleton_self 1)
      simpa [Sf.rep] using this
    obtain ⟨N, hmono, hMd, hObjectMapSurjective, hfin1, hbd⟩ := hN1 S rfl rfl rfl rfl hS
    obtain ⟨W, hWf, hWER, hWW, hWbd⟩ := hW S j a' D rfl rfl rfl rfl hS rfl hj ha' hK'
    have hWsup : W ≤ ⨆ n, N n := fun γ hγ =>
      hSc p K k Ω hp hU h T hT C₁ C₂ S (⨆ n, N n) hS hOn' hFn' hMd γ (hWER γ hγ).1 (hWER γ hγ).2
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, W ≤ N n₀ := by
      have hc : IsCompactElement W :=
        (Submodule.fg_iff_compact W).1 (Module.Finite.iff_fg.1 hWf)
      obtain ⟨x, ⟨n₀, rfl⟩, hx⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le (α := Submodule (k0 K k Ω) (S.X → Ω)) W).1 hc
        (Set.range N) (Set.range_nonempty _) (directedOn_range.2 hmono.directed_le)
        (by rw [sSup_range]; exact hWsup)
      exact ⟨n₀, hx⟩
    obtain ⟨e, he⟩ : ∃ e, n₀ ≤ p ^ e := ⟨n₀, (Nat.lt_pow_self hp.one_lt).le⟩
    have hW1 : W ≤ N 1 := by
      have := PadicSections.G.AsymptoticChain.chain (S.C p (k0 K k Ω)) p (fun n => (N n : Set (S.X → Ω)))
        (W : Set (S.X → Ω)) hp.pos (fun n hn γ hγ γ' hC => (hObjectMapSurjective n hn).1 γ hγ γ' hC)
        (fun γ' hγ' => hWW.2 γ' hγ') e (fun γ hγ => hmono he (hn₀ hγ))
      exact this
    have hfr : Module.finrank (k0 K k Ω) W ≤ Module.finrank (k0 K k Ω) (N 1) :=
      Submodule.finrank_mono hW1
    have hb := hbd (show 2 ≤ j ^ 2 by nlinarith) a' D ha' hK'
    beta_reduce at hb
    rw [hUeq] at hb
    have hWbd' := hWbd
    calc Module.finrank Ω (Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) * (j ^ 2) ^ (2 * h)
        ≤ Module.finrank (k0 K k Ω) W + c₂ * (j ^ 2) ^ (2 * h - 1) := hWbd'
      _ ≤ Module.finrank (k0 K k Ω) (N 1) + c₂ * (j ^ 2) ^ (2 * h - 1) := by omega
      _ ≤ _ := by
        have : Module.finrank (k0 K k Ω) (N 1) ≤
            Module.finrank Ω ↥(U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) * ((j ^ 2) ^ 2 + c₁) ^ h := hb
        omega
  have hle := PadicSections.G.AsymptoticChain.le_of_asymptotic_bound _ _ c₁ c₂ h p j₀ h1 hp.two_le key
  have heq : U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) = Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) :=
    Submodule.eq_of_le_of_finrank_le inf_le_right hle
  intro t ht
  have hmem : t ∈ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D) := Submodule.subset_span ht
  rw [← heq] at hmem
  exact hmem.1

end PadicSections.G.Mv
