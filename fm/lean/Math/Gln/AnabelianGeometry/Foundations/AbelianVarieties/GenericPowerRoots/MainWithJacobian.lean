import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem morphism_neg {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) : Mor k C T (-π) := by
  intro V y hy
  have h0 : π V = ZarhinThetaJacobians.cl T (Quotient.out (π V)) := (Quotient.out_eq' (π V)).symm
  set y₀ := Quotient.out (π V) with hy₀
  have hl : y + y₀ ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T y = ZarhinThetaJacobians.cl T (-y₀) := by
      rw [← hy]
      show -π V = _
      rw [h0]
      rfl
    have := QuotientAddGroup.eq_iff_sub_mem.1 this
    rwa [sub_neg_eq_add] at this
  obtain ⟨hfl, hσ, hred⟩ := hπ V y₀ h0
  refine ⟨?_, ?_, ?_⟩
  · have e : y = -y₀ + (y + y₀) := by abel
    calc T.fl y = T.fl (-y₀ + (y + y₀)) := by rw [← e]
      _ ≤ T.fl (-y₀) ⊔ T.fl (y + y₀) := PointFieldGenericSum.pointField_add_le hT _ _
      _ ≤ C.ptF (k0 K k Ω) V := sup_le ((PointFieldGenericSum.pointField_neg_le₂ hT y₀).trans hfl)
          (by rw [hT.o5c _ hl]; exact bot_le)
  · intro σ hσk
    show -π (C.gp σ V) = _
    rw [hσ σ hσk]
    show ZarhinThetaJacobians.cl T (-(σ • y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hσl := (hT.o4 σ).1 _ hl
    have : -(σ • y₀) - σ • y = -(σ • (y + y₀)) := by rw [smul_add]; abel
    rw [this]
    exact T.Λ.neg_mem hσl
  · intro s u rd rp hs hRj
    show -π (rp V) = _
    rw [hred s u rd rp hs hRj]
    show ZarhinThetaJacobians.cl T (-(T.red s y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hrl := (hT.o8 s hs).1 _ hl
    have : -(T.red s y₀) - T.red s y = -(T.red s (y + y₀)) := by rw [map_add]; abel
    rw [this]
    exact T.Λ.neg_mem hrl

theorem negatedMap_find {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    {T : ThetaVarietyData K Ω} {π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hF : Find C T π₁ π₂) (q : ℕ) (hq : q ≠ 0) :
    Find C T (fun V => q • π₁ V) (fun V => q • π₂ V) := by
  intro n hn x
  refine (hF (n * q) (mul_ne_zero hn (by exact_mod_cast hq)) x).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV ⊢
  refine ⟨hV.1, ?_⟩
  rw [mul_smul, natCast_zsmul, smul_add]
  exact hV.2

theorem negatedMap_glue (hSh : TensorDifferentialAuxiliaryC) (hSn1 : CurvePairStatementThree) (hScd : Scd) (hSd : CurvePairStatementFour) (hJac : Jac)
    (hpre : GenericPowerRootModuloLattice) (hkc : DivisorClassAlongMultiple) (hmor : MorphismAlongMultiple) (hg2 : ExistsGenericPointPair)
    (hom : BiformSpaceFiniteDimensional) (hfin : DivisionPointsFinite) (hh1 : PositiveDimensionOfOne) : SSd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hT8 hCz C hC hNH Δ π hπ U hOn hFd hFam a D ha hK
  by_cases hNl : DichotomyFirstCase p Δ Δ T U a D
  · exact Or.inl hNl
  right
  have hπn : Mor k C T (-π) := morphism_neg hT hπ
  have h1 : 1 ≤ h := hh1 p K k Ω hp hU h T hT C C hC.1 hC.1 π (-π) hOn
  obtain ⟨c, hGd⟩ := hSh p K k Ω hp hU h T hT hT8 hCz C C hC.1 hC.1 Δ Δ π (-π) hπ hπn U hFam
    ⟨a, D, ha, hK, hNl⟩
  have hq : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
  have hq0 : p ^ c ≠ 0 := by omega
  have hπ₁' : Mor k C T (fun V => p ^ c • π V) := hmor p K k Ω hp hU C hC.1 h T hT π hπ (p ^ c)
  have hπ₂' : Mor k C T (fun V => p ^ c • (-π) V) :=
    hmor p K k Ω hp hU C hC.1 h T hT (-π) hπn (p ^ c)
  obtain ⟨c₁, hN1⟩ := hSn1 p K k Ω hp hU h T hT hT8 C C hC.1 hC.1 Δ Δ _ _ hπ₁' hπ₂' _ hGd
  obtain ⟨c₂, j₀, hW⟩ := hSd p K k Ω hp hU h T hT hCz C C hC.1 hC.1 Δ Δ _ _ hπ₁' hπ₂'
  obtain ⟨a', ha', hy⟩ := hpre p K k Ω hp hU h T hT c a ha
  have hK' : K2 T (fun V => p ^ c • π V) (fun V => p ^ c • (-π) V) a' D :=
    ⟨hkc p K k Ω hp hU C hC.1 h T hT π hπ (p ^ c) a a' D.1 hq hK.1 hy,
     hkc p K k Ω hp hU C hC.1 h T hT (-π) hπn (p ^ c) a a' D.2 hq hK.2 hy⟩
  have hUeq : U (p ^ c • a') D = U a D := by
    have := (hFam a D ha hK).2.1 (p ^ c • a' - a) hy
    simpa using this
  have hOn' := sumMapGenericallyInjective_nsmul hOn (p ^ c) hq0
  have hFd' := negatedMap_find hFd (p ^ c) hq0
  have hneg : (fun V => p ^ c • (-π) V) = -(fun V => p ^ c • π V) := by
    funext V
    simp only [Pi.neg_apply, smul_neg]
  have hfinO : Module.Finite Ω (TensorDifferentials Δ Δ D) := hom K Ω C C hC.1 hC.1 Δ Δ D
  have hsub : Submodule.span Ω (StableTensorDifferentials p Δ Δ D) ≤ TensorDifferentials Δ Δ D := by
    rw [Submodule.span_le]
    intro t ht
    obtain ⟨t', ht', he⟩ := ht 0
    simp only [pow_zero, one_smul, Function.iterate_zero, id_eq] at ht' he
    rw [← he]; exact ht'
  have : Module.Finite Ω (Submodule.span Ω (StableTensorDifferentials p Δ Δ D)) :=
    Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  have key : ∀ j : ℕ, j₀ ≤ j → 2 ≤ j → ¬ p ∣ j →
      Module.finrank Ω (Submodule.span Ω (StableTensorDifferentials p Δ Δ D)) * (j ^ 2) ^ (2 * h) ≤
        Module.finrank Ω ↥(U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ Δ D)) * ((j ^ 2) ^ 2 + c₁) ^ h +
          c₂ * (j ^ 2) ^ (2 * h - 1) := by
    intro j hj hj2 hpj
    have hpm : ¬ p ∣ j ^ 2 := fun hd => hpj (hp.dvd_of_dvd_pow hd)
    obtain ⟨P₁, P₂, hG2⟩ := hg2 p K k Ω hp hU C C hC.1 hC.1
    have hXf := hfin p K k Ω hp hU h T hT (j ^ 2) hpm (p ^ c • π P₁ + p ^ c • (-π) P₂)
    obtain ⟨b₀, hb₀, hϑ⟩ := hT.o11 (hXf.toFinset.image (fun x => Quotient.out x)) {1} (by
      intro n hn
      rw [Finset.mem_singleton] at hn
      subst hn
      intro hd
      have h1' : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) hd
      have : p = 1 := by exact_mod_cast h1'
      exact hp.one_lt.ne' this)
    let S : Sf T C C := ⟨Δ, Δ, fun V => p ^ c • π V, fun V => p ^ c • (-π) V, j ^ 2, P₁, P₂, b₀⟩
    have hS : S.IsAdmissible₂ k p := by
      refine ⟨hC.1, hC.1, hπ₁', hπ₂', hpm, hG2, hb₀, ?_⟩
      intro x
      have hx : Quotient.out x.1 ∈ hXf.toFinset.image (fun x => Quotient.out x) :=
        Finset.mem_image_of_mem _ (hXf.mem_toFinset.2 x.2)
      have := hϑ _ hx 1 (Finset.mem_singleton_self 1)
      simpa [Sf.rep] using this
    obtain ⟨N, hmono, hMd, hObjectMapSurjective, hfin1, hbd⟩ := hN1 S rfl rfl rfl rfl hS
    obtain ⟨W, hWf, hWER, hWW, hWbd⟩ := hW S j a' D rfl rfl rfl rfl hS rfl hj ha' hK'
    have hWsup : W ≤ ⨆ n, N n := fun γ hγ =>
      hScd p K k Ω hp hU h T hT hJac C hC hNH S (⨆ n, N n) rfl hneg hS hOn' hFd' hMd γ
        (hWER γ hγ).1 (hWER γ hγ).2
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, W ≤ N n₀ := by
      have hc : IsCompactElement W :=
        (Submodule.fg_iff_compact W).1 (Module.Finite.iff_fg.1 hWf)
      obtain ⟨x, ⟨n₀, rfl⟩, hx⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le
        (α := Submodule (k0 K k Ω) (S.X → Ω)) W).1 hc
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
    calc Module.finrank Ω (Submodule.span Ω (StableTensorDifferentials p Δ Δ D)) * (j ^ 2) ^ (2 * h)
        ≤ Module.finrank (k0 K k Ω) W + c₂ * (j ^ 2) ^ (2 * h - 1) := hWbd'
      _ ≤ Module.finrank (k0 K k Ω) (N 1) + c₂ * (j ^ 2) ^ (2 * h - 1) := by omega
      _ ≤ _ := by
        have : Module.finrank (k0 K k Ω) (N 1) ≤
            Module.finrank Ω ↥(U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ Δ D)) * ((j ^ 2) ^ 2 + c₁) ^ h := hb
        omega
  have hle := PadicSections.G.AsymptoticChain.le_of_asymptotic_bound _ _ c₁ c₂ h p j₀ h1 hp.two_le key
  have heq : U a D ⊓ Submodule.span Ω (StableTensorDifferentials p Δ Δ D) = Submodule.span Ω (StableTensorDifferentials p Δ Δ D) :=
    Submodule.eq_of_le_of_finrank_le inf_le_right hle
  intro t ht
  have hmem : t ∈ Submodule.span Ω (StableTensorDifferentials p Δ Δ D) := Submodule.subset_span ht
  rw [← heq] at hmem
  exact hmem.1

end PadicSections.G.Mv
