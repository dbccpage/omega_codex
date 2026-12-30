import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CanonicalRing.BasePointFree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_basePointFree_canonical_pencil (hRs : ResidueStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hN : IsNonHyperellipticGenusGeThree C) :
    ∃ s₀ ∈ B.LSp Δ.K₀, ∃ s₁ ∈ B.LSp Δ.K₀, s₀ ≠ 0 ∧ s₁ ≠ 0 ∧ ∀ V : C.CurvePlace₂,
      V.1.valuation s₀ = V.1.valuation (un C V) ^ (-Δ.K₀ V) ∨
      V.1.valuation s₁ = V.1.valuation (un C V) ^ (-Δ.K₀ V) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hun : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := fun V => by
    have hex : ∃ τ : C.F, B.IsUnif V τ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
    unfold un; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hbpf := canonicalSystem_basePointFree hRs p K k Ω hp hU C hC Δ hN
  have hne0 : ∀ V : C.CurvePlace₂, ∀ h : C.F, V.1.valuation h = V.1.valuation (un C V) ^ (-Δ.K₀ V) → h ≠ 0 := by
    intro V h hv h0
    rw [h0, map_zero] at hv
    exact (zpow_ne_zero _ (valuation_unif_pos (hun V)).ne') hv.symm
  obtain ⟨s₀, hs₀, hv₀⟩ := hbpf C.inf
  have hs₀0 := hne0 _ _ hv₀
  obtain ⟨Ds, hDs⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 s₀ hs₀0
  set S : Finset C.CurvePlace₂ := Ds.support ∪ Δ.K₀.support with hS
  have hgood0 : ∀ V ∉ S, V.1.valuation s₀ = V.1.valuation (un C V) ^ (-Δ.K₀ V) := by
    intro V hV
    have h1 : Ds V = 0 := by
      by_contra h; exact hV (by rw [hS]; simp [Finsupp.mem_support_iff, h])
    have h2 : Δ.K₀ V = 0 := by
      by_contra h; exact hV (by rw [hS]; simp [Finsupp.mem_support_iff, h])
    rw [hDs V _ (hun V), h1, h2, neg_zero]
  let W : C.CurvePlace₂ → Subspace Ω (B.LSp Δ.K₀) := fun V =>
    (B.LSp (Δ.K₀ - Finsupp.single V 1)).comap (B.LSp Δ.K₀).subtype
  have hWtop : ∀ V, W V ≠ ⊤ := by
    intro V hV
    obtain ⟨h, hh, hv⟩ := hbpf V
    have hmem : (⟨h, hh⟩ : B.LSp Δ.K₀) ∈ W V := by rw [hV]; trivial
    have h2 := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hmem V (un C V) (hun V)
    change V.1.valuation h ≤ _ at h2
    rw [hv, Finsupp.sub_apply, Finsupp.single_eq_same,
      zpow_le_zpow_iff_right_of_lt_one₀ (valuation_unif_pos (hun V)) (hun V).1] at h2
    omega
  have hnot : (⊤ : Subspace Ω (B.LSp Δ.K₀)) ∉ S.image W := by
    intro h
    obtain ⟨V, -, hV⟩ := Finset.mem_image.1 h
    exact hWtop V hV
  have hcov := Subspace.biUnion_ne_univ_of_top_notMem hnot
  obtain ⟨x, hx⟩ : ∃ x : B.LSp Δ.K₀, ∀ V ∈ S, x ∉ W V := by
    by_contra hcon
    push Not at hcon
    apply hcov
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Finset.mem_image, exists_prop]
    obtain ⟨V, hV, hy⟩ := hcon y
    exact ⟨W V, ⟨V, hV, rfl⟩, hy⟩
  have hxgood : ∀ V ∈ S, V.1.valuation (x : C.F) = V.1.valuation (un C V) ^ (-Δ.K₀ V) := by
    intro V hV
    have hxV := hx V hV
    have hxK := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 x.2
    by_contra hne
    apply hxV
    show (x : C.F) ∈ B.LSp (Δ.K₀ - Finsupp.single V 1)
    rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
    intro V' τ hτ
    by_cases hVV : V' = V
    · subst hVV
      have hve := PadicSections.G.DerivationRegularUniformizer.unif_val_eq V' (hun V') hτ
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, ← hve]
      have hle := hxK V' (un C V') (hun V')
      have g0 := valuation_unif_pos (hun V')
      have g1 := (hun V').1
      by_cases h0 : (x : C.F) = 0
      · rw [h0, map_zero]; exact zero_le
      obtain ⟨m, hm⟩ := exists_valuation_eq_unif_zpow₂ hF (hun V') _ h0
      rw [hm, zpow_le_zpow_iff_right_of_lt_one₀ g0 g1] at hle ⊢
      rw [hm] at hne
      have : m ≠ -Δ.K₀ V' := fun e => hne (by rw [e])
      omega
    · rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hVV), sub_zero]
      exact hxK V' τ hτ
  refine ⟨s₀, hs₀, if (x : C.F) = 0 then s₀ else x, by split_ifs; exacts [hs₀, x.2], hs₀0,
    by split_ifs with h; exacts [hs₀0, h], fun V => ?_⟩
  by_cases hV : V ∈ S
  · right
    have hx0 : (x : C.F) ≠ 0 := hne0 V _ (hxgood V hV)
    rw [if_neg hx0]; exact hxgood V hV
  · left; exact hgood0 V hV

end PadicSections.G.Mv
