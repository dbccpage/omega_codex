import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.SecondClause

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cubicThetaFirstClauses_of_premises (hS0a : S0a) (hS0b : S0b) (hC0 : C0) : CubicThetaFirstClauses := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS hF hO x
  have hb := hS.2.2.2.2.2.2.1
  have hne := hS.2.2.2.2.2.2.2 x
  have hcl := (hC0 p K k Ω hp hU).1
  have hA : T.IsFixedOverSubfield (k0 K k Ω) (3 • S.b₀) := thetaPoint_fixed_nsmul 3 hb
  have hsec : ∀ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) → ∑ i, B i = 3 • S.b₀ →
      T.ThetaTranslateProduct B ∈ T.Sec (k0 K k Ω) 3 (3 • S.b₀) := by
    intro B hB hs
    have := (hS0a p K k Ω hp hU h T hT _ hcl).1 3 B (by norm_num) hB; rwa [hs] at this
  refine ⟨?_, ?_, ?_⟩
  ·
    set c : Ω := (T.ϑ (S.rep x + S.b₀) ^ 3)⁻¹
    let ev : (T.M → Ω) →ₗ[k0 K k Ω] Ω := (LinearMap.mulLeft (k0 K k Ω) c) ∘ₗ (LinearMap.proj (S.rep x))
    set V := Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) 3 (3 • S.b₀))
    obtain ⟨C, hC⟩ := hT.o13
    have : Module.Finite (k0 K k Ω) V := (hC _ 3 _ hcl hA (by norm_num)).1
    set G : Set Ω := {y | ∃ B : Fin 3 → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 3 • S.b₀ ∧
      y = T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3}
    have hle : Submodule.span (k0 K k Ω) G ≤ V.map ev := by
      rw [Submodule.span_le]
      rintro y ⟨B, hB, hs, rfl⟩
      refine ⟨T.ThetaTranslateProduct B, Submodule.subset_span (hsec B hB hs), ?_⟩
      simp [ev, c, div_eq_inv_mul]
    have : FiniteDimensional (k0 K k Ω) (Submodule.span (k0 K k Ω) G) :=
      Submodule.finiteDimensional_of_le hle
    obtain ⟨t, ht⟩ : (Submodule.span (k0 K k Ω) G).FG :=
      (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
    refine ⟨t, ?_⟩
    show Algebra.adjoin (k0 K k Ω) (t : Set Ω) = Algebra.adjoin (k0 K k Ω) G
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      have : y ∈ Submodule.span (k0 K k Ω) G := ht ▸ Submodule.subset_span hy
      exact Algebra.span_le_adjoin _ _ this
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      have : y ∈ Submodule.span (k0 K k Ω) (t : Set Ω) := ht.symm ▸ Submodule.subset_span hy
      exact Algebra.span_le_adjoin _ _ this
  ·
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨B, hB, hs, rfl⟩ := hy
      exact cubicThetaRatio_mem_curvePair_pointField hS0a hS0b hC0 hp hU hT S hS x B hB hs
    | algebraMap c => exact constants_le_curvePair_pointField S x c.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  · intro s hOv
    constructor
    · rintro ⟨-, hne'⟩ r hr
      induction hr using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨B, hB, hs, rfl⟩ := hy
        exact ((cubicThetaProduct_ratios_regular hS0a hS0b hC0 hp hU hT hb B hB hs).1.2 s (S.rep x) hOv
          (pow_ne_zero 3 hne')).1
      | algebraMap c => exact (hOv c c.2).1
      | add a b _ _ ha hb => exact add_mem ha hb
      | mul a b _ _ ha hb => exact mul_mem ha hb
    · intro hall
      refine ⟨hOv, fun h0 => ?_⟩
      obtain ⟨B, hB, hs, hBne⟩ := (hS0a p K k Ω hp hU h T hT _ hcl).2.2.2 3 (3 • S.b₀)
        {T.red s (S.rep x)} (by norm_num) hA
      have hBr : T.ThetaTranslateProduct B (T.red s (S.rep x)) ≠ 0 := hBne _ (by simp)
      have hBX : T.ThetaTranslateProduct B (S.rep x) ≠ 0 := by
        intro hz
        exact hBr ((hS0b p K k Ω hp hU h T hT _ hcl 3 (3 • S.b₀) _ (by norm_num) hA
          (hsec B hB hs)).2.2.1 s (S.rep x) hOv hz)
      have hg2 := (cubicThetaProduct_ratios_regular hS0a hS0b hC0 hp hU hT hb B hB hs).2
      obtain ⟨hw, e⟩ := hg2.2 s (S.rep x) hOv hBr
      have hr := hall _ (theta_quotient_mem_coordinateRing S x B hB hs)
      have hprod : (⟨_, hr⟩ : s.w) * ⟨_, hw⟩ = 1 := by
        apply Subtype.ext
        change T.ThetaTranslateProduct B (S.rep x) / T.ϑ (S.rep x + S.b₀) ^ 3 * (T.ϑ (S.rep x + S.b₀) ^ 3 / T.ThetaTranslateProduct B (S.rep x)) = (1 : Ω)
        have := pow_ne_zero 3 hne
        field_simp
      have := congrArg s.ρ hprod
      rw [map_mul, map_one, e] at this
      simp [h0] at this

end PadicSections.G.Mv
