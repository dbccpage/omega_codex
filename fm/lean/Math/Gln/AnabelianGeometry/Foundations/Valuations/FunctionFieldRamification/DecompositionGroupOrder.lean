import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.Tower
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.ExtendAutomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B V K

theorem exists_valuationSubring_comap_algebraMap_eq₃ {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (V : ValuationSubring E) :
    ∃ B : ValuationSubring Ω, B.comap (algebraMap E Ω) = V := by
  let R : LocalSubring Ω := LocalSubring.map (algebraMap E Ω) V.toLocalSubring
  obtain ⟨B, hRB⟩ := R.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hRB
  refine ⟨B, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [ValuationSubring.mem_comap] at hx
    by_contra hxV
    have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
    have hinv : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
    have hmem : algebraMap E Ω x⁻¹ ∈ R.toSubring := Subring.mem_map.2 ⟨x⁻¹, hinv, rfl⟩
    let r : R.toSubring := ⟨_, hmem⟩
    have hnu : ¬ IsUnit r := by
      intro hu
      obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨y, hy, hys⟩ := Subring.mem_map.1 s.2
      have h1 : algebraMap E Ω (x⁻¹ * y) = 1 := by
        rw [map_mul, hys]; exact congrArg Subtype.val hs
      have hxy : x⁻¹ * y = 1 := (algebraMap E Ω).injective (by rw [h1, map_one])
      have hyx : y = x := by
        have := congrArg (fun z => x * z) hxy
        simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at this
        exact this
      exact hxV (hyx ▸ hy)
    have hu : IsUnit (Subring.inclusion hle r) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap E Ω x, hx⟩, Subtype.ext ?_⟩
      change algebraMap E Ω x⁻¹ * algebraMap E Ω x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    exact hnu (hloc.map_nonunit r hu)
  · intro x hx
    rw [ValuationSubring.mem_comap]
    exact hle (Subring.mem_map.2 ⟨x, hx, rfl⟩)

section Orbit

variable {k F E Ω : Type} [Field k] [Field F] [Field E] [Field Ω] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem place_push_algEquiv_mul (τ τ' : E ≃ₐ[F] E) (W : HPlace k E) :
    HPlace.push (ConstantPreservingAut₄ (τ * τ')) W =
      HPlace.push (ConstantPreservingAut₄ τ) (HPlace.push (ConstantPreservingAut₄ τ') W) := by
  apply Subtype.ext
  ext x
  change (τ * τ').symm x ∈ W.1 ↔ τ'.symm (τ.symm x) ∈ W.1
  have : (τ * τ').symm x = τ'.symm (τ.symm x) := by
    rw [AlgEquiv.symm_apply_eq, AlgEquiv.mul_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  rw [this]

theorem place_push_algEquiv_one (W : HPlace k E) : HPlace.push (ConstantPreservingAut₄ (1 : E ≃ₐ[F] E)) W = W := by
  apply Subtype.ext
  ext x
  change (1 : E ≃ₐ[F] E).symm x ∈ W.1 ↔ x ∈ W.1
  rfl

variable [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic E Ω] [FiniteDimensional F E] [IsGalois F E]

theorem exists_eq_push_of_isGalois (w : ValuationSubring Ω) (W₀ W : HPlace k E)
    (hW₀ : W₀.1 = w.comap (algebraMap E Ω))
    (hW : W.1.comap (algebraMap F E) = W₀.1.comap (algebraMap F E)) :
    ∃ τ : E ≃ₐ[F] E, W = HPlace.push (ConstantPreservingAut₄ τ) W₀ := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_comap_algebraMap_eq₃ (Ω := Ω) W.1
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F E Ω
  have hc : w.comap (algebraMap F Ω) = B.comap (algebraMap F Ω) := by
    rw [IsScalarTower.algebraMap_eq F E Ω, ← ValuationSubring.comap_comap,
      ← ValuationSubring.comap_comap, hB, ← hW₀, hW]
  obtain ⟨σ, hσ⟩ := exists_algEquiv_conj_valuationSubring_of_comap_eq w B hc
  refine ⟨σ.restrictNormal E, Subtype.ext ?_⟩
  ext x
  change x ∈ W.1 ↔ (σ.restrictNormal E).symm x ∈ W₀.1
  have h1 : x ∈ W.1 ↔ algebraMap E Ω x ∈ B := by
    rw [← hB, ValuationSubring.mem_comap]
  rw [h1, hW₀, ValuationSubring.mem_comap, ← hσ, ← AlgEquiv.restrictNormal_commutes,
    AlgEquiv.apply_symm_apply]

open Classical in
theorem ramificationIndex_eq_card_place_stabilizer (hFund : FundamentalIdentityRamification) [IsAlgClosed k] (hF : IsFunField k F)
    (w : ValuationSubring Ω) (W₀ : HPlace k E) (hW₀ : W₀.1 = w.comap (algebraMap E Ω))
    (P : HPlace k F) (hP : PlaceLiesOver₅ W₀ P) :
    ∃ e, LiesOverWithRamificationIndex W₀ P e ∧ 0 < e ∧
      e = (Finset.univ.filter (fun τ : E ≃ₐ[F] E => HPlace.push (ConstantPreservingAut₄ τ) W₀ = W₀)).card := by
  classical
  obtain ⟨hE, hfund⟩ := hFund k F E hF inferInstance inferInstance
  obtain ⟨S, e, hS, he, hsum⟩ := hfund P
  have hUE : ∀ W : HPlace k E, ∃ t, IsUnif W t := (PadicSections.V.CBaseT_base k E hE).2.1
  have hUF : ∀ V : HPlace k F, ∃ t, IsUnif V t := (PadicSections.V.CBaseT_base k F hF).2.1
  have hW₀S : W₀ ∈ S := (hS W₀).2 hP
  have he₀ := he W₀ hW₀S
  have horb : ∀ W ∈ S, ∃ τ : E ≃ₐ[F] E, W = HPlace.push (ConstantPreservingAut₄ τ) W₀ := by
    intro W hWS
    have hWo : PlaceLiesOver₅ W P := (hS W).1 hWS
    exact exists_eq_push_of_isGalois w W₀ W hW₀ (by unfold PlaceLiesOver₅ at hWo hP; rw [hWo, hP])
  have hconst : ∀ W ∈ S, e W = e W₀ := by
    intro W hWS
    obtain ⟨τ, hτ⟩ := horb W hWS
    have h2 := push_ram τ he₀.2
    rw [← hτ] at h2
    exact place_ramificationIndex_unique (he W hWS).2 h2 (hUF P) (hUE W)
  let φ : (E ≃ₐ[F] E) → HPlace k E := fun τ => HPlace.push (ConstantPreservingAut₄ τ) W₀
  set Dset := Finset.univ.filter (fun τ : E ≃ₐ[F] E => φ τ = W₀) with hDset
  have hφS : ∀ τ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)), φ τ ∈ S :=
    fun τ _ => (hS _).2 (push_place_over τ hP)
  have hcard := Finset.card_eq_sum_card_fiberwise hφS
  have exists_place_above₆ : ∀ W ∈ S, (Finset.univ.filter (fun τ => φ τ = W)).card = Dset.card := by
    intro W hWS
    obtain ⟨τ₀, rfl⟩ := horb W hWS
    symm
    refine Finset.card_bij' (fun δ _ => τ₀ * δ) (fun δ _ => τ₀⁻¹ * δ) ?_ ?_ ?_ ?_
    · intro δ hδ
      rw [Finset.mem_filter] at hδ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change HPlace.push (ConstantPreservingAut₄ (τ₀ * δ)) W₀ = _
      rw [place_push_algEquiv_mul]
      exact congrArg _ hδ.2
    · intro δ hδ
      rw [Finset.mem_filter] at hδ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change HPlace.push (ConstantPreservingAut₄ (τ₀⁻¹ * δ)) W₀ = W₀
      rw [place_push_algEquiv_mul]
      change HPlace.push (ConstantPreservingAut₄ τ₀⁻¹) (φ δ) = W₀
      rw [hδ.2, ← place_push_algEquiv_mul, inv_mul_cancel, place_push_algEquiv_one]
    · intro δ _; simp
    · intro δ _; simp
  have hS1 : S.card * Dset.card = Module.finrank F E := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Finset.card_univ, hcard, Finset.sum_congr rfl exists_place_above₆,
      Finset.sum_const, smul_eq_mul]
  have hS2 : S.card * e W₀ = Module.finrank F E := by
    rw [← hsum, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hSpos : 0 < S.card := Finset.card_pos.2 ⟨W₀, hW₀S⟩
  refine ⟨e W₀, he₀.2, he₀.1, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left hSpos (hS2.trans hS1.symm)

end Orbit

end G
end PadicSections
