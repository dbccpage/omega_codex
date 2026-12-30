import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ConjugateEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceFromResidueEmbedding
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.AutomorphismExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.SeparatingElement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial Cardinal

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem valuation_lt_one_iff_inv_notMem₁₁ (O : ValuationSubring F) {x : F} (hx : x ≠ 0) :
    O.valuation x < 1 ↔ x⁻¹ ∉ O := by
  constructor
  · intro h h'; exact not_valuation_lt_one_of_inv_mem O hx h' h
  · intro h
    rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx))).1 h

theorem mem_galoisActPlace_iff (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) (x : F) :
    x ∈ (galoisActPlace σ hσ V).1 ↔ σ.symm x ∈ V.1 := Iff.rfl

theorem valuation_galoisActPlace_lt_one_iff (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F) (x : F) :
    (galoisActPlace σ hσ V).1.valuation x < 1 ↔ V.1.valuation (σ.symm x) < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : σ.symm x ≠ 0 := by simpa using hx
  rw [valuation_lt_one_iff_inv_notMem₁₁ _ hx, valuation_lt_one_iff_inv_notMem₁₁ _ hx', mem_galoisActPlace_iff, map_inv₀]

theorem off_galoisActPlace (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (V : HPlace KK F)
    (hV : Off (F1 := F1) V) : Off (F1 := F1) (galoisActPlace σ hσ V) := by
  intro a
  rw [mem_galoisActPlace_iff, AlgEquiv.commutes]
  exact hV a

end

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial Cardinal

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem symm_algebraMap_eq_algebraMap_symm₃ (σ : F ≃ₐ[F1] F) (τ : KK ≃+* KK)
    (hσ : ∀ c : KK, σ (algebraMap KK F c) = algebraMap KK F (τ c)) (c : KK) :
    σ.symm (algebraMap KK F c) = algebraMap KK F (τ.symm c) := by
  apply σ.injective
  rw [AlgEquiv.apply_symm_apply, hσ, RingEquiv.apply_symm_apply]

theorem exists_galoisActPlace_eq_of_off (hM : IsModel k1 KK F1 F) (hc : Countable k1) (hu : Uncountable KK)
    (V W : HPlace KK F) (hV : Off (F1 := F1) V) (hW : Off (F1 := F1) W) :
    ∃ σ, ∃ hσ : σ ∈ GG KK F1 F, galoisActPlace σ hσ V = W := by
  obtain ⟨hk1, hKK, hF1, hF, htop, t0, ht0⟩ := hM
  obtain ⟨t, -, hsep⟩ := exists_separating_transcendental₄ hk1 hF1
  have := hKK
  set ιV := OffPlaceResidueEmbedding (k1 := k1) hKK hF V hV
  set ιW := OffPlaceResidueEmbedding (k1 := k1) hKK hF W hW
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_comp_eq_of_countable (ιV : F1 →+* KK) (ιW : F1 →+* KK) (RingHom.injective _)
    (RingHom.injective _) (cardinal_le_aleph0_of_isFunField hF1) (Cardinal.aleph0_lt_mk_iff.2 hu)
  have hτ' : ∀ a, τ (ιV a) = ιW a := hτ
  have hτk : ∀ r : k1, τ (algebraMap k1 KK r) = algebraMap k1 KK r := by
    intro r
    have := hτ' (algebraMap k1 F1 r)
    rwa [ιV.commutes, ιW.commutes] at this
  obtain ⟨σ, hσGG, hσ⟩ := exists_algEquiv_mem_gg_extending ⟨hk1, hKK, hF1, hF, htop, t0, ht0⟩ τ hτk
  refine ⟨σ, hσGG, ?_⟩
  refine place_eq_of_residueEmbedding_eq hKK hF htop (galoisActPlace σ hσGG V) W (off_galoisActPlace σ hσGG V hV) hW ιW ?_
    (offPlaceResidueEmbedding_spec hKK hF W hW) t hsep
  intro a
  rw [valuation_galoisActPlace_lt_one_iff, map_sub, symm_algebraMap_eq_algebraMap_symm₃ σ τ hσ, AlgEquiv.commutes]
  have : τ.symm (ιW a) = ιV a := by rw [← hτ' a, RingEquiv.symm_apply_apply]
  rw [this]
  exact offPlaceResidueEmbedding_spec hKK hF V hV a

end

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial Cardinal

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem infinite_setOf_off (hM : IsModel k1 KK F1 F) (hc : Countable k1) (hu : Uncountable KK) :
    {V : HPlace KK F | Off (F1 := F1) V}.Infinite ∨ {V : HPlace KK F | Off (F1 := F1) V} = ∅ := by
  by_cases he : {V : HPlace KK F | Off (F1 := F1) V} = ∅
  · exact Or.inr he
  left
  obtain ⟨V, hV⟩ := Set.nonempty_iff_ne_empty.2 he
  obtain ⟨hk1, hKK, hF1, hF, htop, t0, ht0⟩ := hM
  have := hKK
  have := hk1
  obtain ⟨t, htr, -⟩ := exists_separating_transcendental₄ hk1 hF1
  set ι := OffPlaceResidueEmbedding (k1 := k1) hKK hF V hV
  have hct : Transcendental k1 (ι t) := by
    intro halg
    apply htr
    obtain ⟨p, hp0, hp⟩ := halg
    refine ⟨p, hp0, ι.toRingHom.injective ?_⟩
    rw [map_zero, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← aeval_algHom_apply]
    exact hp
  have hca : ∀ a : k1, Transcendental k1 (ι t + algebraMap k1 KK a) := by
    intro a halg
    apply hct
    have := halg.sub (isAlgebraic_algebraMap (R := k1) (A := KK) a)
    simpa using this
  have hR : #(k1[X]) ≤ ℵ₀ :=
    (Polynomial.cardinalMk_le_max).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have key : ∀ a : k1, ∃ P : HPlace KK F, Off (F1 := F1) P ∧
      P.1.valuation (algebraMap KK F (ι t + algebraMap k1 KK a) - algebraMap F1 F t) < 1 := by
    intro a
    obtain ⟨τ, hτ⟩ := exists_ringEquiv_comp_eq_of_countable (aeval (ι t)).toRingHom (aeval (ι t + algebraMap k1 KK a)).toRingHom
      (transcendental_iff_injective.1 hct) (transcendental_iff_injective.1 (hca a)) hR
      (Cardinal.aleph0_lt_mk_iff.2 hu)
    have hτk : ∀ r : k1, τ (algebraMap k1 KK r) = algebraMap k1 KK r := by
      intro r
      have := hτ (C r)
      simpa using this
    have hτc : τ (ι t) = ι t + algebraMap k1 KK a := by
      have := hτ X
      simpa using this
    obtain ⟨σ, hσGG, hσ⟩ := exists_algEquiv_mem_gg_extending ⟨hk1, hKK, hF1, hF, htop, t0, ht0⟩ τ hτk
    refine ⟨galoisActPlace σ hσGG V, off_galoisActPlace σ hσGG V hV, ?_⟩
    rw [valuation_galoisActPlace_lt_one_iff, map_sub, symm_algebraMap_eq_algebraMap_symm₃ σ τ hσ, AlgEquiv.commutes, ← hτc,
      RingEquiv.symm_apply_apply]
    exact offPlaceResidueEmbedding_spec hKK hF V hV t
  choose P hP using key
  refine Set.infinite_of_injective_forall_mem (f := P) (fun a b hab => ?_) (fun a => (hP a).1)
  have h1 := (hP a).2
  have h2 := (hP b).2
  rw [hab] at h1
  have h3 : (P b).1.valuation (algebraMap KK F (algebraMap k1 KK (a - b))) < 1 := by
    have : algebraMap KK F (algebraMap k1 KK (a - b)) =
        (algebraMap KK F (ι t + algebraMap k1 KK a) - algebraMap F1 F t) -
          (algebraMap KK F (ι t + algebraMap k1 KK b) - algebraMap F1 F t) := by
      simp only [map_sub, map_add]; ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have h4 := eq_zero_of_valuation_const_lt_one₂ (P b) h3
  rw [map_eq_zero_iff _ (algebraMap k1 KK).injective, sub_eq_zero] at h4
  exact h4

theorem transitive_on_places_off_rational_points : C3 k1 KK F1 F := fun hM hc hu =>
  ⟨fun V W hV hW => exists_galoisActPlace_eq_of_off hM hc hu V W hV hW, infinite_setOf_off hM hc hu⟩

end

end UltralimitFunctionField
end G
end PadicSections
