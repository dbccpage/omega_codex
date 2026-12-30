import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.SeparableGenerator
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem eq_zero_of_valuation_const_lt_one₂ (V : HPlace KK F) {e : KK} (he : V.1.valuation (algebraMap KK F e) < 1) :
    e = 0 := by
  by_contra h
  exact not_valuation_lt_one_of_inv_mem V.1 ((_root_.map_ne_zero _).2 h) (by rw [← map_inv₀]; exact V.2.1 _) he

theorem offPlaceResidue_dec (V : HPlace KK F) (hV : Off (F1 := F1) V) (ι : F1 →ₐ[k1] KK)
    (hιV : ∀ a, V.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1) (t : F1)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k1 ({t} : Set F1)) F1) {b : F}
    (hb : b ∈ ConstantCompositumSubring KK F1 F) :
    ∃ e : KK, MemMulLocalizationUnder V.1 (ConstantCompositumSubring KK F1 F) (algebraMap F1 F t - algebraMap KK F (ι t))
      (b - algebraMap KK F e) := by
  have hb' : b ∈ Algebra.adjoin KK (Set.range (algebraMap F1 F)) := hb
  clear hb
  induction hb' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨ι a, sub_residueEmbedding_memMulLocalizationUnder V hV ι hιV t hsep a⟩
  | algebraMap r => exact ⟨r, by rw [sub_self]; exact memMulLocalizationUnder_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hy
    refine ⟨e + e', ?_⟩
    have := memMulLocalizationUnder_add he he'
    rw [map_add]; convert this using 1; ring
  | mul x y _ hym hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hy
    refine ⟨e * e', ?_⟩
    have := memMulLocalizationUnder_add (memMulLocalizationUnder_mul_left hym he) (memMulLocalizationUnder_mul_left (const_mem_constantCompositumSubring (F1 := F1) e) he')
    rw [map_mul]; convert this using 1; ring

theorem offPlace_eq_of_residueEmbedding_eq (V W : HPlace KK F) (hV : Off (F1 := F1) V) (hW : Off (F1 := F1) W)
    (ι : F1 →ₐ[k1] KK)
    (hιV : ∀ a, V.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1)
    (hιW : ∀ a, W.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1) {b : F}
    (hb : b ∈ ConstantCompositumSubring KK F1 F) :
    ∃ e : KK, V.1.valuation (b - algebraMap KK F e) < 1 ∧
      W.1.valuation (b - algebraMap KK F e) < 1 := by
  have hb' : b ∈ Algebra.adjoin KK (Set.range (algebraMap F1 F)) := hb
  clear hb
  induction hb' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨ι a, ?_, ?_⟩
    · rw [← Valuation.map_neg, neg_sub]; exact hιV a
    · rw [← Valuation.map_neg, neg_sub]; exact hιW a
  | algebraMap r => exact ⟨r, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he1, he2⟩ := hx
    obtain ⟨e', he1', he2'⟩ := hy
    refine ⟨e + e', ?_, ?_⟩
    · have : x + y - algebraMap KK F (e + e') =
          (x - algebraMap KK F e) + (y - algebraMap KK F e') := by rw [map_add]; ring
      rw [this]; exact valuation_add_lt_one _ he1 he1'
    · have : x + y - algebraMap KK F (e + e') =
          (x - algebraMap KK F e) + (y - algebraMap KK F e') := by rw [map_add]; ring
      rw [this]; exact valuation_add_lt_one _ he2 he2'
  | mul x y _ hym hx hy =>
    obtain ⟨e, he1, he2⟩ := hx
    obtain ⟨e', he1', he2'⟩ := hy
    have h : x * y - algebraMap KK F (e * e') =
        y * (x - algebraMap KK F e) + algebraMap KK F e * (y - algebraMap KK F e') := by
      rw [map_mul]; ring
    refine ⟨e * e', ?_, ?_⟩
    · rw [h]
      exact valuation_add_lt_one _ (valuation_mul_lt_one_of_mem₁₀ _ (offPlace_bv V hV hym) he1)
        (valuation_mul_lt_one_of_mem₁₀ _ (V.2.1 e) he1')
    · rw [h]
      exact valuation_add_lt_one _ (valuation_mul_lt_one_of_mem₁₀ _ (offPlace_bv W hW hym) he2)
        (valuation_mul_lt_one_of_mem₁₀ _ (W.2.1 e) he2')

end

end UltralimitFunctionField
end G
end PadicSections

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B Polynomial

section
variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem exists_mul_eq_mem_constantCompositumSubring (htop : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤)
    (f : F) : ∃ a ∈ ConstantCompositumSubring KK F1 F, ∃ s ∈ ConstantCompositumSubring KK F1 F, s ≠ 0 ∧ f * s = a := by
  have hf : f ∈ IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) := by
    rw [htop]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  by_cases hs0 : s = 0
  · exact ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, by field_simp⟩

theorem place_le_of_residueEmbedding_eq (hK : IsAlgClosed KK) (hF : IsFunField KK F)
    (htop : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤)
    (V W : HPlace KK F) (hV : Off (F1 := F1) V) (hW : Off (F1 := F1) W) (ι : F1 →ₐ[k1] KK)
    (hιV : ∀ a, V.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1)
    (hιW : ∀ a, W.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1) (t : F1)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k1 ({t} : Set F1)) F1) :
    ∀ f ∈ V.1, f ∈ W.1 := by
  haveI := hK
  set Bs := ConstantCompositumSubring KK F1 F
  set u := algebraMap F1 F t - algebraMap KK F (ι t) with hud
  have hu : u ∈ Bs := Bs.sub_mem (algebraMap_mem_constantCompositumSubring t) (const_mem_constantCompositumSubring _)
  have hu1 : V.1.valuation u < 1 := by rw [hud, ← Valuation.map_neg, neg_sub]; exact hιV t
  have hprin : ∀ b ∈ Bs, V.1.valuation b < 1 →
      ∃ s ∈ Bs, ¬ V.1.valuation s < 1 ∧ ∃ a ∈ Bs, s * b = u * a := by
    intro b hb hbv
    obtain ⟨e, he⟩ := offPlaceResidue_dec V hV ι hιV t hsep hb
    have h1 := valuation_lt_one_of_memMulLocalizationUnder (fun x hx => offPlace_bv V hV hx) hu1 he
    have he0 : e = 0 := eq_zero_of_valuation_const_lt_one₂ V (by
      have : algebraMap KK F e = b - (b - algebraMap KK F e) := by ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hbv h1))
    rw [he0, map_zero, sub_zero] at he
    exact he
  have hVW : ∀ b ∈ Bs, W.1.valuation b < 1 → V.1.valuation b < 1 := by
    intro b hb hbw
    obtain ⟨e, h1, h2⟩ := offPlace_eq_of_residueEmbedding_eq V W hV hW ι hιV hιW hb
    have he0 : e = 0 := eq_zero_of_valuation_const_lt_one₂ W (by
      have : algebraMap KK F e = b - (b - algebraMap KK F e) := by ring
      rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hbw h2))
    rw [he0, map_zero, sub_zero] at h1; exact h1
  obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base KK F hF).2.1 V
  exact valuationSubring_subset_of_discrete (B := Bs) (fun b hb => offPlace_bv V hV hb) (fun b hb => offPlace_bv W hW hb)
    hVW (exists_mul_eq_mem_constantCompositumSubring htop) hu hu1 hprin hπ.1 (Voc_unif_ne_zero V hπ) (fun f hf => by
      obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base KK F hF).2.2.1 f hf
      exact ⟨D V, hD V π hπ⟩)

theorem place_eq_of_residueEmbedding_eq (hK : IsAlgClosed KK) (hF : IsFunField KK F)
    (htop : IntermediateField.adjoin KK (Set.range (algebraMap F1 F)) = ⊤)
    (V W : HPlace KK F) (hV : Off (F1 := F1) V) (hW : Off (F1 := F1) W) (ι : F1 →ₐ[k1] KK)
    (hιV : ∀ a, V.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1)
    (hιW : ∀ a, W.1.valuation (algebraMap KK F (ι a) - algebraMap F1 F a) < 1) (t : F1)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k1 ({t} : Set F1)) F1) : V = W :=
  Subtype.ext (SetLike.ext fun f =>
    ⟨place_le_of_residueEmbedding_eq hK hF htop V W hV hW ι hιV hιW t hsep f,
      place_le_of_residueEmbedding_eq hK hF htop W V hW hV ι hιW hιV t hsep f⟩)

end

end UltralimitFunctionField
end G
end PadicSections
