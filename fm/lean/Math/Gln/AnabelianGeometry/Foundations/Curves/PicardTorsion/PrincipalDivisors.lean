import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.RiemannRochHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalUnderConstantExtension

open B UltralimitFunctionField

section one

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_map {K' F' : Type} [Field K'] [Field F'] [Algebra K' F']
    (hdeg1 : ∀ V : HPlace K F, V.deg = 1) (hdeg : ∀ V : HPlace K' F', V.deg = 1)
    (e : HPlace K F → HPlace K' F') (D : HDiv K F) :
    HDiv.deg (D.mapDomain e) = HDiv.deg D := by
  rw [DivisorDegreeElementary.deg_eq_sum hdeg, DivisorDegreeElementary.deg_eq_sum hdeg1,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem principal_iff_riemannRochSpace_ne_bot_of_deg_one (hdeg : ∀ V : HPlace K F, V.deg = 1) (hunif : ∀ V : HPlace K F, ∃ t, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D) (hprin : Prin K F ≤ DegreeZeroDivisors K F)
    {D : HDiv K F} (hD : HDiv.deg D = 0) : D ∈ Prin K F ↔ LSp D ≠ ⊥ := by
  constructor
  · rintro ⟨h, hh0, hh⟩ hbot
    have hm : h⁻¹ ∈ LSp D := Submodule.subset_span (DivisorDegreeElementary.inRiemannRoch_of_isDivOf hh).2
    rw [hbot, Submodule.mem_bot] at hm
    exact inv_ne_zero hh0 hm
  · intro hne
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨E, hE⟩ := hdiv f hf0
    have h1 : ∀ V, 0 ≤ (D + E) V := DivisorDegreeElementary.add_effective_of_inRiemannRoch (DivisorDegreeElementary.inRiemannRoch_of_mem hf) hE hunif
    have hE0 : HDiv.deg E = 0 := AddMonoidHom.mem_ker.1 (hprin ⟨f, hf0, hE⟩)
    have h2 : (D + E).sum (fun _ n => n) = 0 := by
      rw [← DivisorDegreeElementary.deg_eq_sum hdeg, PicZeroUltraproduct₂.deg_add, hD, hE0, add_zero]
    rw [Finsupp.sum] at h2
    have h3 : D + E = 0 := by
      ext V
      by_contra hV
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => h1 W)).1 h2 V
        (Finsupp.mem_support_iff.2 hV)
      exact hV this
    rw [eq_neg_of_add_eq_zero_left h3]
    exact (Prin K F).neg_mem ⟨f, hf0, hE⟩

end one

section two

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem mapDomain_mem_prin_iff (hM : IsModel k1 KK F1 F) (g : ℤ) (hg : IsGenus k1 F1 g)
    (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x)) (D : HDiv k1 F1)
    (hD : HDiv.deg D = 0) : D.mapDomain e ∈ Prin KK F ↔ D ∈ Prin k1 F1 := by
  have hC2 := finrank_and_genus_eq_of_constant_extension (k1 := k1) (KK := KK) (F1 := F1) (F := F) hM e he
  have hgF : IsGenus KK F g := (hC2.2 g).1 hg
  obtain ⟨a1, -, a3, a4, a5, -⟩ := riemann_roch_input_of_genus g k1 F1 hM.1 hM.2.2.1 hg
  obtain ⟨b1, -, b3, b4, b5, -⟩ := riemann_roch_input_of_genus g KK F hM.2.1 hM.2.2.2.1 hgF
  have hfd := (hg.1 D).1
  obtain ⟨hfd', hr⟩ := hC2.1 D hfd
  rw [principal_iff_riemannRochSpace_ne_bot_of_deg_one b1 b3 b4 b5 (by rw [deg_map a1 b1 e D, hD]), principal_iff_riemannRochSpace_ne_bot_of_deg_one a1 a3 a4 a5 hD, Ne, Ne,
    ← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hr]

end two

end PrincipalUnderConstantExtension
end G
end PadicSections
