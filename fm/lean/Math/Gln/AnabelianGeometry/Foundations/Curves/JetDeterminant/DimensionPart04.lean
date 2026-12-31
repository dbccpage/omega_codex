import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetDeterminant.DimensionPart03

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem VDetDim_ex [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hF : IsFunField k F)
    (C : KaehlerDifferential k F →+ KaehlerDifferential k F) (hC : IsCartier p C) (E : HDiv k F)
    (hE : 1 ≤ E.deg) (ι : Type) [Fintype ι] (hι : (Fintype.card ι : ℤ) ≤ (p - 1 : ℤ) * E.deg) :
    ∃ ω : ι → KaehlerDifferential k F, LinearIndependent k ω ∧
      ∀ r, FormIn ((p : ℤ) • E) (ω r) ∧ C (ω r) = 0 := by
  obtain ⟨V, t, ht⟩ := PadicSections.Y.L0In_OCaInPlace p k F hp hF
  have hS := formsSpannedByDUniformizer_univ_zero p k F hp hF V t ht
  have hdt := dUniformizerNeZero_univ_zero p k F hp hF V t ht
  have ht0 : t ≠ 0 := by
    intro h0
    exact Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k F hF).1
  have hRR := PadicSections.V.riemannRochForFormsAlgClosed_holds k F (g : ℤ) inferInstance hF hg
  obtain ⟨hU1, hU2⟩ := hRR ((p : ℤ) • E)
  obtain ⟨hW1, hW2⟩ := hRR E
  have hl : Module.finrank k (LSp (-E)) = 0 := by
    have : (-E).deg < 0 := by
      have : (-E).deg = - E.deg := (degHom k F).map_neg E
      omega
    rw [riemannRochSpace_eq_bot_of_deg_neg hF this]
    exact finrank_bot k F
  have hdeg : ((p : ℤ) • E).deg = p * E.deg := by
    have := map_zsmul (degHom k F) (p : ℤ) E
    rw [smul_eq_mul] at this
    exact this
  set Ψ := (VDetDim_Psi hp C hC t hS hdt).domRestrict (BoundedPoleForms k F ((p : ℤ) • E))
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrl := VDetDim_range_le hp hF C hC t hS hdt E
  have hker : (Fintype.card ι) ≤ Module.finrank k (LinearMap.ker Ψ) := by
    have h1 : (Module.finrank k (LinearMap.ker Ψ) : ℤ) ≥ (p - 1 : ℤ) * E.deg := by
      have hlp : (0 : ℤ) ≤ Module.finrank k (LSp (-((p : ℤ) • E))) := Nat.cast_nonneg _
      have : (Module.finrank k (LinearMap.range Ψ) : ℤ) ≤ Module.finrank k (BoundedPoleForms k F E) := by
        exact_mod_cast hrl
      have hrn' : (Module.finrank k (LinearMap.range Ψ) : ℤ) + Module.finrank k (LinearMap.ker Ψ) =
          Module.finrank k (BoundedPoleForms k F ((p : ℤ) • E)) := by exact_mod_cast hrn
      rw [hl] at hW2
      push_cast at hW2
      nlinarith
    exact_mod_cast hι.trans h1
  set bK := Module.finBasis k (LinearMap.ker Ψ)
  let e : ι ↪ Fin (Module.finrank k (LinearMap.ker Ψ)) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hker)
  refine ⟨fun r => ((bK (e r) : BoundedPoleForms k F ((p : ℤ) • E)) : KaehlerDifferential k F), ?_, ?_⟩
  · have h1 := bK.linearIndependent.comp e e.injective
    have h2 := h1.map' (LinearMap.ker Ψ).subtype (Submodule.ker_subtype _)
    exact h2.map' (BoundedPoleForms k F ((p : ℤ) • E)).subtype (Submodule.ker_subtype _)
  · intro r
    have hmem := (bK (e r) : BoundedPoleForms k F ((p : ℤ) • E)).2
    refine ⟨(VDetBase_formInSpan p k F hp hF _ _).1 hmem, ?_⟩
    have hz : Ψ (bK (e r)) = 0 := (bK (e r)).2
    exact VDetDim_Psi_eq_zero hp C hC t ht0 hS hdt _ hz

end G
end PadicSections
