import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalTateDuality.CocycleExtension
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.TateDualityFromEuler
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

theorem inv_ext_le [FiniteDimensional (Qp p) U] {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
    {c : Γ p → U} (hn : c ∉ B1 H ρ) :
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ext ρ c)) ≤ Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) := by
  have hle : ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ext ρ c) ≤ (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ).map (LinearMap.inl (Qp p) U (Qp p)) := by
    refine Submodule.span_le.2 fun v hv => ?_
    obtain ⟨u, x⟩ := v
    have e : ∀ g ∈ H, ρ g u + x • c g = u := fun g hg => congrArg Prod.fst (hv g hg)
    by_cases hx : x = 0
    · subst hx
      refine ⟨u, Submodule.subset_span fun g hg => ?_, rfl⟩
      simpa using e g hg
    · exact absurd ⟨-x⁻¹ • u, fun g hg => by
        have h1 := e g hg
        rw [map_smul]
        have h2 : c g = x⁻¹ • (u - ρ g u) := by
          rw [← eq_sub_of_add_eq' h1, smul_smul, inv_mul_cancel₀ hx, one_smul]
        rw [h2, smul_sub, neg_smul, neg_smul]; abel⟩ hn
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem inl_equiv (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) (g : Γ p)
    (ψ : Module.Dual (Qp p) (U × Qp p)) :
    (LinearMap.inl (Qp p) U (Qp p)).dualMap (ArtinGalois.TateSenFontaineInputs.tateDualRep (ext ρ c) g ψ) =
      ArtinGalois.TateSenFontaineInputs.tateDualRep ρ g ((LinearMap.inl (Qp p) U (Qp p)).dualMap ψ) := by
  refine LinearMap.ext fun u => ?_
  show (epsL g : Qp p) * ψ (ext ρ c g⁻¹ (u, 0)) = (epsL g : Qp p) * ψ (ρ g⁻¹ u, 0)
  rw [ext_apply, zero_smul, add_zero]

theorem snd_equiv (ρ : Γ p → Module.End (Qp p) U) (c : Γ p → U) (g : Γ p) (t : Module.Dual (Qp p) (Qp p)) :
    (LinearMap.snd (Qp p) U (Qp p)).dualMap (ArtinGalois.TateSenFontaineInputs.tateDualRep (fun _ : Γ p => (1 : Module.End (Qp p) (Qp p))) g t) =
      ArtinGalois.TateSenFontaineInputs.tateDualRep (ext ρ c) g ((LinearMap.snd (Qp p) U (Qp p)).dualMap t) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, x⟩ := v
  rfl

theorem isRep_one (H : Subgroup (Γ p)) : IsRep H (fun _ : Γ p => (1 : Module.End (Qp p) (Qp p))) where
  one := rfl
  mul _ _ _ _ := (mul_one _).symm
  cont _ _ := continuousOn_const

theorem finrank_invariants_trivial (H : Subgroup (Γ p)) :
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (fun _ : Γ p => (1 : Module.End (Qp p) (Qp p)))) = 1 := by
  have : ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (fun _ : Γ p => (1 : Module.End (Qp p) (Qp p))) = ⊤ :=
    eq_top_iff.2 fun x _ => Submodule.subset_span fun _ _ => rfl
  rw [this, finrank_top, Module.finrank_self]

theorem lift [FiniteDimensional (Qp p) U] {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) {c : Γ p → U}
    (hc : c ∈ Z1 H ρ) (cupProductCompat : ∀ c' ∈ Z1 H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ), ArtinGalois.TateSenFontaineInputs.IsContinuousTwoCoboundary₂ H (ArtinGalois.TateSenFontaineInputs.cup ρ c c')) :
    RestrictedCocycles H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) ≤ (RestrictedCocycles H (ArtinGalois.TateSenFontaineInputs.tateDualRep (ext ρ c))).map
      (LinearMap.compLeft (LinearMap.inl (Qp p) U (Qp p)).dualMap H) := by
  rintro _ ⟨c', hc', rfl⟩
  obtain ⟨w, hw, hwe⟩ := cupProductCompat c' hc'
  let C : Γ p → Module.Dual (Qp p) (U × Qp p) := fun g =>
    c' g ∘ₗ LinearMap.fst (Qp p) U (Qp p) + w g • LinearMap.snd (Qp p) U (Qp p)
  have hC : ∀ g u x, C g (u, x) = c' g u + w g * x := fun _ _ _ => rfl
  refine ⟨res H C, ⟨C, ⟨fun a ha b hb => ?_, fun Φ => ?_⟩, rfl⟩, ?_⟩
  · refine LinearMap.ext fun v => ?_
    obtain ⟨u, x⟩ := v
    show C (a * b) (u, x) = C a (u, x) + (epsL a : Qp p) * C b (ext ρ c a⁻¹ (u, x))
    rw [ext_apply, hC, hC, hC, c_inv hR hc ha, map_add, map_smul, map_neg, smul_eq_mul]
    have key : c' (a * b) u = c' a u + (epsL a : Qp p) * c' b (ρ a⁻¹ u) := by
      rw [hc'.1 a ha b hb]; rfl
    have hw' : (epsL a : Qp p) * c' b (ρ a⁻¹ (c a)) = (epsL a : Qp p) * w b - w (a * b) + w a := hwe a ha b hb
    rw [key]
    linear_combination x * hw'
  · obtain ⟨v, rfl⟩ := (Module.evalEquiv (Qp p) (U × Qp p)).surjective Φ
    obtain ⟨u, x⟩ := v
    exact ((hc'.2 (Module.Dual.eval (Qp p) U u)).add (hw.mul continuousOn_const)).congr fun g _ => hC g u x
  · funext h
    refine LinearMap.ext fun u => ?_
    show C h (u, 0) = c' h u
    rw [hC, mul_zero, add_zero]

end
end
end ArtinGaloisProofs.TateDualityFromEuler
