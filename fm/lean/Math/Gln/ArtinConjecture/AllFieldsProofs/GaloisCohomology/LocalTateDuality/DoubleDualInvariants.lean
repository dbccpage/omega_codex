import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.TateDuality.LocalTateDuality
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.TateDualityFromEuler
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

theorem mem_B1 {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} {c : Γ p → U} :
    c ∈ B1 H ρ ↔ ∃ u, ∀ g ∈ H, c g = ρ g u - u := Iff.rfl

def res (H : Subgroup (Γ p)) : (Γ p → U) →ₗ[Qp p] (H → U) :=
  LinearMap.funLeft (Qp p) U (Subtype.val : H → Γ p)

theorem res_apply (H : Subgroup (Γ p)) (c : Γ p → U) (h : H) : res H c h = c h := rfl

def RestrictedCocycles (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Submodule (Qp p) (H → U) :=
  (Z1 H ρ).map (res H)

def RestrictedCoboundaries (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : Submodule (Qp p) (H → U) :=
  (B1 H ρ).map (res H)

def delta (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) : U →ₗ[Qp p] (H → U) :=
  LinearMap.pi fun h : H => ρ h - 1

theorem delta_apply (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) (u : U) (h : H) :
    delta H ρ u h = ρ h u - u := rfl

theorem range_delta (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) :
    LinearMap.range (delta H ρ) = RestrictedCoboundaries H ρ := by
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun g => ρ g u - u, ⟨u, fun g _ => rfl⟩, rfl⟩
  · rintro ⟨b, ⟨u, hu⟩, rfl⟩
    exact ⟨u, funext fun h => (hu h h.2).symm⟩

theorem ker_delta (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) :
    LinearMap.ker (delta H ρ) = ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ := by
  apply le_antisymm
  · intro x hx
    apply Submodule.subset_span
    intro g hg
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨g, hg⟩
    rw [delta_apply] at this
    exact sub_eq_zero.1 this
  · refine Submodule.span_le.2 fun x hx => ?_
    show delta H ρ x = 0
    funext h
    rw [delta_apply, hx h h.2, sub_self]; rfl

theorem finrank_restrictedCoboundaries_add_invariants [FiniteDimensional (Qp p) U] (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) :
    Module.finrank (Qp p) (RestrictedCoboundaries H ρ) + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) = Module.finrank (Qp p) U := by
  rw [← range_delta, ← ker_delta]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem B1_le {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) : B1 H ρ ≤ Z1 H ρ := by
  rintro c ⟨u, hu⟩
  refine ⟨fun a ha b hb => ?_, fun φ => ?_⟩
  · rw [hu _ (H.mul_mem ha hb), hu a ha, hu b hb, hR.mul a ha b hb, map_sub, Module.End.mul_apply]
    abel
  · exact ((hR.cont φ u).sub continuousOn_const).congr fun g hg => by
      show φ (c g) = φ (ρ g u) - φ u
      rw [hu g hg, map_sub]

theorem RB_le_RZ {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) : RestrictedCoboundaries H ρ ≤ RestrictedCocycles H ρ :=
  Submodule.map_mono (B1_le hR)

def h1Equiv {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} :
    ArtinGalois.TateSenFontaineInputs.H1 H ρ ≃ₗ[Qp p] (RestrictedCocycles H ρ ⧸ (RestrictedCoboundaries H ρ).comap (RestrictedCocycles H ρ).subtype) := by
  let Φ : Z1 H ρ →ₗ[Qp p] (RestrictedCocycles H ρ ⧸ (RestrictedCoboundaries H ρ).comap (RestrictedCocycles H ρ).subtype) :=
    ((RestrictedCoboundaries H ρ).comap (RestrictedCocycles H ρ).subtype).mkQ ∘ₗ (res H).submoduleMap (Z1 H ρ)
  have hs : Function.Surjective Φ :=
    (Submodule.mkQ_surjective _).comp ((res H).submoduleMap_surjective (Z1 H ρ))
  have hk : LinearMap.ker Φ = (B1 H ρ).comap (Z1 H ρ).subtype := by
    ext x
    rw [LinearMap.mem_ker]
    show Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    show res H (x : Γ p → U) ∈ RestrictedCoboundaries H ρ ↔ (x : Γ p → U) ∈ B1 H ρ
    constructor
    · rintro ⟨b, ⟨u, hu⟩, hb⟩
      refine ⟨u, fun g hg => ?_⟩
      have := congrFun hb ⟨g, hg⟩
      rw [res_apply] at this
      rw [← hu g hg]
      exact this.symm
    · intro hx
      exact ⟨x.1, hx, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (Φ.quotKerEquivOfSurjective hs)

theorem finrank_restrictedCocycles_add_invariants [FiniteDimensional (Qp p) U] {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
    (hR : IsRep H ρ) [FiniteDimensional (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ)] :
    FiniteDimensional (Qp p) (RestrictedCocycles H ρ) ∧
      Module.finrank (Qp p) (RestrictedCocycles H ρ) + Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) =
        Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.H1 H ρ) + Module.finrank (Qp p) U := by
  let B' := (RestrictedCoboundaries H ρ).comap (RestrictedCocycles H ρ).subtype
  have eB : B' ≃ₗ[Qp p] RestrictedCoboundaries H ρ := Submodule.comapSubtypeEquivOfLe (RB_le_RZ hR)
  have fRB : FiniteDimensional (Qp p) (RestrictedCoboundaries H ρ) := by
    rw [← range_delta]; infer_instance
  have fB' : FiniteDimensional (Qp p) B' := eB.symm.finiteDimensional
  have fQ : FiniteDimensional (Qp p) (RestrictedCocycles H ρ ⧸ B') := (h1Equiv (H := H) (ρ := ρ)).finiteDimensional
  have fZ : FiniteDimensional (Qp p) (RestrictedCocycles H ρ) := by
    refine Module.finite_def.2 (Submodule.fg_of_fg_map_of_fg_inf_ker B'.mkQ ?_ ?_)
    · rw [Submodule.map_top, Submodule.range_mkQ]; exact Module.finite_def.1 fQ
    · rw [top_inf_eq, Submodule.ker_mkQ]; exact Module.Finite.iff_fg.1 fB'
  refine ⟨fZ, ?_⟩
  have e1 := Submodule.finrank_quotient_add_finrank B'
  rw [← (h1Equiv (H := H) (ρ := ρ)).finrank_eq, eB.finrank_eq] at e1
  have e2 := finrank_restrictedCoboundaries_add_invariants H ρ
  omega

theorem z1_map {V W : Type} [AddCommGroup V] [Module (Qp p) V] [AddCommGroup W] [Module (Qp p) W]
    {H : Subgroup (Γ p)} {r : Γ p → Module.End (Qp p) V} {r' : Γ p → Module.End (Qp p) W} (L : V →ₗ[Qp p] W)
    (hL : ∀ g ∈ H, ∀ v, L (r g v) = r' g (L v)) {c : Γ p → V} (hc : c ∈ Z1 H r) :
    (fun g => L (c g)) ∈ Z1 H r' :=
  ⟨fun a ha b hb => by
    show L (c (a * b)) = L (c a) + r' a (L (c b))
    rw [hc.1 a ha b hb, map_add, hL a ha], fun φ => hc.2 (φ ∘ₗ L)⟩

theorem restrictedCocycles_map_le {V W : Type} [AddCommGroup V] [Module (Qp p) V] [AddCommGroup W] [Module (Qp p) W]
    {H : Subgroup (Γ p)} {r : Γ p → Module.End (Qp p) V} {r' : Γ p → Module.End (Qp p) W} (L : V →ₗ[Qp p] W)
    (hL : ∀ g ∈ H, ∀ v, L (r g v) = r' g (L v)) : (RestrictedCocycles H r).map (LinearMap.compLeft L H) ≤ RestrictedCocycles H r' := by
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨fun g => L (c g), z1_map L hL hc, rfl⟩

theorem finrank_invariants_eq_of_equiv {V W : Type} [AddCommGroup V] [Module (Qp p) V] [AddCommGroup W] [Module (Qp p) W]
    {H : Subgroup (Γ p)} {r : Γ p → Module.End (Qp p) V} {r' : Γ p → Module.End (Qp p) W} (e : V ≃ₗ[Qp p] W)
    (he : ∀ g ∈ H, ∀ v, e (r g v) = r' g (e v)) :
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H r') = Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H r) := by
  have : ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H r' = (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H r).map (e : V →ₗ[Qp p] W) := by
    unfold ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂
    rw [Submodule.map_span]
    congr 1
    ext w
    constructor
    · intro hw
      refine ⟨e.symm w, fun g hg => e.injective ?_, e.apply_symm_apply w⟩
      rw [he g hg, e.apply_symm_apply, hw g hg]
    · rintro ⟨v, hv, rfl⟩ g hg
      show r' g (e v) = e v
      rw [← he g hg, hv g hg]
  rw [this, LinearEquiv.finrank_map_eq]

theorem doubleTateDual_evalEquiv [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (g : Γ p) (u : U) :
    ArtinGalois.TateSenFontaineInputs.tateDualRep (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) g (Module.evalEquiv (Qp p) U u) = Module.evalEquiv (Qp p) U (ρ g u) := by
  refine LinearMap.ext fun ψ => ?_
  show (epsL g : Qp p) * ((epsL g⁻¹ : Qp p) * ψ (ρ g⁻¹⁻¹ u)) = ψ (ρ g u)
  rw [inv_inv, ← mul_assoc, ArtinGaloisProofs.TateDualityInput.eps_inv, one_mul]

theorem finrank_invariants_doubleTateDual [FiniteDimensional (Qp p) U] (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U) :
    Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H (ArtinGalois.TateSenFontaineInputs.tateDualRep (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ))) =
      Module.finrank (Qp p) (ArtinGalois.TateSenFontaineInputs.galoisInvariantsSpan₂ H ρ) :=
  finrank_invariants_eq_of_equiv (Module.evalEquiv (Qp p) U) fun g _ u => (doubleTateDual_evalEquiv ρ g u).symm

end
end
end ArtinGaloisProofs.TateDualityFromEuler
