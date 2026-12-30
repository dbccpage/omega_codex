import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesFiniteLayer

noncomputable section
namespace PadicSections
namespace G
namespace LayerReductionUnique

open PadicSections.B PadicSections.V LayerPlaceReduction

def Good {κ Fb Tb : Type} [Field κ] [Field Fb] [Algebra κ Fb] [Field Tb] [Algebra Fb Tb]
    (V : ValuationSubring Tb) : Prop :=
  V ≠ ⊤ ∧ ∀ c : κ, algebraMap Fb Tb (algebraMap κ Fb c) ∈ V

theorem layer {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (M : IntermediateField F A) [FiniteDimensional F M] [IsGalois F M]
    (hdeg : ∃ a : ℕ, Module.finrank F M = l ^ a) (hunr : twUnramOff E F A S0 M)
    (hle : M ≤ twT E F A l S0) :
    (∀ W : ValuationSubring (twT E F A l S0), W ≠ ⊤ →
      (∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) →
      (∃ V, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V ∧ ra B r M hle W V) ∧
      (∀ V₁ V₂ : ValuationSubring Tb, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V₁ →
        Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V₂ → ra B r M hle W V₁ →
        ra B r M hle W V₂ → ∀ f : B, ((f : twT E F A l S0) : A) ∈ M → (r f ∈ V₁ ↔ r f ∈ V₂)) ∧
      (∀ V : ValuationSubring Tb, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V →
        ra B r M hle W V → ∀ (P : HPlace E F), P.1 = W.comap (algebraMap F _) →
        ∀ Q : HPlace (IsLocalRing.ResidueField O) Fb, Q.1 = V.comap (algebraMap Fb Tb) →
        R.Gr.RedAt P Q)) ∧
    (∀ W₁ W₂ : ValuationSubring (twT E F A l S0), W₁ ≠ ⊤ → W₂ ≠ ⊤ →
      (∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W₁) →
      (∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W₂) →
      twOverSet E F S0 _ W₁ → twOverSet E F S0 _ W₂ →
      ∀ V : ValuationSubring Tb, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V →
      ra B r M hle W₁ V → ra B r M hle W₂ V →
      W₁.comap (IntermediateField.inclusion hle).toRingHom =
        W₂.comap (IntermediateField.inclusion hle).toRingHom) := by
  let : Algebra M (twT E F A l S0) := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower F M (twT E F A l S0) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Fb', _, _, _, _, R', hA', ψ, hψ, hψF, hres⟩ :=
    pack hE hl hl0 R B hBc r hrk hrF M hdeg hunr (fun _ => rfl)
  let : Algebra Fb' Tb := ψ.toAlgebra
  have : IsScalarTower Fb Fb' Tb := IsScalarTower.of_algebraMap_eq fun c => (hψF c).symm
  have : Algebra.IsAlgebraic Fb Tb := halgT
  have : Algebra.IsAlgebraic Fb' Tb := Algebra.IsAlgebraic.tower_top (K := Fb) Fb'
  have hinc : algebraMap M (twT E F A l S0) = (IntermediateField.inclusion hle).toRingHom := rfl
  have hpbk : ∀ (V : ValuationSubring Tb), Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V →
      ∀ c : IsLocalRing.ResidueField O, algebraMap _ Fb' c ∈ V.comap ψ := by
    intro V hV c
    show ψ _ ∈ V
    rw [IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) Fb Fb', hψF]
    exact hV.2 c
  let pb : ∀ V : ValuationSubring Tb, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V →
      HPlace (IsLocalRing.ResidueField O) Fb' := fun V hV =>
    ⟨V.comap ψ, hpbk V hV, valuationSubring_comap_ne_top_of_isAlgebraic inferInstance V hV.1⟩
  have halgM : Algebra.IsAlgebraic M (twT E F A l S0) := by
    have : Algebra.IsAlgebraic F (twT E F A l S0) :=
      (isGalois_proLTower E F A l S0).to_normal.toIsAlgebraic
    exact Algebra.IsAlgebraic.tower_top (K := F) M
  let pM : ∀ W : ValuationSubring (twT E F A l S0), W ≠ ⊤ →
      (∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) → HPlace E M := fun W hW hc =>
    ⟨W.comap (algebraMap M (twT E F A l S0)), fun c => by
      show algebraMap M (twT E F A l S0) (algebraMap E M c) ∈ W
      rw [IsScalarTower.algebraMap_apply E F M, ← IsScalarTower.algebraMap_apply F M]
      exact hc c, valuationSubring_comap_ne_top_of_isAlgebraic halgM W hW⟩

  have hEc : IsAlgClosed E := hE.1
  have hdeg1 : ∀ P : HPlace E M, P.deg = 1 := fun P => (CBaseT_base E M R'.Gr.fun_F).2.2.2.2.2.1 P
  have hiff : ∀ (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
      (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) (V : ValuationSubring Tb)
      (hV : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V),
      R'.Gr.RedAt (pM W hW hc) (pb V hV) ↔ ra B r M hle W V := fun W hW hc V hV =>
    redAt_iff B r M hle (fun _ => rfl) R'.Gr hA' ψ hψ W V (pM W hW hc) rfl (pb V hV) rfl
  refine ⟨fun W hW hc => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨⟨Wb, hWb, -⟩, -⟩ := R'.h (pM W hW hc) (hdeg1 _)
    obtain ⟨V, hV⟩ := exists_valuationSubring_comap_algebraMap_eq (M := Tb) Wb.1
    have hVne : V ≠ ⊤ := by
      intro h; apply Wb.2.2; rw [← hV, h]
      ext x; simp [ValuationSubring.mem_comap]
    have hVk : Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V := ⟨hVne, fun c => by
      have h1 : algebraMap Fb' Tb (algebraMap (IsLocalRing.ResidueField O) Fb' c) ∈ V := by
        have h := Wb.2.1 c
        rw [← hV] at h
        exact h
      rw [IsScalarTower.algebraMap_apply (IsLocalRing.ResidueField O) Fb Fb',
        ← IsScalarTower.algebraMap_apply Fb Fb' Tb] at h1
      exact h1⟩
    refine ⟨V, hVk, (hiff W hW hc V hVk).1 ?_⟩
    have : pb V hVk = Wb := Subtype.ext hV
    rw [this]; exact hWb
  · intro V₁ V₂ g₁ g₂ h₁ h₂ f hf
    have heq : pb V₁ g₁ = pb V₂ g₂ := (R'.h (pM W hW hc) (hdeg1 _)).2 _ _
      ((hiff W hW hc V₁ g₁).2 h₁) ((hiff W hW hc V₂ g₂).2 h₂)
    have hfa : (⟨_, hf⟩ : M) ∈ R'.Gr.A := by
      rw [mem_layer_ring_iff_algebraMap_mem B R'.Gr hA']; exact f.2
    have hrf : r f = ψ (R'.Gr.res ⟨_, hfa⟩) := by rw [hψ]; rfl
    have h3 := congrArg (fun V : HPlace (IsLocalRing.ResidueField O) Fb' =>
      R'.Gr.res ⟨_, hfa⟩ ∈ V.1) heq
    rw [hrf]
    exact Iff.of_eq h3
  · intro V hV h P hP Q hQ
    refine hres (pM W hW hc) (pb V hV) P Q ?_ ?_ ((hiff W hW hc V hV).2 h)
    · show P.1 = (W.comap (algebraMap M _)).comap (algebraMap F M)
      rw [hP, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    · show Q.1 = (V.comap ψ).comap (algebraMap Fb Fb')
      rw [hQ, ValuationSubring.comap_comap]
      congr 1
      exact RingHom.ext fun c => (hψF c).symm
  · intro W₁ W₂ hW₁ hW₂ hc₁ hc₂ ho₁ ho₂ V hV h₁ h₂
    have hov : ∀ (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
        (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W),
        twOverSet E F S0 _ W → pM W hW hc ∈ PlacesOverSet S0 := by
      rintro W hW hc ⟨P, hP, hWP⟩
      refine ⟨P, hP, ?_⟩
      show (W.comap (algebraMap M _)).comap (algebraMap F M) = P.1
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
      exact hWP
    have := R'.inj _ (hov W₁ hW₁ hc₁ ho₁) _ (hov W₂ hW₂ hc₂ ho₂) (pb V hV)
      ((hiff W₁ hW₁ hc₁ V hV).2 h₁) ((hiff W₂ hW₂ hc₂ V hV).2 h₂)
    exact congrArg Subtype.val this

end LayerReductionUnique
end G
end PadicSections
