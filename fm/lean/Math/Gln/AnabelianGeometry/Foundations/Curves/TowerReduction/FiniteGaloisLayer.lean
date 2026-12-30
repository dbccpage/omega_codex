import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.ResidueFieldAction
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.UniqueValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionGalois.UnramifiedLayer

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

section
variable {F M L T E Fb : Type} [Field F] [Field M] [Algebra F M] [Field L] [Field T] [Algebra L T]
  [Field E] [Algebra F E] [Algebra E M] [IsScalarTower F E M] [Field Fb] [Algebra L Fb]
  [Normal F E] [Normal F M] [Normal L Fb]

theorem exists_base_lift_of_residue_constant (B : ValuationSubring M) (r : B →+* T)
    (hr : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (hB : ∀ (σ : M ≃ₐ[F] M) (x : M), σ x ∈ B ↔ x ∈ B)
    (ρ : (M ≃ₐ[F] M) →* (T ≃ₐ[L] T))
    (hρ : ∀ (σ : M ≃ₐ[F] M) (b c : B), (c : M) = σ b → ρ σ (r b) = r c)
    (A' : ValuationSubring E) (hA' : A' = B.comap (algebraMap E M))
    (res : A' →+* Fb) (hres : Function.Surjective res)
    (hker : ∀ a, res a = 0 ↔ A'.valuation (a : E) < 1)
    (hjL : ∀ c : L, ∃ x : F, ∃ h1 : algebraMap F E x ∈ A', ∃ h2 : algebraMap F M x ∈ B,
      res ⟨_, h1⟩ = algebraMap L Fb c ∧ r ⟨_, h2⟩ = algebraMap L T c)
    (φ : (E ≃ₐ[F] E) ≃* (Fb ≃ₐ[L] Fb))
    (hφ : ∀ (σ : E ≃ₐ[F] E) (a a' : A'), (a' : E) = σ a → res a' = φ σ (res a)) :
    (∀ σ : M ≃ₐ[F] M, (∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = r b) →
      ∀ e : E, σ (algebraMap E M e) = algebraMap E M e) ∧
    ∀ τ : T ≃ₐ[L] T,
      ∃ σ : M ≃ₐ[F] M, ∀ b : B, (∃ e : E, algebraMap E M e = b) → ρ σ (r b) = τ (r b) := by
  subst hA'
  refine ⟨fixes_layer_of_residueAction_fixes B r hr res hres hker hB ρ hρ φ hφ,
    exists_residueAction_eq_on_layer B r hr res hres hker hB ρ hρ φ hφ ?_⟩
  intro c
  obtain ⟨x, h1, h2, e1, e2⟩ := hjL c
  rw [← e1, layerResidueEmbedding_res, ← e2]
  congr 1
  exact Subtype.ext (IsScalarTower.algebraMap_apply F E M x).symm

end

theorem finite_galois_layer_reduction {l : ℕ} (hl : l.Prime) {E F A : Type} [Field E] [Field F] [Algebra E F]
    [Field A] [Algebra F A] {O : ValuationSubring E} {S : Set (HPlace E F)} (hE : IsClosedEquicharRankOneValuedField E O)
    (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (R : GoodReductionWithPlaces E O F Fb S) {T : Type} [Field T] [Algebra Fb T]
    (B : ValuationSubring (twT E F A l S))
    (hBc : B.comap (algebraMap F (twT E F A l S)) = R.Gr.A)
    (r : B →+* T)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S) < 1)
    (hrL : ∀ (x : F) (h : algebraMap F (twT E F A l S) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb T (R.Gr.red x))
    (hB : ∀ (σ : towerGaloisGroup₂ E F A l S) (x : twT E F A l S), σ x ∈ B ↔ x ∈ B)
    (ρ : towerGaloisGroup₂ E F A l S →* (T ≃ₐ[Fb] T))
    (hρ : ∀ (σ : towerGaloisGroup₂ E F A l S) (b c : B), (c : twT E F A l S) = σ b → ρ σ (r b) = r c)
    (E0 : IntermediateField F A) [FiniteDimensional F E0] [IsGalois F E0]
    (hdeg : ∃ a : ℕ, Module.finrank F E0 = l ^ a) (hunr : twUnramOff E F A S E0)
    (hle : E0 ≤ twT E F A l S) :
    (∀ σ : towerGaloisGroup₂ E F A l S, (∀ b : B, ((b : twT E F A l S) : A) ∈ E0 → ρ σ (r b) = r b) →
      ∀ x : twT E F A l S, (x : A) ∈ E0 → σ x = x) ∧
    ∀ τ : T ≃ₐ[Fb] T, ∃ σ : towerGaloisGroup₂ E F A l S,
      ∀ b : B, ((b : twT E F A l S) : A) ∈ E0 → ρ σ (r b) = τ (r b) := by
  have hEc : IsAlgClosed E := hE.1
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  let _ : Algebra E A := ((algebraMap F A).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcu : IsUnramifiedOffPlaces S E0 :=
    (trivial_inertia_iff_unramified E F A l hEc R.Gr.fun_F hl hlE S E0 inferInstance inferInstance hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', hA1, -, -, huniq, hred, -, hgalb, -, -, φ, hφ⟩ :=
    unramifiedTowerHasGoodReduction_holds E O F Fb S l hE hl hl0 R E0 hdeg hcu
  let _ : Algebra E0 (twT E F A l S) := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower F E0 (twT E F A l S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Normal F (twT E F A l S) := (isGalois_proLTower E F A l S).to_normal
  have hA' : R'.Gr.A = B.comap (algebraMap E0 (twT E F A l S)) := by
    refine (huniq _ ?_).symm
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hBc
  have hφ' : ∀ (σ : E0 ≃ₐ[F] E0) (a a' : R'.Gr.A), (a' : E0) = σ a →
      R'.Gr.res a' = φ σ (R'.Gr.res a) := by
    intro σ a a' h
    rw [← goodRed_red_eq_res R'.Gr _ a.2, ← goodRed_red_eq_res R'.Gr _ a'.2, h]
    exact hφ σ a a.2
  have hjL : ∀ c : Fb, ∃ x : F, ∃ h1 : algebraMap F E0 x ∈ R'.Gr.A,
      ∃ h2 : algebraMap F (twT E F A l S) x ∈ B,
      R'.Gr.res ⟨_, h1⟩ = algebraMap Fb Fb' c ∧ r ⟨_, h2⟩ = algebraMap Fb T c := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := R.Gr.res_surj c
    have hx' : algebraMap F E0 x ∈ R'.Gr.A := by
      have : x ∈ R'.Gr.A.comap (algebraMap F E0) := by rw [hA1]; exact hx
      exact this
    have hxB : algebraMap F (twT E F A l S) x ∈ B := by
      have : x ∈ B.comap (algebraMap F (twT E F A l S)) := by rw [hBc]; exact hx
      exact this
    refine ⟨x, hx', hxB, ?_, ?_⟩
    · rw [← goodRed_red_eq_res R'.Gr _ hx', hred x hx, goodRed_red_eq_res R.Gr x hx]
    · rw [hrL x hxB, goodRed_red_eq_res R.Gr x hx]
  obtain ⟨hi, hs⟩ := exists_base_lift_of_residue_constant B r hrk hB ρ hρ R'.Gr.A hA' R'.Gr.res R'.Gr.res_surj
    R'.Gr.res_eq_zero hjL φ hφ'
  refine ⟨fun σ h x hx => ?_, fun τ => ?_⟩
  · exact hi σ (fun b ⟨e, he⟩ => h b (by rw [← he]; exact e.2)) ⟨x, hx⟩
  · obtain ⟨σ, hσ⟩ := hs τ
    exact ⟨σ, fun b hb => hσ b ⟨⟨_, hb⟩, rfl⟩⟩

end G
end PadicSections
