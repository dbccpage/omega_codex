import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IsLocalRing Pointwise

theorem artinRees_exists_eq_add_pow_smul {W G E : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    (ϖ : W) (hϖ : Irreducible ϖ) [Group G] [Fintype G] [AddCommGroup E] [Module W E]
    [Module.Finite W E] (ρ : Representation W G E) (N0 : Submodule W E) (n : ℕ)
    (E' : Submodule W (Fin n → E)) :
    ∃ c : ℕ, ∀ (κ₁ : ℕ) (v : Fin n → MonoidAlgebra W G),
      (∀ x ∈ N0, ∃ e ∈ E', ∃ z : Fin n → E,
        (fun d => ρ.asAlgebraHom (v d) x) = e + ϖ ^ (κ₁ + c) • z) →
      ∃ u w : Fin n → MonoidAlgebra W G, v = u + ϖ ^ κ₁ • w ∧
        ∀ x ∈ N0, (fun d => ρ.asAlgebraHom (u d) x) ∈ E' := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N0
  let Ep : Submodule W (s → Fin n → E) := Submodule.pi Set.univ (fun _ => E')
  let F0 : (Fin n → MonoidAlgebra W G) →ₗ[W] (s → Fin n → E) :=
    { toFun := fun v x d => ρ.asAlgebraHom (v d) (x : E)
      map_add' := by intro a b; funext x d; simp [map_add]
      map_smul' := by intro r a; funext x d; simp [map_smul] }
  let f := Ep.mkQ ∘ₗ F0
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal W) (LinearMap.range f)
  have hm : maximalIdeal W = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  refine ⟨c, fun κ₁ v hv => ?_⟩
  have hsN : ∀ x ∈ s, x ∈ N0 := fun x hx => hs ▸ Submodule.subset_span hx
  choose! e he z hz using hv
  have hF : F0 v = (fun (x : s) d => e (x : E) d) + ϖ ^ (κ₁ + c) • (fun (x : s) d => z (x : E) d) := by
    funext x d
    have := congrFun (hz x (hsN x x.2)) d
    simpa [F0] using this
  have hfv : f v = ϖ ^ (κ₁ + c) • Ep.mkQ (fun x d => z (x : E) d) := by
    have h0 : Ep.mkQ (fun x d => e (x : E) d) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro x _
      exact he x (hsN x x.2)
    simp only [f, LinearMap.comp_apply, hF, map_add, map_smul, h0, zero_add]
  have hmem : f v ∈ maximalIdeal W ^ (κ₁ + c) • (⊤ : Submodule W _) ⊓ LinearMap.range f := by
    refine ⟨?_, ⟨v, rfl⟩⟩
    rw [hfv]
    refine Submodule.smul_mem_smul (Ideal.pow_mem_pow ?_ _) Submodule.mem_top
    rw [hm]; exact Ideal.mem_span_singleton_self ϖ
  rw [hc (κ₁ + c) (by omega), Nat.add_sub_cancel] at hmem
  have hmem2 : f v ∈ ϖ ^ κ₁ • LinearMap.range f := by
    have h1 := smul_mono_right (maximalIdeal W ^ κ₁) (inf_le_right :
      maximalIdeal W ^ c • (⊤ : Submodule W _) ⊓ LinearMap.range f ≤ LinearMap.range f) hmem
    rwa [hm, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h1
  obtain ⟨b, ⟨w, rfl⟩, hbw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem2
  refine ⟨v - ϖ ^ κ₁ • w, w, by abel, ?_⟩
  have hker : f (v - ϖ ^ κ₁ • w) = 0 := by rw [map_sub, map_smul, hbw, sub_self]
  have hEp : F0 (v - ϖ ^ κ₁ • w) ∈ Ep := by
    rw [← Submodule.Quotient.mk_eq_zero]; exact hker
  set u := v - ϖ ^ κ₁ • w with hu
  let L : E →ₗ[W] (Fin n → E) :=
    { toFun := fun x d => ρ.asAlgebraHom (u d) x
      map_add' := by intro a b; funext d; simp [map_add]
      map_smul' := by intro r a; funext d; simp [map_smul] }
  have hle : N0 ≤ E'.comap L := by
    rw [← hs, Submodule.span_le]
    intro x hx
    exact hEp ⟨x, hx⟩ (Set.mem_univ _)
  intro x hx
  exact hle hx

end Hzk
end G
end PadicSections
