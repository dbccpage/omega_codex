import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.LineGroup.UnramifiedKernel

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
variable (l : ℕ) [Fact l.Prime] {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_N_normal {n : ℕ} (y : Fin n → K) : (geN l (Ω := Ω) y).Normal := ⟨fun γ hγ τ => by
  obtain ⟨hg, hV⟩ := hγ
  refine ⟨ge_geo_conj τ hg, fun V hN hO hi hT => ?_⟩
  let c : Geo K Ω →* Geo K Ω :=
    { toFun := fun g => ⟨τ * g * τ⁻¹, ge_geo_conj τ g.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hc : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hcs : Function.Surjective c := fun g =>
    ⟨⟨τ⁻¹ * g * τ, by simpa using ge_geo_conj τ⁻¹ g.2⟩, Subtype.ext (by
      show τ * (τ⁻¹ * (g : Ω ≃ₐ[RatFunc K] Ω) * τ) * τ⁻¹ = g
      group)⟩
  obtain ⟨a, ha⟩ := hi
  exact hV (V.comap c) (hN.comap c) (hO.preimage hc) ⟨a, by rw [Subgroup.index_comap_of_surjective _ hcs, ha]⟩
    (fun δ hδ => hT (c δ) (ge_out_conj hδ τ))⟩

theorem ge_N_closed {n : ℕ} (y : Fin n → K) : IsClosed (geN l (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
  let 𝒱 : Set (Subgroup (Geo K Ω)) := {V | V.Normal ∧ IsOpen (V : Set (Geo K Ω)) ∧ (∃ a : ℕ, V.index = l ^ a) ∧
    ∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → δ ∈ V}
  have e : (geN l (Ω := Ω) y : Set (Ω ≃ₐ[RatFunc K] Ω)) =
      (Geo K Ω : Set (Ω ≃ₐ[RatFunc K] Ω)) ∩ ⋂ V ∈ 𝒱, Subtype.val '' (V : Set (Geo K Ω)) := by
    ext γ; constructor
    · intro hγ
      obtain ⟨h, hV⟩ := hγ
      exact ⟨h, Set.mem_iInter₂.2 fun V hV' =>
        ⟨⟨γ, h⟩, hV V hV'.1 hV'.2.1 hV'.2.2.1 hV'.2.2.2, rfl⟩⟩
    · rintro ⟨h, H⟩
      refine ⟨h, fun V h1 h2 h3 h4 => ?_⟩
      obtain ⟨g, hg, hgv⟩ := Set.mem_iInter₂.1 H V ⟨h1, h2, h3, h4⟩
      have : g = ⟨γ, h⟩ := Subtype.ext hgv
      rw [← this]; exact hg
  rw [e]
  refine ge_geo_closed.inter (isClosed_biInter fun V hV => ?_)
  exact ge_geo_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (V.isClosed_of_isOpen hV.2.1)

end
end AbsoluteGrothendieck.GenusZeroProLGluing
