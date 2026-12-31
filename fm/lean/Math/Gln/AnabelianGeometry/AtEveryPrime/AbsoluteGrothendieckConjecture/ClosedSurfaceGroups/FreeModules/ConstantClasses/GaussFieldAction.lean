import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.GaussFieldAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.BaseOverPoint

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Grp
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem gr_sβ_atEveryPrime (a : M.B) : s.β a = s.φ (z.β a) := by
  simp only [SrcAtEveryPrime.β, beta, PtAtEveryPrime.β, map_sum, map_mul, s.φ_θ, s.mapCompEmbedding, s.c_eq]

theorem base_embedding_mem_gaussField_atEveryPrime : ∀ a ∈ z.G.FF, s.φ a ∈ s.G.FF := by
  let T : Subfield z.G.CC := s.G.FF.comap s.φ
  have hsc : IsClosed (s.G.FF : Set s.G.CC) := by rw [s.G.FF_eq]; exact isClosed_closure
  have hTc : IsClosed (T : Set z.G.CC) :=
    hsc.preimage (AddMonoidHomClass.isometry_of_norm s.φ s.φ_norm).continuous
  have hsub : ∀ t, t ∈ Subfield.closure ((s.G.C' : Set s.G.CC) ∪ Set.range s.G.θ) → t ∈ s.G.FF := by
    intro t ht
    rw [← SetLike.mem_coe, s.G.FF_eq]
    exact subset_closure ht
  have h1 : (z.G.FF : Set z.G.CC) ⊆ T := by
    rw [z.G.FF_eq]
    refine closure_minimal (Subfield.closure_le.mpr ?_) hTc
    rintro a (ha | ⟨j, rfl⟩)
    · obtain ⟨c, rfl⟩ := (z.G.memIffMemRangeEmbedding a).mp ha
      show s.φ (z.G.io c) ∈ s.G.FF
      rw [s.mapCompEmbedding]
      exact hsub _ (Subfield.subset_closure (Or.inl ((s.G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩)))
    · show s.φ (z.G.θ j) ∈ s.G.FF
      rw [s.φ_θ]
      exact hsub _ (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  intro a ha
  exact h1 ha

theorem gr_keep_atEveryPrime (σ : s.Γ) : ∀ a, (MulSemiringAction.toRingHom s.Γ s.G.CC σ) (s.φ a) ∈ Set.range s.φ := by
  refine gr_desc s.φ s.φ_norm _ z.G.FF z.G.FF_eq z.G.dense (MulSemiringAction.toRingHom s.Γ s.G.CC σ)
    (s.S.isom σ) ?_
  rintro a (ha | ⟨j, rfl⟩)
  · obtain ⟨c, rfl⟩ := (z.G.memIffMemRangeEmbedding a).mp ha
    refine ⟨z.G.io (s.O.res σ • c), ?_⟩
    rw [MulSemiringAction.toRingHom_apply, s.mapCompEmbedding, s.mapCompEmbedding, ← s.embeddingEq, s.O.io_equiv]
  · exact ⟨z.G.θ j, by rw [MulSemiringAction.toRingHom_apply, s.φ_θ, s.θ_fix]⟩

theorem gr_aut_atEveryPrime (σ : s.Γ) : ∃ e : RingAut z.G.CC, ∀ a, s.φ (e a) = σ • s.φ a := by
  obtain ⟨e, he⟩ := gr_equiv s.φ (MulSemiringAction.toRingHom s.Γ s.G.CC σ)
    (MulSemiringAction.toRingHom s.Γ s.G.CC σ⁻¹) (fun b => by simp) (gr_keep_atEveryPrime s σ) (gr_keep_atEveryPrime s σ⁻¹)
  exact ⟨e, fun a => by rw [he, MulSemiringAction.toRingHom_apply]⟩

theorem aut_liesOver_restriction_atEveryPrime (σ : s.Γ) (e : RingAut z.G.CC) (he : ∀ a, s.φ (e a) = σ • s.φ a) :
    z.G.IsIsometricAutomorphismOver e ((s.O.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := by
  refine ⟨fun a => ?_, fun a => s.φ.injective ?_, fun k => s.φ.injective ?_⟩
  · rw [← s.φ_norm, he, s.S.isom, s.φ_norm]
  · rw [he, s.mapCompEmbedding, s.mapCompEmbedding, ← s.embeddingEq, s.O.io_equiv]
    rfl
  · rw [he, s.φ_θ, s.θ_fix]

theorem base_embedding_cyclotomic_atEveryPrime (σ : s.Γ) : s.φ (z.G.io (chi p ((s.O.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) = s.ck σ := by
  rw [s.mapCompEmbedding, SrcAtEveryPrime.ck, s.O.chi_eq]
  rfl

theorem mem_isometricAutFixing_of_mem_geometric_atEveryPrime (τ : s.Γ) (hτ : τ ∈ s.S.De) (e : RingAut z.G.CC) (he : ∀ a, s.φ (e a) = τ • s.φ a) :
    e ∈ isometricAutFixing z.G.FF := by
  refine ⟨fun a => ?_, fun a ha => s.φ.injective ?_⟩
  · rw [← s.φ_norm, he, s.S.isom, s.φ_norm]
  · rw [he]
    have h1 := base_embedding_mem_gaussField_atEveryPrime s a ha
    rw [← s.hF] at h1
    exact hτ _ h1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Grp

end
