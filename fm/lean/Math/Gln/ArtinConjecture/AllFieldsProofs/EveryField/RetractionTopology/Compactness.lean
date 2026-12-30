import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.RetractionSpaceTopology
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC ArtinAllFields.EF.Companions₂ Filter Topology
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {X Y S T T' : F.Lev}

theorem deepLE_refl (S : F.Lev) : S.DeepLE S := ⟨le_rfl, fun _ a b => absurd a b⟩

theorem deepLE_trans {S T U : F.Lev} (a : S.DeepLE T) (b : T.DeepLE U) : S.DeepLE U :=
  ⟨le_trans a.le b.le, fun w hU hS => if h : w ∈ T then a.deep w h hS else b.deep w hU h⟩

theorem deepLE_of_vis_levels {X Q : Set (Place p)} (h : IsVisibleExtension X Q S T) : S.DeepLE T := by
  induction h with
  | refl => exact deepLE_refl S
  | tail _ s ih => exact deepLE_trans ih s.1

theorem isInducing_coe : IsInducing fun r : Retr 𝒯 X T => ⇑r.φ := ⟨rfl⟩

theorem injective_coe : Function.Injective fun r : Retr 𝒯 X T => ⇑r.φ :=
  fun _ _ h => Retr.ext (DFunLike.coe_injective h)

theorem t2 : T2Space (Retr 𝒯 X T) :=
  (IsEmbedding.mk isInducing_coe injective_coe).t2Space

theorem isClosed_tame {G : Type} [TopologicalSpace G] [T1Space G] [One G] (A D : Set (Place p)) :
    IsClosed {f : T.LevelClassGroup → G | MC.Tame A D f} := by
  have e : {f : T.LevelClassGroup → G | MC.Tame A D f} =
      (⋂ w ∈ A, ⋂ g : F.G, ⋂ _ : ↑g ∈ w.D, {f : T.LevelClassGroup → G | f (T.toCl g) = 1}) ∩
      ⋂ w ∈ D, ⋂ g : F.G, ⋂ _ : ↑g ∈ w.I, {f : T.LevelClassGroup → G | f (T.toCl g) = 1} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h.triv, h.unr⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact (isClosed_biInter fun w _ => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_singleton.preimage (continuous_apply _)).inter
    (isClosed_biInter fun w _ => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_singleton.preimage (continuous_apply _))

theorem compact_retr : CompactSpace (Retr 𝒯 X T) := by
  refine IsClosedEmbedding.compactSpace (f := fun r : Retr 𝒯 X T => ⇑r.φ) ⟨⟨isInducing_coe, injective_coe⟩, ?_⟩
  have e : Set.range (fun r : Retr 𝒯 X T => ⇑r.φ) =
      ((⋂ a : T.LevelClassGroup, ⋂ b : T.LevelClassGroup, {f : T.LevelClassGroup → 𝒯.G | f (a * b) = f a * f b}) ∩
      (⋂ g, {f : T.LevelClassGroup → 𝒯.G | f (T.toCl (B.loc F.K u.emb g)) = 𝒯.π g})) ∩
      {f : T.LevelClassGroup → 𝒯.G | MC.Tame (X.set \ (B.place u.emb).prime F.G) ∅ f} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨⟨map_mul r.φ, r.here⟩, r.away⟩
    · rintro ⟨⟨m, h⟩, t⟩
      exact ⟨⟨⟨MonoidHom.mk' f m, IsFiniteZpModule.continuous (p := p) _⟩, h, t⟩, rfl⟩
  rw [e]
  refine ((isClosed_iInter fun a => isClosed_iInter fun b => ?_).inter (isClosed_iInter fun g => ?_)).inter (isClosed_tame _ _)
  · exact isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_singleton.preimage (continuous_apply _)

theorem isClosed_tame_retr (A D : Set (Place p)) : IsClosed {r : Retr 𝒯 X T | MC.Tame A D r.φ} :=
  (isClosed_tame (G := 𝒯.G) A D).preimage isInducing_coe.continuous

theorem isClosed_retraction_d_eq (e : F.G → Multiplicative ℤ_[p]) :
    IsClosed {r : Retr 𝒯 X T | ∀ g, 𝒯.d (r.φ (T.toCl g)) = e g} := by
  have hd : Continuous 𝒯.d := IsFiniteZpModule.continuous (p := p) _
  rw [show {r : Retr 𝒯 X T | ∀ g, 𝒯.d (r.φ (T.toCl g)) = e g} = ⋂ g, {r : Retr 𝒯 X T | 𝒯.d (r.φ (T.toCl g)) = e g} by
    ext r; simp]
  exact isClosed_iInter fun g =>
    isClosed_singleton.preimage (hd.comp ((continuous_apply (T.toCl g)).comp isInducing_coe.continuous))

theorem compact_subtype {P : Retr 𝒯 X T → Prop} (h : IsClosed {r | P r}) : CompactSpace {r : Retr 𝒯 X T // P r} :=
  haveI := compact_retr (𝒯 := 𝒯) (X := X) (T := T)
  h.isClosedEmbedding_subtypeVal.compactSpace

theorem compactSpace_retraction_d_eq (e : F.G → Multiplicative ℤ_[p]) :
    CompactSpace {r : Retr 𝒯 X T // ∀ g, 𝒯.d (r.φ (T.toCl g)) = e g} :=
  compact_subtype (isClosed_retraction_d_eq e)

theorem compactSpace_tame_retraction_d_eq (A D : Set (Place p)) (e : F.G → Multiplicative ℤ_[p]) :
    CompactSpace {r : Retr 𝒯 X T // MC.Tame A D r.φ ∧ ∀ g, 𝒯.d (r.φ (T.toCl g)) = e g} :=
  compact_subtype ((isClosed_tame_retr A D).inter (isClosed_retraction_d_eq e))

end ArtinAllFieldsProofs.RetractionSpaceTopology
