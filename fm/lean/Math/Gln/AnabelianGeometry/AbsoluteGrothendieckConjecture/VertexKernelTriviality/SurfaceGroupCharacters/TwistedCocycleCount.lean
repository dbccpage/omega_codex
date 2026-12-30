import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SurfaceGroupCharacters.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.CountFromGenerators

namespace AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section

def additiveAffineTriples (K : Type) [Field K] : Subgroup (affineGroupOfField K × affineGroupOfField K × affineGroupOfField K) where
  carrier := {x | x.2.1.u = x.1.u ∧ x.2.2.u = x.1.u ∧ x.2.2.b = x.1.b + x.2.1.b}
  one_mem' := ⟨rfl, rfl, (add_zero (0 : K)).symm⟩
  mul_mem' := fun {x y} hx hy => ⟨congrArg₂ (· * ·) hx.1 hy.1, congrArg₂ (· * ·) hx.2.1 hy.2.1, by
    show x.2.2.b + x.2.2.u * y.2.2.b = (x.1.b + x.1.u * y.1.b) + (x.2.1.b + x.2.1.u * y.2.1.b)
    rw [hx.1, hx.2.1, hx.2.2, hy.2.2]; ring⟩
  inv_mem' := fun {x} hx => ⟨congrArg (·⁻¹) hx.1, congrArg (·⁻¹) hx.2.1, by
    show -(((x.2.2.u⁻¹ : Kˣ) : K) * x.2.2.b) = -(((x.1.u⁻¹ : Kˣ) : K) * x.1.b) + -(((x.2.1.u⁻¹ : Kˣ) : K) * x.2.1.b)
    rw [hx.1, hx.2.1, hx.2.2]; ring⟩

def relatorTranslationPart {K : Type} [Field K] {g : ℕ} (u v : Fin g → Kˣ) : (Fin g → K) × (Fin g → K) →+ K :=
  AddMonoidHom.mk' (fun z => (rel (fun i : Fin g => (⟨z.1 i, u i⟩ : affineGroupOfField K)) (fun i : Fin g => ⟨z.2 i, v i⟩)
    (nil (affineGroupOfField K))).b) fun z w => by
    let A : Fin g → additiveAffineTriples K := fun i => ⟨(⟨z.1 i, u i⟩, ⟨w.1 i, u i⟩, ⟨z.1 i + w.1 i, u i⟩), rfl, rfl, rfl⟩
    let B : Fin g → additiveAffineTriples K := fun i => ⟨(⟨z.2 i, v i⟩, ⟨w.2 i, v i⟩, ⟨z.2 i + w.2 i, v i⟩), rfl, rfl, rfl⟩
    have h := (rel A B (nil _)).2.2.2
    have h1 := map_surfaceRelator₃ ((MonoidHom.fst _ _).comp (additiveAffineTriples K).subtype) A B
    have h2 := map_surfaceRelator₃ ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (additiveAffineTriples K).subtype)) A B
    have h3 := map_surfaceRelator₃ ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (additiveAffineTriples K).subtype)) A B
    exact (congrArg affineGroupOfField.b h3).symm.trans (h.trans (congrArg₂ (· + ·) (congrArg affineGroupOfField.b h1) (congrArg affineGroupOfField.b h2)))

theorem card_pow_le_card_affine_lifts_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {g : ℕ} {α β : Fin g → G}
    (h : PreAll α β (nil G)) {K : Type} [Field K] [Finite K] (t : G →* Kˣ) (ht : IsLocallyConstant t) :
    Finite {s : G →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : G, affineLinearPart₂ K (s u) = t u} ∧ Nat.card K ^ (g + g) ≤
      Nat.card {s : G →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : G, affineLinearPart₂ K (s u) = t u} * Nat.card K := by
  have := finite_locallyConstant_hom_surface h (affineGroupOfField K)
  have hf : Finite {s : G →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : G, affineLinearPart₂ K (s u) = t u} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : {s : G →* affineGroupOfField K // IsLocallyConstant s}))
      fun s s' h => Subtype.ext (Subtype.mk.inj h)
  refine ⟨hf, ?_⟩
  let ρ := relatorTranslationPart (fun i => t (α i)) fun i => t (β i)
  have hex : ∀ k : ρ.ker, ∃ s : {s : G →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : G, affineLinearPart₂ K (s u) = t u},
      (∀ i : Fin g, (s.1 (α i)).b = k.1.1 i) ∧ ∀ i : Fin g, (s.1 (β i)).b = k.1.2 i := fun k => by
    obtain ⟨s, ⟨h1, h2, h3, -⟩, -⟩ := h.2 (affineGroupOfField K) (fun i => ⟨k.1.1 i, t (α i)⟩) (fun i => ⟨k.1.2 i, t (β i)⟩)
      (nil _) (affineGroupOfField.ext (AddMonoidHom.mem_ker.1 k.2) ((map_surfaceRelator₃ (affineLinearPart₂ K) _ _).trans (surfaceRelator_eq_one_of_commGroup _ _)))
    have := locallyConstant_hom_ext_generators₂ h (s := (affineLinearPart₂ K).comp s) (by rw [MonoidHom.coe_comp]; exact h1.comp _) ht
      (fun i => by rw [MonoidHom.comp_apply, h2]; rfl) (fun i => by rw [MonoidHom.comp_apply, h3]; rfl)
    exact ⟨⟨s, h1, fun u => DFunLike.congr_fun this u⟩, fun i => congrArg affineGroupOfField.b (h2 i),
      fun i => congrArg affineGroupOfField.b (h3 i)⟩
  choose Φ h1 h2 using hex
  have hΦ : Function.Injective Φ := fun k k' e => Subtype.ext (Prod.ext
    (funext fun i => by rw [← h1, ← h1, e]) (funext fun i => by rw [← h2, ← h2, e]))
  have h3 := ρ.ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.card_prod, Nat.card_fun, Nat.card_fin, ← pow_add] at h3
  rw [← h3]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective Φ hΦ)
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

end
end AbsoluteGrothendieck.LeglessGraphSystems.SurfaceGroupCharacters
