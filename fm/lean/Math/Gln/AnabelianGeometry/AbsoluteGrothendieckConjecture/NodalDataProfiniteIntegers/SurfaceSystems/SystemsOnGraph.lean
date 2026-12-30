import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.Sewing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.FiniteQuotientsDensity

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape)
variable {G : Type} [Group G] {k n : ℕ}

@[ext] structure graphSystem₂ (S : NodalGraphShape k n) (G : Type) where
  a : ∀ v : Fin (S.r + 1), Fin (S.gv v) → G
  b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → G
  ξ : GraphFlag k n → G
  s : Fin k → G
variable {S : NodalGraphShape k n}
def graphSystemRelations (τ : graphSystem₂ S G) : Prop :=
  (∀ v : Fin (S.r + 1), rel (τ.a v) (τ.b v) (fun j : Fin (S.nv v) => τ.ξ (S.ev v j).1) = 1) ∧
  ∀ e : Fin k, τ.s e * τ.ξ (Sum.inl (e, false)) * (τ.s e)⁻¹ * τ.ξ (Sum.inl (e, true)) = 1
def conjFlagElement (τ : graphSystem₂ S G) (r : Fin (S.r + 1) → G) (b : GraphFlag k n) : G := r (S.vx b) * τ.ξ b * (r (S.vx b))⁻¹
def conjEdgeElement (τ : graphSystem₂ S G) (r : Fin (S.r + 1) → G) (e : Fin k) : G := r (S.vt e) * τ.s e * (r (S.vo e))⁻¹
def containsVertexElements (τ : graphSystem₂ S G) (r : Fin (S.r + 1) → G) (H : Subgroup G) (v : Fin (S.r + 1)) : Prop :=
  (∀ i : Fin (S.gv v), r v * τ.a v i * (r v)⁻¹ ∈ H ∧ r v * τ.b v i * (r v)⁻¹ ∈ H) ∧
    ∀ b : GraphFlag k n, S.vx b = v → conjFlagElement τ r b ∈ H
def isSewnAlong (τ : graphSystem₂ S G) (A : Finset (Fin (S.r + 1))) (B : Finset (Fin k)) : Prop :=
  ∃ (r : Fin (S.r + 1) → G) (H : Subgroup G) (g : ℕ) (l : List (GraphFlag k n)), r 0 = 1 ∧ 0 ∈ A ∧
    (∀ e ∈ B, S.vo e ∈ A ∧ S.vt e ∈ A ∧ conjEdgeElement τ r e ∈ H) ∧ (∀ v ∈ A, containsVertexElements τ r H v) ∧
    g + A.card = ∑ v ∈ A, S.gv v + B.card + 1 ∧ l.Nodup ∧
    (∀ b : GraphFlag k n, b ∈ l ↔ S.vx b ∈ A ∧ ∀ e ∈ B, ∀ d : Bool, b ≠ Sum.inl (e, d)) ∧ isSurfaceSystem H g 1 (l.map (conjFlagElement τ r))

theorem containsVertexElements_mono {τ : graphSystem₂ S G} {r r' : Fin (S.r + 1) → G} {H H' : Subgroup G} {v : Fin (S.r + 1)}
    (h : containsVertexElements τ r H v) (hH : H ≤ H') (hr : r' v = r v) : containsVertexElements τ r' H' v := by
  refine ⟨fun i => hr ▸ ⟨hH (h.1 i).1, hH (h.1 i).2⟩, fun b hb => ?_⟩
  have := hH (h.2 b hb)
  subst hb
  unfold conjFlagElement at this ⊢
  rwa [hr]

theorem conjFlagElement_edge_relation {τ : graphSystem₂ S G} (h : graphSystemRelations τ) (r : Fin (S.r + 1) → G) (e : Fin k) :
    conjFlagElement τ r (Sum.inl (e, true)) = conjEdgeElement τ r e * (conjFlagElement τ r (Sum.inl (e, false)))⁻¹ * (conjEdgeElement τ r e)⁻¹ := by
  unfold conjFlagElement conjEdgeElement
  rw [eq_inv_of_mul_eq_one_right (h.2 e)]
  group

theorem exists_isSurfaceSystem (ab : List (G × G)) (Y : List G) (h : commutatorListProd ab * Y.prod = 1) :
    ∃ H : Subgroup G, isSurfaceSystem H ab.length 1 Y ∧ ∀ p ∈ ab, p.1 ∈ H ∧ p.2 ∈ H := by
  have key : ∀ K : Subgroup G, Subgroup.closure {x : G | (∃ p ∈ ab, x = p.1 ∨ x = p.2) ∨ x ∈ Y} ≤ K ↔
      (∀ p ∈ ab, p.1 ∈ K ∧ p.2 ∈ K) ∧ ∀ y ∈ Y, y ∈ K := fun K => by
    rw [Subgroup.closure_le]
    refine ⟨fun h => ⟨fun p hp => ⟨h (.inl ⟨p, hp, .inl rfl⟩), h (.inl ⟨p, hp, .inr rfl⟩)⟩, fun y hy => h (.inr hy)⟩, ?_⟩
    rintro ⟨h1, h2⟩ x (⟨p, hp, rfl | rfl⟩ | hx)
    exacts [(h1 p hp).1, (h1 p hp).2, h2 x hx]
  exact ⟨_, ⟨ab, Y, rfl, h, List.forall₂_same.2 fun y _ => ⟨1, Subgroup.one_mem _, by simp⟩, key⟩,
    ((key _).1 le_rfl).1⟩

theorem exists_vertex_isSurfaceSystem {τ : graphSystem₂ S G} (h : graphSystemRelations τ) (r : Fin (S.r + 1) → G) (w : Fin (S.r + 1)) :
    ∃ (H : Subgroup G) (l : List (GraphFlag k n)), l.Nodup ∧ (∀ b : GraphFlag k n, b ∈ l ↔ S.vx b = w) ∧ containsVertexElements τ r H w ∧
      isSurfaceSystem H (S.gv w) 1 (l.map (conjFlagElement τ r)) := by
  have h1 := ProfiniteNodalTheorem.VertexGroupPresentation₂.map_surfaceRelator₂ (MulAut.conj (r w)).toMonoidHom (τ.a w) (τ.b w) (fun j => τ.ξ (S.ev w j).1)
  rw [h.1 w, map_one] at h1
  have hm : ∀ b : GraphFlag k n, b ∈ (List.ofFn fun j => (S.ev w j).1) ↔ S.vx b = w := fun b => by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (S.ev w j).2, fun hb => ⟨(S.ev w).symm ⟨b, hb⟩, by simp⟩⟩
  obtain ⟨H, k1, k2⟩ := exists_isSurfaceSystem (List.ofFn fun i => (r w * τ.a w i * (r w)⁻¹, r w * τ.b w i * (r w)⁻¹))
    ((List.ofFn fun j => (S.ev w j).1).map (conjFlagElement τ r)) (by
      rw [h1, commutatorListProd, List.map_ofFn, List.map_ofFn, rel]
      congr 3
      funext j
      simp only [Function.comp_apply, conjFlagElement, (S.ev w j).2]
      rfl)
  refine ⟨H, _, List.nodup_ofFn.2 (Subtype.val_injective.comp (S.ev w).injective), hm,
    ⟨fun i => k2 _ (List.mem_ofFn.2 ⟨i, rfl⟩), fun b hb => isSurfaceSystem_boundary_mem k1 _ (List.mem_map_of_mem ((hm b).2 hb))⟩, ?_⟩
  rwa [List.length_ofFn] at k1

theorem isSewnAlong_singleton_empty {τ : graphSystem₂ S G} (h : graphSystemRelations τ) : isSewnAlong τ {0} ∅ := by
  obtain ⟨H, l, h1, h2, h3, h4⟩ := exists_vertex_isSurfaceSystem h (fun _ => 1) 0
  exact ⟨fun _ => 1, H, _, l, rfl, by simp, by simp, by simpa using h3, by simp, h1, by simpa using h2, h4⟩

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
