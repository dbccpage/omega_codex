import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Homology
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Lift

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} (L : Lift X)

theorem family_down (N : Subgroup X.group) [N.Normal] (y : L.level.group) :
    L.family N (L.down.hom y) = homologyTrace p (N.comap L.down.hom.toMonoidHom) y := by
  rw [← homologyTrace_mul_of_mem (n := Function.surjInv L.down.surjective (L.down.hom y) * y⁻¹)
    (by simp [Function.surjInv_eq]) y, inv_mul_cancel_right]
  rfl

theorem eigenspaceTrace_family (N : Subgroup X.group) [N.Normal] {U : Subgroup X.group}
    {χ : U →* PadicAlgCl p} (hχ : ∀ u : U, u.1 ∈ N → χ u = 1) (y : L.level.group) :
    eigenspaceTrace (L.family N) N χ (L.down.hom y) =
      eigenspaceTrace (homologyTrace p (N.comap L.down.hom.toMonoidHom)) (N.comap L.down.hom.toMonoidHom)
        (χ.comp (L.down.hom.toMonoidHom.subgroupComap U)) y := by
  refine (Lefschetz.eigenspaceTrace_comap L.down.hom.toMonoidHom L.down.surjective
    (L.down.surjective.forall.2 fun n hn => L.down.surjective.forall.2 fun e => ?_) hχ y).symm.trans
      (congrArg (eigenspaceTrace · _ _ y) (funext (L.family_down N)))
  rw [← map_mul, family_down, family_down]
  exact homologyTrace_mul_of_mem (N := N.comap L.down.hom.toMonoidHom) hn e

theorem family_character (N : Subgroup X.group) [N.Normal] (hN : IsOpenIn N X.kernel) :
    ∃ (n : ℕ) (r : X.group →ₜ* Matrix (Fin n) (Fin n) (PadicAlgCl p)),
      (∀ x ∈ N, r x = 1) ∧ ∀ e, L.family N e = (r e).trace := by
  have := (L.down.isOpenIn_comap hN).isTopologicallyFG L.level.isClosed_kernel
  obtain ⟨n, r, hr, ht⟩ := exists_representation_homologyTrace p (N.comap L.down.hom.toMonoidHom)
  have hker : L.down.hom.toMonoidHom.ker ≤ r.toMonoidHom.ker := (Subgroup.ker_le_comap _ N).trans hr
  refine ⟨n, Profinite.descend _ L.down.surjective r hker,
    L.down.surjective.forall.2 fun x hx => ?_, L.down.surjective.forall.2 fun y => ?_⟩
  · rw [Profinite.descend_apply, hr x hx]
  · rw [Profinite.descend_apply, family_down, ht]

theorem family_invariants (N' N : Subgroup X.group) [N'.Normal] [N.Normal] (hN' : IsOpenIn N' X.kernel)
    (h : N' ≤ N) (hN : N ≤ X.kernel) :
    L.family N = eigenspaceTrace (L.family N') N' (1 : N →* PadicAlgCl p) := by
  have := (L.down.isOpenIn_comap hN').isTopologicallyFG L.level.isClosed_kernel
  have hopen := (hN'.of_le h hN).comap L.down.hom
  refine funext (L.down.surjective.forall.2 fun y => ?_)
  rw [family_down, L.eigenspaceTrace_family N' (χ := 1) fun _ _ => rfl]
  exact homologyTrace_eq_eigenspaceTrace hopen (hopen.relIndex_ne_zero
    (((hN'.mono h hN).isClosed X.isClosed_kernel).preimage L.down.hom.continuous)) y

theorem family_base (h : X.LiesOver ρ) (e : X.group) :
    L.family X.kernel e = algebraMap ℚ_[p] _ ((ρ.hom (X.proj e)).trace : ℤ_[p]) := by
  obtain ⟨y, rfl⟩ := L.down.surjective e
  obtain ⟨b, hb⟩ := Level.exists_layerEquiv (L.down.liesOver h)
  rw [family_down, L.down.comap_kernel, L.down.proj_hom]
  exact homologyTrace_eq_trace b fun x =>
    hb y (fun x hx => Subgroup.Normal.conj_mem inferInstance x hx y) (Layer.mk _ x)

theorem family_abelian (hk : 2 ≤ k) (N : Subgroup X.group) [N.Normal] (hN : IsOpenIn N X.kernel)
    (hab : derived X.kernel 1 ≤ N) : L.family N = homologyTrace p N := by
  refine funext (L.down.surjective.forall.2 fun y => (L.family_down N y).trans
    (homologyTrace_comap _ L.down.surjective (hN.isClosed X.isClosed_kernel) (fun x hx => ?_) y))
  have hx' : x ∈ derived (derived L.level.kernel 1) 1 :=
    derived_antitone L.level.isClosed_kernel hk (L.ker_down.le hx)
  exact map_mem_derived (.id _) (U' := N.comap L.down.hom.toMonoidHom)
    (fun z hz => hab ((L.down.map_derived_kernel 1).le ⟨z, hz, rfl⟩)) hx'

end MainClauses.AnabelianReciprocity.Tower.Lift
