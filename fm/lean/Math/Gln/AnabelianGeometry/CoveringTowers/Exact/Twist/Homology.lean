import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Surface
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs
import Gln.AnabelianGeometry.CoveringTowers.Forms.Families
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Main
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Limit
import Gln.AnabelianGeometry.CoveringTowers.Surface.Example

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

variable {p g k : ℕ} {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {X : Level p g k G}

theorem exists_comap_eq (f : Φ.Surjection X) {N : Subgroup Φ.group} [N.Normal]
    (hN : IsOpenIn N Φ.kernel) (h : derived Φ.kernel k ≤ N) :
    ∃ M : Subgroup X.group, M.Normal ∧ IsOpenIn M X.kernel ∧ M.comap f.hom.toMonoidHom = N :=
  ⟨_, Subgroup.Normal.map ‹_› _ f.surjective, f.isOpenIn_map hN,
    Subgroup.comap_map_eq_self (f.ker_eq_derived_of_surface.le.trans h)⟩

theorem derived_le_comap_iff (f : Φ.Surjection X) {N : Subgroup X.group} {j : ℕ} :
    derived Φ.kernel j ≤ N.comap f.hom.toMonoidHom ↔ derived X.kernel j ≤ N := by
  rw [← f.map_derived_kernel, Subgroup.map_le_iff_le_comap]

theorem card_centralizer_comap (f : Φ.Surjection X) (N : Subgroup X.group) [N.Normal] (e : Φ.group) :
    Nat.card ↥(Φ.kernel.map (QuotientGroup.mk' (N.comap f.hom.toMonoidHom)) ⊓
      .centralizer {(e : Φ.group ⧸ N.comap f.hom.toMonoidHom)}) = Forms.centralizerOrder N (f.hom e) := by
  let φ := QuotientGroup.map (N.comap f.hom.toMonoidHom) N f.hom.toMonoidHom le_rfl
  have hφ : Function.Injective φ := (injective_iff_map_eq_one _).2 <| QuotientGroup.mk_surjective.forall.2
    fun x hx => (QuotientGroup.eq_one_iff x).2 ((QuotientGroup.eq_one_iff (f.hom x)).1 hx)
  have h (x) : x ∈ Subgroup.centralizer {(e : Φ.group ⧸ N.comap f.hom.toMonoidHom)} ↔
      φ x ∈ Subgroup.centralizer {φ e} := by
    simp only [Subgroup.mem_centralizer_singleton_iff, ← map_mul, hφ.eq_iff]
  rw [← Subgroup.card_map_of_injective hφ]
  refine congrArg (fun H : Subgroup _ => Nat.card H) (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, he⟩, rfl⟩
    exact ⟨⟨f.hom x, f.apply_mem_kernel.2 hx, rfl⟩, (h _).1 he⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, he⟩
    obtain ⟨x, rfl⟩ := f.surjective x
    exact ⟨x, ⟨⟨x, f.apply_mem_kernel.1 hx, rfl⟩, (h _).2 he⟩, rfl⟩

variable [Fact p.Prime] {ρ : FullRepresentation p g G}

theorem exists_derived_le {U : Subgroup Φ.group} (hU : IsOpenIn U Φ.kernel) :
    ∃ k, derived Φ.kernel k ≤ U :=
  (hU.exists_iterate_proPFrattini_le p Φ.isClosed_kernel).imp fun k =>
    (derived_le_iterate_proPFrattini _ k).trans

theorem Setting.standing (h : Setting ρ Φ) (f : Φ.Surjection X) (hk : 1 ≤ k) : Standing ρ X :=
  ⟨h.genus, h.prime, hk, h.liesOver.truncation f hk⟩

def Extends (f : Φ.Surjection X) (V : Family p Φ.group) (V₀ : Family p X.group) : Prop :=
  ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel →
    V (N.comap f.hom.toMonoidHom) = fun e => V₀ N (f.hom e)

variable {C : Chain p g G} (c : C.Cone Φ)

theorem extends_homologyTrace (k : ℕ) :
    Extends (c.toLevel k) (homologyTrace p) ((C.down k).family p) :=
  fun N _ hN => funext fun e => by rw [Forms.agree_cone c k N hN, Forms.family_apply]

theorem isIntegralOn_of_extends {V : Family p Φ.group} {V₀ : ∀ k, Family p (C.level k).group}
    (h₀ : ∀ k, IsIntegralFamily ρ (C.level k) (V₀ k)) (hV : ∀ k, Extends (c.toLevel k) V (V₀ k)) :
    IsIntegralOn ρ Φ V where
  character N _ hN := by
    obtain ⟨k, M, _, hM, rfl⟩ := Forms.exists_eq_comap c hN
    obtain ⟨n, r, hr, ht⟩ := (h₀ k).character M hM
    rw [hV k M hM]
    exact ⟨n, r.comp (c.toLevel k).hom, fun _ => hr _, fun _ => ht _⟩
  invariants N' N _ _ hN' h hN := by
    obtain ⟨k, M', _, hM', rfl⟩ := Forms.exists_eq_comap c hN'
    obtain ⟨M, _, hM, rfl⟩ := exists_comap_eq (c.toLevel k) (hN'.mono h hN)
      ((c.toLevel k).ker_eq_derived_of_surface.ge.trans ((Subgroup.ker_le_comap _ _).trans h))
    rw [hV k M hM, hV k M' hM', (h₀ k).invariants M' M hM'
      ((Subgroup.comap_le_comap_of_surjective (c.toLevel k).surjective).1 h) hM.le]
    exact funext fun e => (Lefschetz.eigenspaceTrace_comap (c.toLevel k).hom.toMonoidHom
      (c.toLevel k).surjective ((h₀ k).isClassFunction hM').periodic (χ := 1) (fun _ _ => rfl) e).symm
  deck N _ hN x hx := by
    obtain ⟨k, M, _, hM, rfl⟩ := Forms.exists_eq_comap c hN
    rw [hV k M hM, Subgroup.relIndex_comap, (c.toLevel k).map_kernel]
    exact (h₀ k).deck M hM _ ((c.toLevel k).apply_mem_kernel.2 hx)
  abelian N _ hN h := by
    obtain ⟨M, _, hM, rfl⟩ := exists_comap_eq (c.toLevel 1) hN
      ((derived_antitone Φ.isClosed_kernel one_le_two).trans h)
    rw [hV 1 M hM, (h₀ 1).abelian le_rfl M hM ((derived_le_comap_iff _).1 h)]
    exact funext fun e => (homologyTrace_comap _ (c.toLevel 1).surjective
      (hM.isClosed (C.level 1).isClosed_kernel)
      ((c.toLevel 1).ker_eq_derived_of_surface.le.trans (derived_mono h 1)) e).symm
  congruence N _ hN e := by
    obtain ⟨k, M, _, hM, rfl⟩ := Forms.exists_eq_comap c hN
    rw [hV k M hM, card_centralizer_comap, ← (c.toLevel k).proj_hom]
    exact (h₀ k).congruence M hM _

theorem isIntegralOn_homologyTrace (h : Setting ρ Φ) : IsIntegralOn ρ Φ (homologyTrace p) := by
  obtain ⟨C, ⟨c⟩⟩ := Φ.exists_chain
  exact isIntegralOn_of_extends c
    (fun k => lefschetzStep (h.standing (c.toLevel k) k.succ_pos) ⟨_, C.down k⟩) (extends_homologyTrace c)

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
