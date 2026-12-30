import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.ProPUniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem freeGroup_lift_conj_path {k n : ℕ} (S : NodalGraphShape k n) (hS : S.IsStableConnectedWithLeg) : ∃ w : Fin (S.r + 1) → FreeGroup (Fin k), w 0 = 1 ∧
    ∀ (v : Fin (S.r + 1)) (P : Type) [Group P] (s : Fin k → P) (q : Fin (S.r + 1) → P),
      FreeGroup.lift (fun e => q (S.vt e) * s e * (q (S.vo e))⁻¹) (w v) = q 0 * FreeGroup.lift s (w v) * (q v)⁻¹ := by
  classical
  have h := hS.2.2 {v | ∃ w : FreeGroup (Fin k), ∀ (P : Type) [Group P] (s : Fin k → P) (q : Fin (S.r + 1) → P),
      FreeGroup.lift (fun e => q (S.vt e) * s e * (q (S.vo e))⁻¹) w = q 0 * FreeGroup.lift s w * (q v)⁻¹}
    ⟨1, fun P _ s q => by simp⟩ fun e => ⟨fun ⟨w, hw⟩ => ⟨w * (FreeGroup.of e)⁻¹, fun P _ s q => by
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hw]; group⟩, fun ⟨w, hw⟩ => ⟨w * FreeGroup.of e,
      fun P _ s q => by simp only [map_mul, FreeGroup.lift_apply_of, hw]; group⟩⟩
  choose w hw using h
  refine ⟨fun v => if v = 0 then 1 else w v, if_pos rfl, fun v P _ s q => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, if_false, hw]

theorem map_freeGroup_lift_eq_lift_comp {A B X : Type} [Group A] [Group B] (f : A →* B) (s : X → A) (w : FreeGroup X) :
    f (FreeGroup.lift s w) = FreeGroup.lift (fun e => f (s e)) w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (f.comp (FreeGroup.lift s)) (FreeGroup.lift fun e => f (s e)) (by simp)) w

theorem edge_relation_conj {G : Type} [Group G] (a b s x z : G) (h : s * x * s⁻¹ * z = 1) :
    a * s * b⁻¹ * (b * x * b⁻¹) * (a * s * b⁻¹)⁻¹ * (a * z * a⁻¹) = 1 := by
  rw [eq_inv_of_mul_eq_one_right h]
  group

theorem proP_pi_of_isPGroup {ι : Type} (P : ι → Type) [∀ c, Group (P c)] [∀ c, Finite (P c)] [∀ c, TopologicalSpace (P c)]
    (h : ∀ c, IsPGroup p (P c)) : ProP p (∀ c, P c) := by
  classical
  intro N hN _
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hN 1 N.one_mem
  let f : (∀ c, P c) →* ∀ c : I, P c := MonoidHom.pi fun c => Pi.evalMonoidHom P c
  have hle : f.ker ≤ N := fun x hx => hI fun c hc => by
    rw [show x c = 1 from congrFun hx ⟨c, hc⟩]
    exact (hu c hc).2
  have hp : IsPGroup p (∀ c : I, P c) := fun g => by
    choose m hm using fun c : I => h c (g c)
    refine ⟨∑ c, m c, funext fun c => ?_⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (fun c _ => Nat.zero_le (m c)) (Finset.mem_univ c))
    rw [Pi.pow_apply, hl, pow_add, pow_mul, hm, one_pow, Pi.one_apply]
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (hp.to_subgroup f.range)
  have hd := Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_ker, hm] at hd
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  exact ⟨l, hl⟩

theorem exists_perm_subgroup_mulEquiv_cayley (P : Type) [Group P] [Finite P] :
    ∃ (m : ℕ) (H : Subgroup (Equiv.Perm (Fin m))), Nonempty (P ≃* H) :=
  ⟨_, _, ⟨MonoidHom.ofInjective (f := (Finite.equivFin P).permCongrHom.toMonoidHom.comp (MulAction.toPermHom P P))
    ((Finite.equivFin P).permCongrHom.injective.comp MulAction.toPerm_injective)⟩⟩

variable (p) {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)

structure GraphOfGroupsFiniteImage where
  m : ℕ
  H : Subgroup (Equiv.Perm (Fin m))
  φ : ∀ v : Fin (S.r + 1), D v →* H
  s : Fin k → H
  hp : IsPGroup p H
  hφ : ∀ v : Fin (S.r + 1), IsLocallyConstant (φ v)
  hc : Cmp y φ s
variable {p y}
def GraphOfGroupsFiniteImage.P (c : GraphOfGroupsFiniteImage p y) : Type := c.H
instance (c : GraphOfGroupsFiniteImage p y) : Group c.P := inferInstanceAs (Group c.H)
instance (c : GraphOfGroupsFiniteImage p y) : Finite c.P := inferInstanceAs (Finite c.H)
instance (c : GraphOfGroupsFiniteImage p y) : TopologicalSpace c.P := ⊥
instance (c : GraphOfGroupsFiniteImage p y) : DiscreteTopology c.P := ⟨rfl⟩
instance (c : GraphOfGroupsFiniteImage p y) : IsTopologicalGroup c.P where

end
end AbsoluteGrothendieck.NodalDataConverse
