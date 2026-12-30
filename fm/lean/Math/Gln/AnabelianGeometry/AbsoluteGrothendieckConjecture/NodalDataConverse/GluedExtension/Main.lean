import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.Gluing

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n}
  {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] {pr : ∀ v : Fin (S.r + 1), B v →* Γ}
  {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker} {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {F : Type} [Group F] {i : ∀ v : Fin (S.r + 1), (pr v).ker →* F} {t : Fin k → F}

def am_S (pr : ∀ v : Fin (S.r + 1), B v →* Γ) (Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))) :
    Subgroup ((∀ v : Fin (S.r + 1), B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e)) where
  carrier := {x | (∀ v, pr v (x.1 v) = pr 0 (x.1 0)) ∧ ∀ e, x.2 e ∈ Q e ∧ pr _ (x.2 e).1 = pr 0 (x.1 0)}
  one_mem' := ⟨fun v => by simp, fun e => ⟨(Q e).one_mem, by simp⟩⟩
  mul_mem' := fun {a b} ha hb => ⟨fun v => by simp [ha.1 v, hb.1 v],
    fun e => ⟨(Q e).mul_mem (ha.2 e).1 (hb.2 e).1, by simp [(ha.2 e).2, (hb.2 e).2]⟩⟩
  inv_mem' := fun {a} ha => ⟨fun v => by simp [ha.1 v], fun e => ⟨(Q e).inv_mem (ha.2 e).1, by simp [(ha.2 e).2]⟩⟩

def am_A (hQ : ∀ e, ∀ η ∈ Q e, pr _ η.1 = pr _ η.2) : am_H pr Q (am_S pr Q) where
  σ := (pr 0).comp (MonoidHom.mk' (fun x => x.1.1 0) fun _ _ => rfl)
  β v := MonoidHom.mk' (fun x => x.1.1 v) fun _ _ => rfl
  η e := MonoidHom.mk' (fun x => x.1.2 e) fun _ _ => rfl
  hβ v x := x.2.1 v
  hQ e x := (x.2.2 e).1
  h1 e x := (x.2.2 e).2
  h2 e x := (hQ e _ (x.2.2 e).1).symm.trans (x.2.2 e).2

theorem am_A_surj (hQ : ∀ e, ∀ η ∈ Q e, pr _ η.1 = pr _ η.2) (hs : ∀ v, Function.Surjective (pr v))
    (hq : ∀ e σ, ∃ η ∈ Q e, pr _ η.1 = σ) (v : Fin (S.r + 1)) : Function.Surjective ((am_A hQ).β v) := fun b => by
  classical
  choose a ha using fun w => hs w (pr v b)
  choose η h1 h2 using fun e => hq e (pr v b)
  have h : ∀ w, pr w (Function.update a v b w) = pr v b := fun w => by
    by_cases hw : w = v
    · subst hw; simp
    · rw [Function.update_of_ne hw, ha]
  exact ⟨⟨(Function.update a v b, η), fun w => (h w).trans (h 0).symm, fun e => ⟨h1 e, (h2 e).trans (h 0).symm⟩⟩,
    Function.update_self ..⟩

variable [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)]
  [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem am_rel (hpr : ∀ v, Continuous (pr v)) (hU : IsProPFundamentalGroup p y i t)
    (hE : ∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) : am_K Q i t := by
  intro e c1 c2 hc
  have : ∀ v, CompactSpace (pr v).ker := fun v =>
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (hpr v) : IsClosed ((pr v).ker : Set (B v))).isCompact
  let T : Subgroup ((pr (S.vt e)).ker × (pr (S.vo e)).ker) :=
    ((MulAut.conj (t e)).toMonoidHom.comp ((i _).comp (MonoidHom.snd _ _))).eqLocus ((i _).comp (MonoidHom.fst _ _))
  have hT : IsClosed (T : Set ((pr (S.vt e)).ker × (pr (S.vo e)).ker)) :=
    isClosed_eq ((continuous_const.mul ((hU.1 _).comp continuous_snd)).mul continuous_const)
      ((hU.1 _).comp continuous_fst)
  let m := (pr (S.vt e)).ker.subtype.prodMap (pr (S.vo e)).ker.subtype
  have hm : IsClosed (T.map m : Set (B (S.vt e) × B (S.vo e))) :=
    (hT.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed
  have hy : (y _ (S.ft e), (y _ (S.fo e))⁻¹) ∈ T := by
    change t e * i _ (y _ (S.fo e))⁻¹ * (t e)⁻¹ = i _ (y _ (S.ft e))
    rw [eq_inv_of_mul_eq_one_right (hU.2.1 e), map_inv]
    group
  obtain ⟨⟨d1, d2⟩, hd, he⟩ := Subgroup.topologicalClosure_minimal _
    ((Subgroup.zpowers_le (H := T.map m)).2 ⟨_, hy, rfl⟩) hm (((hE e).2.2.2 _).1 ⟨hc, c1.2⟩)
  obtain rfl : d1 = c1 := Subtype.ext (congrArg Prod.fst he)
  obtain rfl : d2 = c2 := Subtype.ext (congrArg Prod.snd he)
  exact hd

theorem am_main (p : ℕ) [Fact p.Prime] : AmalgamationOfVertexExtensions p := by
  intro hL Γ k n S B _ _ _ _ _ _ pr y Q F _ _ _ _ _ _ i t _ hpr hE hP hU
  have : ∀ v, CompactSpace (pr v).ker := fun v => isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage (hpr v).1 : IsClosed ((pr v).ker : Set (B v))).isCompact
  have hQ : ∀ e, ∀ η ∈ Q e, pr _ η.1 = pr _ η.2 := fun e => (hE e).2.1
  have c0 : ∀ v, Continuous fun x : (∀ v : Fin (S.r + 1), B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) => x.1 v :=
    fun v => (continuous_apply v).comp continuous_fst
  have c1 : ∀ e, Continuous fun x : (∀ v : Fin (S.r + 1), B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) => x.2 e :=
    fun e => (continuous_apply e).comp continuous_snd
  have hc : IsClosed {x | x ∈ am_S pr Q} := by
    change IsClosed ({x : (∀ v, B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) | ∀ v, pr v (x.1 v) = pr 0 (x.1 0)} ∩
      {x : (∀ v, B v) × ∀ e : Fin k, B (S.vt e) × B (S.vo e) | ∀ e, x.2 e ∈ Q e ∧ pr _ (x.2 e).1 = pr 0 (x.1 0)})
    simp only [Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun v => ?_) (isClosed_iInter fun e => IsClosed.and ?_ ?_)
    · exact isClosed_eq ((hpr v).1.comp (c0 v)) ((hpr 0).1.comp (c0 0))
    · exact (hE e).1.preimage (c1 e)
    · exact isClosed_eq ((hpr _).1.comp (continuous_fst.comp (c1 e))) ((hpr 0).1.comp (c0 0))
  have : CompactSpace (am_S pr Q) := isCompact_iff_compactSpace.mp hc.isCompact
  exact am_glue (am_A hQ) hpr hP hU (hL k n S _ y F i t hU) (am_rel (fun v => (hpr v).1) hU hE)
    (fun e => (((hE e).2.2.2 _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))).1) hQ
    (fun v => (c0 v).comp continuous_subtype_val) (fun e => (c1 e).comp continuous_subtype_val)
    (am_A_surj hQ (fun v => (hpr v).2) fun e => (hE e).2.2.1)

end
end AbsoluteGrothendieck.NodalDataConverse
