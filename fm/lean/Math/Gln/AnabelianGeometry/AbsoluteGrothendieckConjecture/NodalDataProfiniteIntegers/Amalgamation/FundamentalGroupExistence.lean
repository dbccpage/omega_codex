import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.PathsFiniteImages

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over lm_cmp freeGroup_lift_conj_path map_freeGroup_lift_eq_lift_comp edge_relation_conj exists_perm_subgroup_mulEquiv_cayley)
noncomputable section

section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] (y : ∀ v : Fin (S.r + 1), S.Fa v → D v)

structure graphOfGroupsFiniteImage₂ where
  m : ℕ
  H : Subgroup (Equiv.Perm (Fin m))
  φ : ∀ v : Fin (S.r + 1), D v →* H
  s : Fin k → H
  hφ : ∀ v : Fin (S.r + 1), IsLocallyConstant (φ v)
  hc : Cmp y φ s
variable {y}
def graphOfGroupsFiniteImage₂.P (c : graphOfGroupsFiniteImage₂ y) : Type := c.H
instance (c : graphOfGroupsFiniteImage₂ y) : Group c.P := inferInstanceAs (Group c.H)
instance (c : graphOfGroupsFiniteImage₂ y) : Finite c.P := inferInstanceAs (Finite c.H)
instance (c : graphOfGroupsFiniteImage₂ y) : TopologicalSpace c.P := ⊥
instance (c : graphOfGroupsFiniteImage₂ y) : DiscreteTopology c.P := ⟨rfl⟩
instance (c : graphOfGroupsFiniteImage₂ y) : IsTopologicalGroup c.P where
end

theorem profiniteFundamentalGroupExists_holds : ProfiniteFundamentalGroupExists := by
  intro k n S D _ _ _ _ _ _ y hS
  obtain ⟨w, hw0, hw⟩ := freeGroup_lift_conj_path S hS
  let L := ∀ c : graphOfGroupsFiniteImage₂ y, c.P
  let φ0 : ∀ v, D v →* L := fun v => MonoidHom.pi fun c => c.φ v
  let s0 : Fin k → L := fun e c => c.s e
  let q0 : Fin (S.r + 1) → L := fun v => FreeGroup.lift s0 (w v)
  let i0 : ∀ v, D v →* L := fun v => (MulAut.conj (q0 v)).toMonoidHom.comp (φ0 v)
  have hi0 : ∀ v d, i0 v d = q0 v * φ0 v d * (q0 v)⁻¹ := fun _ _ => rfl
  let t0 : Fin k → L := fun e => q0 (S.vt e) * s0 e * (q0 (S.vo e))⁻¹
  let X : Set L := (⋃ v, Set.range (i0 v)) ∪ Set.range t0
  let F : Subgroup L := (Subgroup.closure X).topologicalClosure
  have hX : ∀ x ∈ X, x ∈ F := fun x hx => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have : CompactSpace F := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  let i : ∀ v, D v →* F := fun v => (i0 v).codRestrict F fun d => hX _ (Or.inl (Set.mem_iUnion.2 ⟨v, d, rfl⟩))
  let t : Fin k → F := fun e => ⟨t0 e, hX _ (Or.inr ⟨e, rfl⟩)⟩
  have hc0 : Cmp y φ0 s0 := fun e => funext fun c => c.hc e
  have hq0 : q0 0 = 1 := by simp only [q0, hw0, map_one]
  have ht : ∀ v, FreeGroup.lift t (w v) = 1 := fun v => Subtype.ext (by
    have := map_freeGroup_lift_eq_lift_comp F.subtype t (w v)
    refine this.trans ((hw v L s0 q0).trans ?_)
    rw [hq0, one_mul]
    exact mul_inv_cancel _)
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i, t,
    fun v => ?_, fun e => Subtype.ext ?_,
    fun P _ _ φ s hφ hc => existsUnique_of_exists_of_unique ?_ ?_⟩
  · exact ((continuous_const.mul (continuous_pi fun c => IsLocallyConstant.continuous (Y := c.P) (c.hφ v))).mul continuous_const).subtype_mk _
  · change t0 e * i0 _ _ * (t0 e)⁻¹ * i0 _ _ = 1
    exact edge_relation_conj _ _ _ _ _ (hc0 e)
  · obtain ⟨m, H, ⟨ε⟩⟩ := exists_perm_subgroup_mulEquiv_cayley P
    let c : graphOfGroupsFiniteImage₂ y := ⟨m, H, fun v => ε.toMonoidHom.comp (φ v), fun e => ε (s e),
      fun v => (hφ v).comp ε, lm_cmp y ε.toMonoidHom φ s hc⟩
    let r : L →* P := ε.symm.toMonoidHom.comp (Pi.evalMonoidHom _ c)
    have r1 : ∀ v d, r (φ0 v d) = φ v d := fun v d => ε.symm_apply_apply _
    have r2 : ∀ e, r (s0 e) = s e := fun e => ε.symm_apply_apply _
    refine ⟨(r.comp F.subtype, fun v => r (q0 v)), ?_, by simp only [hq0, map_one], fun v d => ?_, fun e => ?_⟩
    · exact ((IsLocallyConstant.iff_continuous (fun x : F => x.1 c)).2
        ((continuous_apply c).comp continuous_subtype_val)).comp ε.symm
    · change r (i0 v d) = _
      rw [hi0, map_mul, map_mul, map_inv, r1]
    · change r (t0 e) = _
      exact (map_mul r _ _).trans (by rw [map_mul, map_inv, r2])
  · have hq : ∀ a : (F →* P) × (Fin (S.r + 1) → P), a.2 0 = 1 → Over i t φ s a.1 a.2 → ∀ v,
        a.2 v = FreeGroup.lift s (w v) := fun a a1 a2 v => by
      have h1 := map_freeGroup_lift_eq_lift_comp a.1 t (w v)
      rw [ht, map_one, funext a2.2, hw, a1, one_mul] at h1
      exact (eq_of_mul_inv_eq_one h1.symm).symm
    rintro a b ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    have e1 : a.2 = b.2 := funext fun v => (hq a a1 a2 v).trans (hq b b1 b2 v).symm
    refine Prod.ext (MonoidHom.ext fun x => ?_) e1
    have hcl : IsClosed ((a.1.eqLocus b.1).map F.subtype : Set L) := by
      rw [Subgroup.coe_map]
      refine (IsClosed.isCompact ?_).image continuous_subtype_val |>.isClosed
      exact ⟨(a0.prodMk b0) {z : P × P | z.1 = z.2}ᶜ⟩
    have hle : F ≤ (a.1.eqLocus b.1).map F.subtype := by
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hcl
      rintro _ (hx | ⟨e, rfl⟩)
      · obtain ⟨v, d, rfl⟩ := Set.mem_iUnion.1 hx
        exact ⟨i v d, by change a.1 _ = b.1 _; rw [a2.1, b2.1, e1], rfl⟩
      · exact ⟨t e, by change a.1 _ = b.1 _; rw [a2.2, b2.2, e1], rfl⟩
    obtain ⟨z, hz, e2⟩ := hle x.2
    rw [← show z = x from Subtype.ext e2]
    exact hz

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
