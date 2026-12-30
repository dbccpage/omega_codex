import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.PathsFiniteImages

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_paths_freeGroup_lift_conj {k : ℕ} (S : NodalGraphShape k 0) (hS : IsStableConnectedLegless S) : ∃ w : Fin (S.r + 1) → FreeGroup (Fin k), w 0 = 1 ∧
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

theorem exists_proP_fundamentalGroup {k : ℕ} (S : NodalGraphShape k 0) (D : Fin (S.r + 1) → Type) [∀ v : Fin (S.r + 1), Group (D v)] [∀ v : Fin (S.r + 1), TopologicalSpace (D v)]
    [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)] (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (hS : IsStableConnectedLegless S) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F),
      ProP p F ∧ IsProPFundamentalGroup p y i t := by
  obtain ⟨w, hw0, hw⟩ := exists_paths_freeGroup_lift_conj S hS
  let L := ∀ c : GraphOfGroupsFiniteImage p y, c.P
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
    ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p (proP_pi_of_isPGroup _ fun c => c.hp) F, fun v => ?_, fun e => Subtype.ext ?_,
    fun P _ _ hP φ s hφ hc => existsUnique_of_exists_of_unique ?_ ?_⟩
  · exact ((continuous_const.mul (continuous_pi fun c => IsLocallyConstant.continuous (Y := c.P) (c.hφ v))).mul continuous_const).subtype_mk _
  · change t0 e * i0 _ _ * (t0 e)⁻¹ * i0 _ _ = 1
    exact edge_relation_conj _ _ _ _ _ (hc0 e)
  · obtain ⟨m, H, ⟨ε⟩⟩ := exists_perm_subgroup_mulEquiv_cayley P
    let c : GraphOfGroupsFiniteImage p y := ⟨m, H, fun v => ε.toMonoidHom.comp (φ v), fun e => ε (s e), hP.of_equiv ε,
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
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
