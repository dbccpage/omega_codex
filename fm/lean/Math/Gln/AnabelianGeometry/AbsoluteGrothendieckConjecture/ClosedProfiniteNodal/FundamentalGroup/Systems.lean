import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsAndMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.GraphWithLegs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ClosedProPSurfaceNodal (graphWithLegs graphWithLegs_leg_eq_last graphWithLegs_ev_symm_inl)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v) {P : Type} [Group P]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (i : ∀ v : Fin (S.r + 1), D v →* F)
  (t : Fin k → F)

def conjVertexHom (ψ : F →* P) (q : Fin (S.r + 1) → P) (v : Fin (S.r + 1)) : D v →* P :=
  (MulAut.conj (q v)⁻¹).toMonoidHom.comp (ψ.comp (i v))
def conjEdgeElement₂ (ψ : F →* P) (q : Fin (S.r + 1) → P) (e : Fin k) : P := (q (S.vt e))⁻¹ * ψ (t e) * q (S.vo e)
def systemOfHomAndConj (ψ : F →* P) (q : Fin S.r → P) : graphSystem₂ S P :=
  systemOfGraphMap y α β (conjVertexHom i ψ (Fin.cons 1 q)) (conjEdgeElement₂ t ψ (Fin.cons 1 q))

theorem conjVertexHom_apply (ψ : F →* P) (q : Fin (S.r + 1) → P) (v : Fin (S.r + 1)) (d : D v) :
    conjVertexHom i ψ q v d = (q v)⁻¹ * ψ (i v d) * q v := by simp [conjVertexHom]

variable {y α β i t}
theorem over_conjVertexHom (ψ : F →* P) (q : Fin (S.r + 1) → P) : Over i t (conjVertexHom i ψ q) (conjEdgeElement₂ t ψ q) ψ q :=
  ⟨fun v d => by rw [conjVertexHom_apply]; group, fun e => by rw [conjEdgeElement₂]; group⟩

theorem conjVertexHom_conjEdgeElement_compatible (hU : IsProfiniteFundamentalGroup y i t) (ψ : F →* P) (q : Fin (S.r + 1) → P) : Cmp y (conjVertexHom i ψ q) (conjEdgeElement₂ t ψ q) := fun e => by
  simp only [conjVertexHom_apply, conjEdgeElement₂]
  rw [eq_inv_of_mul_eq_one_right (hU.2.1 e)]
  simp only [map_mul, map_inv]
  group

theorem isLocallyConstant_conjVertexHom (hU : IsProfiniteFundamentalGroup y i t) {ψ : F →* P} (h : IsLocallyConstant ψ) (q : Fin (S.r + 1) → P) (v : Fin (S.r + 1)) :
    IsLocallyConstant (conjVertexHom i ψ q v) := (h.comp_continuous (hU.1 v)).comp (MulAut.conj (q v)⁻¹)

theorem systemOfHomAndConj_bijective (hV : ProfiniteVertexGroupsMarked y α β) (hU : IsProfiniteFundamentalGroup y i t) [Finite P] :
    Function.Bijective fun u : {ψ : F →* P // IsLocallyConstant ψ} × (Fin S.r → P) =>
      (⟨systemOfHomAndConj y α β i t u.1.1 u.2, graphSystemRelations_systemOfGraphMap hV (conjVertexHom_conjEdgeElement_compatible hU _ _)⟩ : {τ : graphSystem₂ S P // graphSystemRelations τ}) := by
  constructor
  · rintro ⟨⟨ψ, h⟩, q⟩ ⟨⟨ψ', h'⟩, q'⟩ e
    have e0 : systemOfHomAndConj y α β i t ψ q = systemOfHomAndConj y α β i t ψ' q' := congrArg Subtype.val e
    have e1 : conjVertexHom i ψ (Fin.cons 1 q) = conjVertexHom i ψ' (Fin.cons 1 q') := funext fun v =>
      vertexGroup_hom_ext_of_isLocallyConstant hV v (isLocallyConstant_conjVertexHom hU h _ v) (isLocallyConstant_conjVertexHom hU h' _ v) (congrFun (congrFun (congrArg graphSystem₂.a e0) v))
        (congrFun (congrFun (congrArg graphSystem₂.b e0) v)) fun b => by
          obtain ⟨b, rfl⟩ := b
          exact congrFun (congrArg graphSystem₂.ξ e0) b
    have e2 : conjEdgeElement₂ t ψ (Fin.cons 1 q) = conjEdgeElement₂ t ψ' (Fin.cons 1 q') := congrArg graphSystem₂.s e0
    have o' := over_conjVertexHom (i := i) (t := t) ψ' (Fin.cons 1 q')
    rw [← e1, ← e2] at o'
    have k0 := (hU.2.2 P _ _ (isLocallyConstant_conjVertexHom hU h _) (conjVertexHom_conjEdgeElement_compatible hU ψ (Fin.cons 1 q))).unique (y₁ := (ψ, _)) (y₂ := (ψ', _))
      ⟨h, rfl, over_conjVertexHom ψ _⟩ ⟨h', rfl, o'⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst k0)) (funext fun j => congrFun (congrArg Prod.snd k0) j.succ)
  · rintro ⟨τ, h⟩
    obtain ⟨φ, l1, l2, l3⟩ := exists_graphMap_of_graphSystemRelations hV τ h
    obtain ⟨⟨ψ, q⟩, m1, m2, m3, m4⟩ := (hU.2.2 P φ τ.s l1 l2).exists
    have hq : (Fin.cons 1 (Fin.tail q) : Fin (S.r + 1) → P) = q := by
      rw [← show q 0 = 1 from m2, Fin.cons_self_tail]
    refine ⟨(⟨ψ, m1⟩, Fin.tail q), Subtype.ext ?_⟩
    have e1 : conjVertexHom i ψ q = φ := funext fun v => MonoidHom.ext fun d => by rw [conjVertexHom_apply, m3 v d]; group
    have e2 : conjEdgeElement₂ t ψ q = τ.s := funext fun e => by rw [conjEdgeElement₂, m4 e]; group
    change systemOfHomAndConj y α β i t ψ (Fin.tail q) = τ
    rw [systemOfHomAndConj, hq, e1, e2, l3]
end

variable {k : ℕ} {S : NodalGraphShape k 0} {P : Type} [Group P]
def systemExtendTrivialLegs (τ : graphSystem₂ S P) : graphSystem₂ (graphWithLegs S) P :=
  ⟨τ.a, τ.b, Sum.elim (fun f : Fin k × Bool => τ.ξ (Sum.inl f)) fun _ => 1, τ.s⟩
def systemForgetLegs (τ : graphSystem₂ (graphWithLegs S) P) : graphSystem₂ S P :=
  ⟨τ.a, τ.b, Sum.elim (fun f : Fin k × Bool => τ.ξ (Sum.inl f)) fun _ => 1, τ.s⟩

theorem systemForgetLegs_systemExtendTrivialLegs (τ : graphSystem₂ S P) : systemForgetLegs (systemExtendTrivialLegs τ) = τ :=
  graphSystem₂.ext rfl rfl (funext fun b => by
    rcases b with f | j
    · rfl
    · exact j.elim0) rfl

theorem system_ext_res_of_trivial_legs (τ : graphSystem₂ (graphWithLegs S) P) (h : ∀ v : Fin (S.r + 1), τ.ξ (Sum.inr v) = 1) : systemExtendTrivialLegs (systemForgetLegs τ) = τ :=
  graphSystem₂.ext rfl rfl (funext fun b => by
    rcases b with f | j
    · rfl
    · exact (h j).symm) rfl

theorem graphSystemRelations_ext_iff (τ : graphSystem₂ S P) : graphSystemRelations (systemExtendTrivialLegs τ) ↔ graphSystemRelations τ := by
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  have h1 : (graphWithLegs S).ev v (Fin.last (S.nv v)) = ⟨Sum.inr v, rfl⟩ := by
    rw [← graphWithLegs_leg_eq_last, Equiv.apply_symm_apply]
  have h2 : ∀ j : Fin (S.nv v), (systemExtendTrivialLegs τ).ξ ((graphWithLegs S).ev v j.castSucc).1 = τ.ξ (S.ev v j).1 := fun j => by
    obtain ⟨⟨b, hb⟩, rfl⟩ := (S.ev v).symm.surjective j
    rcases b with f | j
    · rw [← graphWithLegs_ev_symm_inl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · exact j.elim0
  have h3 : (List.ofFn fun j : Fin (S.nv v + 1) => (systemExtendTrivialLegs τ).ξ ((graphWithLegs S).ev v j).1).prod =
      (List.ofFn fun j : Fin (S.nv v) => τ.ξ (S.ev v j).1).prod := by
    rw [List.ofFn_succ', List.prod_concat, h1]
    simp only [h2]
    exact mul_one _
  unfold rel
  exact iff_of_eq (congrArg (fun w => _ * w = 1) h3)

theorem surfaceRelation_eq_of_cusps_eq_one {g m : ℕ} (a b : Fin g → P) {x : Fin m → P} (h : ∀ j : Fin m, x j = 1) :
    rel a b x = rel a b (nl P) := by
  rw [funext h]
  simp [rel]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
