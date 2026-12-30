import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : ℂ ≃+* ℂ} {t : X ≃ X'}
  {O : Subalgebra ℂ C(X, ℂ)} {O' : Subalgebra ℂ C(X', ℂ)}

theorem pathRel_mul (c1 : C1) {x y z : X} {g h : G X} {g' h' : G X'}
    (hg : g ∈ P x y) (rg : Rel τ t O O' x y g g') (rh : Rel τ t O O' y z h h') :
    Rel τ t O O' x z (h * g) (h' * g') := by
  refine ⟨P.mul rh.1 rg.1, ?_⟩
  rintro Y Y' _ _ p p' ψ hc r s hr hs ⟨k, hk, hke⟩
  subst hr hs
  obtain ⟨m, ⟨hm, k1, hk1, hk1e⟩, -⟩ := c1 X Y p hc.l r y g hg
  have h2 : MovesInCover p h m s := ⟨k * k1⁻¹, P.mul hk (P.inv hk1), by
    rw [map_mul, map_inv, hk1e, hke, mul_inv_cancel_right]⟩
  obtain ⟨a, ha, hae⟩ := rg.2 Y Y' p p' ψ hc r m rfl hm ⟨k1, hk1, hk1e⟩
  obtain ⟨b, hb, hbe⟩ := rh.2 Y Y' p p' ψ hc m s hm rfl h2
  exact ⟨b * a, P.mul hb ha, by rw [map_mul, hae, hbe]⟩

open Classical in
def ProfinitePathConjugate (g1 : G1) (hc : ConjugateVarietyPair τ t O O') (x y : X) (g : G X) : G X' :=
  if h : g ∈ P x y then (g1 X X' τ t O O' hc x y g h).exists.choose else 1

theorem profinitePathConjugate_rel (g1 : G1) (hc : ConjugateVarietyPair τ t O O') {x y : X} {g : G X} (h : g ∈ P x y) :
    Rel τ t O O' x y g (ProfinitePathConjugate g1 hc x y g) := by
  rw [ProfinitePathConjugate, dif_pos h]
  exact (g1 X X' τ t O O' hc x y g h).exists.choose_spec

theorem profinitePathConjugate_eq (g1 : G1) (hc : ConjugateVarietyPair τ t O O') {x y : X} {g : G X} {g' : G X'}
    (h : g ∈ P x y) (r : Rel τ t O O' x y g g') : ProfinitePathConjugate g1 hc x y g = g' :=
  (g1 X X' τ t O O' hc x y g h).unique (profinitePathConjugate_rel g1 hc h) r

def PathGroupConjHom (c1 : C1) (g1 : G1) (hc : ConjugateVarietyPair τ t O O') : PathGroupoidUniversalGroup X →* G X' :=
  PathGroupoidUniversalGroup.lift (fun x y p => ProfinitePathConjugate g1 hc x y (cls p))
    (fun x y z p q => by
      rw [cls_trans]
      exact profinitePathConjugate_eq g1 hc (P.mul (cls_mem q) (cls_mem p))
        (pathRel_mul c1 (cls_mem p) (profinitePathConjugate_rel g1 hc (cls_mem p))
          (profinitePathConjugate_rel g1 hc (cls_mem q))))
    (fun x y p q H => by rw [cls_hom H])

def CompletionConjHom (c1 : C1) (g1 : G1) (hc : ConjugateVarietyPair τ t O O') : G X →ₜ* G X' :=
  Hat.lift (PathGroupConjHom c1 g1 hc)

theorem completionConjHom_cls (c1 : C1) (g1 : G1) (hc : ConjugateVarietyPair τ t O O') {x y : X} (p : Path x y) :
    CompletionConjHom c1 g1 hc (cls p) = ProfinitePathConjugate g1 hc x y (cls p) := by
  change Hat.lift _ (Hat.of (discretePathClass p)) = _
  rw [Hat.lift_of, PathGroupConjHom, PathGroupoidUniversalGroup.lift_apply_ucls]
end

theorem galoisSecondImplication_holds : galoisTopologyStatement4 := by
  intro c1 g1 X X' _ _ τ t O O' hc
  refine ⟨CompletionConjHom c1 g1 hc, fun x y g hg => ⟨?_, ?_⟩⟩
  · refine P.ind (S := {g | CompletionConjHom c1 g1 hc g ∈ P (t x) (t y)})
      ((P.closed _ _).preimage (CompletionConjHom c1 g1 hc).continuous) (fun q => ?_) hg
    show CompletionConjHom c1 g1 hc (cls q) ∈ P (t x) (t y)
    rw [completionConjHom_cls]
    exact (profinitePathConjugate_rel g1 hc (cls_mem q)).1
  · rintro Y Y' _ _ p p' ψ hcc r s hr hs ⟨k, hk, hke⟩
    subst hr hs hke
    refine P.ind (S := {k | CompletionConjHom c1 g1 hc (profinitePathMap p k) ∈ profinitePathMap p' '' P (ψ r) (ψ s)})
      (IsClosed.preimage ((CompletionConjHom c1 g1 hc).continuous.comp (profinitePathMap p).continuous)
        ((P.compact _ _).image (profinitePathMap p').continuous).isClosed) (fun q => ?_) hk
    rw [Set.mem_ofPred_eq]
    rw [gmap_cls_eq_cls_map, completionConjHom_cls]
    exact (profinitePathConjugate_rel g1 hc (cls_mem _)).2 Y Y' p p' ψ hcc r s rfl rfl
      ⟨cls q, cls_mem q, gmap_cls_eq_cls_map p q⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
