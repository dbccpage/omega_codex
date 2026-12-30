import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Azumaya
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Irreducible

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

omit [IsTopologicalGroup T] in
theorem TraceFamily.exists_order (F : TraceFamily ρ T) :
    ∃ (O : Type) (_ : Monoid O), Nonempty (F.Order O) := by
  obtain ⟨P⟩ := F.nonempty_planeRepresentation
  have := Azumaya.isAddTorsionFree_matrix (Index n) (Iwasawa p (PlaneGroup p))
  obtain ⟨t, ht⟩ := Azumaya.exists_trace P
  obtain ⟨r, hr⟩ := Saturation.exists_rep p (MulAut.conjNormal (G := G)) (Restriction.kernelRep P)
  exact ⟨Azumaya.Saturated P, inferInstance, ⟨{
    of := Saturation.of _ _ _
    act := Saturation.act _ _ _
    act_of := Saturation.act_of _ _ _
    trace := t
    isTrace := Azumaya.isTrace ht
    trace_of := ht.apply_of
    trace_act := Azumaya.trace_act ht
    discriminant := Azumaya.discriminant ht hr F.isIrreducible
    rep := r
    trace_rep := Azumaya.trace_rep ht hr
    symmetry := fun _ _ _ _ => Azumaya.symmetry hr
    involution := Azumaya.involution ht hr }⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Metabelian
