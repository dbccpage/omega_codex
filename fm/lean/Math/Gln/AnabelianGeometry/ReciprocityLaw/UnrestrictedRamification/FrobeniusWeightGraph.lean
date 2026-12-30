import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.Genus

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.FrobeniusWeight
open AbsoluteGrothendieck AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open NodalSurfaceGroup (nl ActsOnSecondHomologyBy)
open ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open NodalDataConverse (NodalGraphShape Grd)
open ProfiniteSurfaceLocalTheorem (tp)
open NodalCurveGraphOfGroups (ProfiniteInt₂ PreservesVertexGroupsAndFlagPowers padicComponent)

variable {p k : ℕ} {F P : Type} [Group F] [TopologicalSpace F] [Group P] [TopologicalSpace P]
  {q : F →* P}

theorem largestQuotient_top (hq : gr_UP p q) : gr_UP p (q.comp (Subgroup.subtype ⊤)) := by
  let e := Subgroup.topEquiv (G := F)
  refine ⟨hq.1.comp continuous_subtype_val, hq.2.1.comp e.surjective, fun x => (hq.2.2 x).trans
    ⟨fun h V hn ho hi => ?_, fun h V hn ho hi => ?_⟩⟩
  · exact h (V.comap e.symm.toMonoidHom) (hn.comap _) (ho.preimage (continuous_id.subtype_mk _))
      (by rwa [V.index_comap_of_surjective e.symm.surjective])
  · exact h (V.comap e.toMonoidHom) (hn.comap _) (ho.preimage continuous_subtype_val)
      (by rwa [V.index_comap_of_surjective e.surjective])

variable [Fact p.Prime] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]

theorem exists_quotient_graph (odd : p ≠ 2) (hq : gr_UP p q) {S : NodalGraphShape k 0} {A : Grd F S} (hk : 0 < k)
    (hS : HasHyperbolicVertexGroups A.gr (nl F)) (hA : PresAll A.gr) :
    ∃ (g : ℕ) (a b : Fin g → (⊤ : Subgroup P)) (B : Grd P S), SecondMomentDistributions.SurfSys p ⊤ g a b ∧
      B.gr.Good p (nl P) g ∧ (∀ v, B.D v = (A.D v).map q) ∧
      ∀ f, ∃ d ∈ A.D (S.vx f), B.y f = q (d * A.y f * d⁻¹) := by
  obtain ⟨connected, flags⟩ := ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Con F k 0 S A _ rfl hk hS hA
  have (v : Fin (S.r + 1)) : CompactSpace (A.D v) :=
    isCompact_iff_compactSpace.1 (hS.1 v).1.isCompact
  choose D _ _ _ _ _ _ r hr using fun v => gr_up_ex p (A.D v)
  choose i hi using fun v =>
    NodalCurveGraphOfGroups.exists_factor_through_max_proP_quotient (hr v) (proP_of_largest_proL_quotient q hq) (q.comp (A.D v).subtype) (hq.1.comp continuous_subtype_val)
  choose α β c hc using fun v =>
    NodalCurveGraphOfGroups.markSys_proP_quotient_vertexGroup odd (hr v) (hS.1 v).2.2.1 (flags v) (hS.1 v).2.1 (hS.1 v).2.2.2
  let d (v) (f : S.Fa v) : A.D v := c v ((S.ev v).symm f)
  have presents := NodalCurveGraphOfGroups.proP_quotient_universal_property A hq r (fun v => ⟨(hr v).1, (hr v).2.1⟩) i hi d hS.2.1 hA
  obtain ⟨-, g, a, b, surface, good⟩ := (ClosedProPSurfaceNodal.leglessGraphFundamentalGroup_holds p odd k S D _ α β connected fun v =>
    ⟨proP_of_largest_proL_quotient _ (hr v), by simp only [d, Equiv.symm_apply_apply]; exact hc v⟩).2 P i _
      (proP_of_largest_proL_quotient q hq) presents
  refine ⟨g, a, b, _, surface, good, fun v => le_antisymm ?_ ?_,
    fun f => ⟨_, (d _ ⟨f, rfl⟩).2, (hi _).2 _⟩⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (hr v).2.1 x
    exact ⟨x, x.2, ((hi v).2 x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨r v ⟨x, hx⟩, (hi v).2 _⟩

theorem multiplier_eq_exponent (odd : p ≠ 2) {g : ℕ} {α β : Fin g → F} (hg : 2 ≤ g)
    (hF : ProfiniteSurfaceGroupLocal.PreAll α β (nl F)) {G : CuspidalGraphOfGroups F k 0} (hk : 0 < k) (hS : HasHyperbolicVertexGroups G (nl F)) (hG : PresAll G)
    {T : MulAut F} (hT : Continuous T) {u : ProfiniteInt₂} {I : G.Iso G} (h : PreservesVertexGroupsAndFlagPowers G G T u I) :
    ActsOnSecondHomologyBy p (tp α) (tp β) T (padicComponent p u) := by
  obtain ⟨S, A, rfl⟩ := NodalDataConverse.gr_onto G
  obtain ⟨P, _, _, _, _, _, _, q, hq⟩ := gr_up_ex p F
  obtain ⟨g', a, b, B, surface, good, hD, hy⟩ := exists_quotient_graph odd hq hk hS hG
  obtain ⟨T', hT', comm⟩ := gr_up_aut q hq T hT
  refine (((ClosedGroupLevels.ProPQuotientInvariants.nu_num p F g 0 α β _ ⊤ P _ rfl (by omega) hF isOpen_univ
    (largestQuotient_top hq)).2 g' 0 (a ·) (b ·) (nl P) ⟨rfl, surface⟩).2 T T' _ hT hT'
      (fun _ => Iff.rfl) fun x y e => (congrArg q e).trans (comm x)).2 ?_
  obtain ⟨t, vertex, flag⟩ := h
  refine NodalSurfaceGroup.nodal_link_theorem p odd P g' a b k B.gr T' _ ⟨I.σ, I.τ, I.hvx, I.hfl⟩ (proP_of_largest_proL_quotient q hq) surface
    good hT' ⟨fun v => q (t v), fun v x => ?_, fun f => ?_⟩
  · change x ∈ B.D v ↔ (q (t v))⁻¹ * T' x * q (t v) ∈ B.D (I.σ v)
    rw [hD, hD]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (vertex v x).1 hx, by simp [comm]⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨T.symm (t v * y * (t v)⁻¹), (vertex v _).2 (by simpa [mul_assoc] using hy),
        T'.injective (by rw [← comm, T.apply_symm_apply]; simp [e, mul_assoc])⟩
  · obtain ⟨c, hc, power⟩ := flag f
    obtain ⟨d, hd, e⟩ := hy f
    obtain ⟨d', hd', e'⟩ := hy (I.τ f)
    rw [show S.vx (I.τ f) = I.σ (S.vx f) from I.hvx f] at hd'
    refine ⟨_, (hD _).ge ⟨_, mul_mem (mul_mem ((vertex _ d).1 hd) hc) (inv_mem hd'), rfl⟩, ?_⟩
    convert NodalCurveGraphOfGroups.padicPow_of_profinitePow (proP_of_largest_proL_quotient q hq) (NodalCurveGraphOfGroups.profinitePow_map q hq.1 (NodalCurveGraphOfGroups.profinitePow_conj d' power)) using 1
    simp [e, comm, mul_assoc]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.FrobeniusWeight
