import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.FundamentalGroup.SystemCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.ConverseIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.HomomorphismCount.InducedSystem

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Cmp Over)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (graphSystem₂ graphSystemRelations ProfiniteVertexGroupsMarked IsProfiniteFundamentalGroup exists_surface_generators_of_graphSystem systemOfGraphMap graphSystemRelations_systemOfGraphMap hom_ext_of_graphSystem)
open AbsoluteGrothendieck.ClosedProPSurfaceNodal (graphWithLegs graphWithLegs_ok two_le_genus_of_stable_legless)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (EdgeExponentCondition SatisfiesGraphRelations)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalHomomorphismCount (exists_tuple_inducing_hom inducingPair_unique_of_normalised)
noncomputable section

theorem fundamentalGroup_signature_of_hyperbolicGroupsExist (hE : HyperbolicPuncturedGroupsExist) : Type_Cut := by
  intro k n S D _ _ _ _ _ _ y α β F _ _ _ _ _ _ i t hn hS hV hU
  subst hn
  obtain ⟨g, α', β', x, r, h1, h2, h3, h4, h5⟩ :=
    exists_surface_generators_of_graphSystem (graphWithLegs_ok S hS) ((graphSystemRelations_ext_iff _).2 (graphSystemRelations_systemOfGraphMap hV hU.2.1))
  have hx : ∀ v, x v = 1 := fun v => (isConj_one_right.1 (h4 v))
  rw [surfaceRelation_eq_of_cusps_eq_one _ _ hx] at h1
  refine ⟨g, α', β', nl F, ⟨h1, fun P _ _ a b ξ hr => ?_⟩, two_le_genus_of_stable_legless S hS h2, h2, fun j => j.elim0⟩
  let Θ : {ψ : F →* P // IsLocallyConstant ψ} → surfaceRelationSolutions₂ g P := fun ψ =>
    ⟨(fun m => ψ.1 (α' m), fun m => ψ.1 (β' m)), by
      rw [← surfaceRelation_eq_of_cusps_eq_one (x := fun c => ψ.1 (nl F c)) _ _ fun j => j.elim0, ← ProfiniteNodalTheorem.VertexGroupPresentation₂.map_surfaceRelator₂, h1, map_one]⟩
  have hΘ : Function.Injective Θ := fun ψ ψ' h => by
    have h' := congrArg Subtype.val h
    obtain ⟨k1, k2⟩ := h5 (ψ.1.eqLocus ψ'.1) (congrFun (congrArg Prod.fst h')) (congrFun (congrArg Prod.snd h'))
      fun v => hx v ▸ one_mem _
    refine Subtype.ext (hom_ext_of_graphSystem hV hU h3 ψ.2 ψ'.2 (fun v => ⟨(k1 v).1, fun c hc => ?_⟩) k2)
    rcases c with f | j
    · exact (k1 v).2 (Sum.inl f) hc
    · exact j.elim0
  obtain ⟨Ω, hΩ⟩ := exists_bijective_surfaceRelationSolutions_prod_systems hE S (graphWithLegs_ok S hS) h2 P
  have hc := (Nat.card_eq_of_bijective _ hΩ).trans (Nat.card_eq_of_bijective _ (systemOfHomAndConj_bijective (P := P) hV hU)).symm
  rw [Nat.card_prod, Nat.card_prod] at hc
  have hb := hΘ.bijective_of_nat_card_le (Nat.eq_of_mul_eq_mul_right Nat.card_pos hc).le
  obtain ⟨ψ, hψ⟩ := hb.2 ⟨(a, b), (surfaceRelation_eq_of_cusps_eq_one _ _ fun j => j.elim0).symm.trans hr⟩
  have h' := congrArg Subtype.val hψ
  refine ⟨ψ.1, ⟨ψ.2, congrFun (congrArg Prod.fst h'), congrFun (congrArg Prod.snd h'), fun j => j.elim0⟩,
    fun ψ' k' => congrArg Subtype.val (hΘ (a₁ := ⟨ψ', k'.1⟩) (Eq.trans (Subtype.ext ?_) hψ.symm))⟩
  exact Prod.ext (funext k'.2.1) (funext k'.2.2.1)

theorem uni_isLevelOfNodalData (hE : HyperbolicPuncturedGroupsExist) (p : ℕ) [Fact p.Prime] : Uni_Cut p := by
  classical
  intro _ F _ _ _ _ _ _ g k α β G hX hW hC hN hx hy P _ _
  let S : NodalGraphShape k 0 := ⟨G.r, G.vx, G.gv, G.nv, G.ev⟩
  have hS : (graphWithLegs S).IsStableConnectedWithLeg := by
    refine ⟨Nat.le_add_left _ _, fun v => (hW.1 v).2.1.trans (Nat.le_succ _), fun A h0 hA v => ?_⟩
    have hA' : ∀ e : Fin k, G.vo e ∈ A ↔ G.vt e ∈ A := hA
    have := hC (fun w _ => if w ∈ A then (1 : ZMod p) else 0)
      (fun v => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e f => by simp only [hA' e]) v 0 1 1
    by_contra hne
    rw [if_neg hne, if_pos h0] at this
    exact zero_ne_one this
  have hT : ∀ τ : graphSystem₂ S P, graphSystemRelations τ ↔ SatisfiesGraphRelations G (fun _ => 1) τ.a τ.b τ.ξ τ.s := fun τ => by
    simp only [SatisfiesGraphRelations, pow_one]
    exact Iff.rfl
  have hO : EdgeExponentCondition G P fun _ => 1 := fun ψ _ e => by
    rw [pow_one, ← hy, ← hy, show _ = (1 : F) from hx e, map_one]
  obtain ⟨Ω, hΩ⟩ := exists_bijective_surfaceRelationSolutions_prod_systems hE S hS hN P
  choose T T0 T1 T2 _ using fun u : surfaceRelationSolutions₂ g P => (hX.2 P _ _ _ u.2).exists
  choose A A' Ξ σ h1 hI using fun u : surfaceRelationSolutions₂ g P × (Fin G.r → P) =>
    exists_tuple_inducing_hom hW hO (T u.1) (T0 u.1) (Fin.cons 1 u.2)
  let Θ : surfaceRelationSolutions₂ g P × (Fin G.r → P) → {τ : graphSystem₂ S P // graphSystemRelations τ} := fun u =>
    ⟨⟨A u, A' u, Ξ u, σ u⟩, (hT _).2 (h1 u)⟩
  have hinj : Function.Injective Θ := by
    intro u u' h
    have h' := congrArg Subtype.val h
    have e1 : A u = A u' := congrArg graphSystem₂.a h'
    have e2 : A' u = A' u' := congrArg graphSystem₂.b h'
    have e3 : Ξ u = Ξ u' := congrArg graphSystem₂.ξ h'
    have e4 : σ u = σ u' := congrArg graphSystem₂.s h'
    have I' := hI u'
    rw [← e1, ← e2, ← e3, ← e4] at I'
    have hu := inducingPair_unique_of_normalised hW hC (T u.1, Fin.cons 1 u.2) (T u'.1, Fin.cons 1 u'.2) (T0 _) (T0 _) rfl rfl (hI u) I'
    have u1 : T u.1 = T u'.1 := congrArg Prod.fst hu
    have u2 : (Fin.cons 1 u.2 : Fin (G.r + 1) → P) = Fin.cons 1 u'.2 := congrArg Prod.snd hu
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun m => ?_) (funext fun m => ?_)))
      (funext fun m => congrFun u2 m.succ)
    · rw [← T1, u1, T1]
    · rw [← T2, u1, T2]
  have := Finite.of_surjective Ω hΩ.2
  have hs := (hinj.bijective_of_nat_card_le (Nat.card_eq_of_bijective _ hΩ).symm.le).2
  intro a a' ξ s h
  obtain ⟨u, hu⟩ := hs ⟨⟨a, a', ξ, s⟩, (hT _).2 h⟩
  have h' := congrArg Subtype.val hu
  obtain rfl : A u = a := congrArg graphSystem₂.a h'
  obtain rfl : A' u = a' := congrArg graphSystem₂.b h'
  obtain rfl : Ξ u = ξ := congrArg graphSystem₂.ξ h'
  obtain rfl : σ u = s := congrArg graphSystem₂.s h'
  exact ⟨(T u.1, Fin.cons 1 u.2), ⟨T0 _, rfl, hI u⟩, fun w hw =>
    inducingPair_unique_of_normalised hW hC w _ hw.1 (T0 _) hw.2.1 rfl hw.2.2 (hI u)⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
