import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerProperty_of_faithful_stable_subfield (hA : RatioFieldUnionStableFaithful p) (hB : FaithfulStableSubfieldEqTop p) : TowerProperty p := by
  intro X A T _ hF hg z
  obtain ⟨R, h1, h2, h3⟩ := hA X A T hF
  have := hB X A T R hF hg h2 h3
  exact (h1 z).1 (this ▸ IntermediateField.mem_top)

theorem curveGivesTower_of_towerProperty (h0 : CurveSectionGivesTower p) (hT : TowerProperty p) : CurveStatement p := by
  intro X A M _ _ _ _ _ b S π ε s ac hg h1 h2 h3 h4 h5 h6
  obtain ⟨T, j, _, k1, k2, k3, k4⟩ := h0 X A M b S π ε s ac h1 h2 h3 h4 h5 h6
  exact ⟨T, j, ⟨k1.1, hT X A T k1 (k2 ▸ hg), k1.2.1, k1.2.2⟩, k3, k4⟩

theorem br_of_full (hZ : Zen_Cut p) {X : Ctx p} {A : Arith X} (T : Pre A) (hF : T.Full) : T.Br := by
  let c : Fin X.n := ⟨0, X.hyp.2.1.1⟩
  obtain ⟨O, hO, -⟩ := hF.2.2.1 c 1
  refine ⟨O, X.x c, (hZ X).1 c, (hO _).2 ?_⟩
  simpa using GM.mem_procyclic_self₃ (X.x c)

theorem tower_action_eq_act_inl {X : Ctx p} {A : Arith X} (T : Pre0 A) {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0.a, dif_pos h]

theorem rel_semidirectProduct_arith {X X' : Ctx p} (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (d : X.F) :
    Rel (A := A) (A' := A') σ φ (SemidirectProduct.inl d) (SemidirectProduct.inl (φ d)) := by
  refine ⟨by simp, fun y => by simp⟩

theorem cuspTowerTransport_of_towerTransport (h : In p) (hZ : Zen_Cut p) (hT : TowerTransport p) (hU : Uniqueness₂ p) (hR : TowerRigidity p) :
    CuspTowerTransport p := by
  intro X X' A A' σ φ T T' c0 hn hc hF hF' hφ hK hG
  obtain ⟨T1, ψ, k1, -, k3, k4, -, k6, k7⟩ := hT X X' A A' σ φ T hφ hK hG
  obtain ⟨θ, hθ⟩ := hU X' A' T1 T' (h.s8 X' A' c0 hn hc).2.1 (k6 hF.2.1) (k7 (br_of_full hZ T hF)) hF'.2.1
    (br_of_full hZ T' hF')
  have m : ∀ e : ArithSemidirectProduct₂ A, e ∈ T.E := fun e => hF.1 ▸ Subgroup.mem_top e
  have m' : ∀ e : ArithSemidirectProduct₂ A', e ∈ T'.E := fun e => hF'.1 ▸ Subgroup.mem_top e
  let g : T.KK ≃+* T'.KK := ψ.trans θ.toRingEquiv
  have key : ∀ (e : T.E) (e' : T'.E), Rel σ φ (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') → ∀ z : T.KK,
      g (T.act e z) = T'.act e' (g z) := by
    intro e e' hr z
    have h1 : (e' : ArithSemidirectProduct₂ A') ∈ T1.E := (k3 _).2 ⟨e, e.2, hr⟩
    show θ (ψ (T.act e z)) = T'.act e' (θ (ψ z))
    rw [← k4 e ⟨_, h1⟩ hr, hθ ⟨_, h1⟩ e' rfl]
  have hs : Semi p σ g := fun s => by
    show θ (ψ _) = _
    rw [k1 s, θ.commutes]
  have ha : ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z) := fun d z => by
    rw [tower_action_eq_act_inl T.toPre0 (m _), tower_action_eq_act_inl T'.toPre0 (m' _)]
    exact key ⟨_, m _⟩ ⟨_, m' _⟩ (rel_semidirectProduct_arith A A' σ φ d) z
  refine ⟨g, ⟨hs, ha⟩, fun g' hs' ha' => ?_, key⟩
  let η : T'.KK ≃ₐ[Qb p] T'.KK := AlgEquiv.ofRingEquiv (f := g.symm.trans g') fun s => by
    obtain ⟨s, rfl⟩ := σ.surjective s
    show g' (g.symm _) = _
    rw [← hs s, g.symm_apply_apply, hs', hs]
  have hη := hR X' A' T' η hF'.2.1 fun d _ z => by
    obtain ⟨d, rfl⟩ := φ.surjective d
    obtain ⟨z, rfl⟩ := g.surjective z
    show g' (g.symm _) = T'.a _ (g' (g.symm _))
    rw [← ha, g.symm_apply_apply, g.symm_apply_apply, ha']
  ext z
  have := hη (g z)
  change g' (g.symm (g z)) = _ at this
  rwa [g.symm_apply_apply] at this

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
