import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.RootsOfUnityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CurveGroupSignature
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.ArithmeticGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem curveGroupTypeMarked_of_quotientByCuspInertia (hG : PuncturedLineGroup.GroupProperty) (hM : PuncturedLineGroup.MarkingProperty) (hE : Eps_Cut) (hA : OpenSubgroupHasType) (hC : QuotientByCuspInertia) (hV : Cov_Cut)
    (hD : Dbl_Cut) (hK : OpenCurveCuspQuotient) (hL : CurveSurfaceGroup.Lay_Cut) (hN : Nu_Cut) : CurveGroupTypeMarked := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ n b S ρ ε0 hk hb hρ hε
  classical
  obtain ⟨D, S', hS, hl⟩ := (hL k M).1 S
  have hrh := (hL k M).2 D S' hl
  let y : Fin D.card → k := fun c => D.equivFin.symm c
  have y1 : Function.Injective y := Subtype.val_injective.comp D.equivFin.symm.injective
  have y2 : ∀ a : k, a ∈ D ↔ ∃ c, y c = a := fun a =>
    ⟨fun h => ⟨D.equivFin ⟨a, h⟩, by simp [y]⟩, by rintro ⟨c, rfl⟩; exact (D.equivFin.symm c).2⟩
  have : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, this⟩
  obtain ⟨F0, _, _, _, _, _, _, π, hπ⟩ := hG k (AlgebraicClosure M) _ y
  let ζ : ℕ+ → AlgebraicClosure M := fun l => algebraMap k _ (ε0 l)
  have z1 : PuncturedLineGroup.Sys ζ := ⟨fun l => (hε.1 l).map_of_injective (algebraMap k _).injective,
    fun l l' => by rw [← map_pow, hε.2]⟩
  obtain ⟨ν, z2, z3⟩ := hM k (AlgebraicClosure M) _ y F0 π ζ hk y1 hπ z1
  obtain ⟨U, ρ', u1, u2, u3, u4⟩ := hV k M F0 _ y D S' π hl y2 hπ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen u1).isCompact
  obtain ⟨n', b', b1, b2, b3, b4⟩ := as_list b S S' hb.1 hb.2 hS
  obtain ⟨cb, tb, d1, d2⟩ := hD k M F0 _ y S' π ζ ν U ρ' _ b' y1 (fun V => by
    rw [hl.2.1]
    exact or_congr_right ⟨fun ⟨a, ha, h⟩ => by obtain ⟨c, rfl⟩ := (y2 a).1 ha; exact ⟨c, h⟩,
      fun ⟨c, h⟩ => ⟨_, (y2 _).2 ⟨c, rfl⟩, h⟩⟩) hπ.1 hπ.2.1 z1 z2 u1 u3 ⟨b1, b2⟩
  obtain ⟨g1, α1, β1, x1, t1, t2, t3⟩ := hA F0 0 _ _ _ _ U _ cb tb (by omega) z3 u1 d1
  have h2 := hl.1
  have hpos : 0 < Module.finrank (RatFunc k) M := Module.finrank_pos
  obtain ⟨d, hd⟩ : ∃ d, D.card = d + 2 := ⟨D.card - 2, by omega⟩
  have e1 : Module.finrank (RatFunc k) M * (d + 1) + 2 = 2 * FunctionFieldAdelesRiemannRoch.gen k M + (n + n') := by
    rw [b4, ← hrh, hd]; rfl
  have e2 : 2 * g1 + (n + n') = Module.finrank (RatFunc k) M * (d + 1) + 2 := by
    rw [u2] at t3
    have e3 : ((D.card + 1 : ℕ) : ℤ) = d + 3 := by rw [hd]; push_cast; ring
    rw [e3] at t3
    zify at t3 ⊢
    linarith
  obtain rfl : g1 = FunctionFieldAdelesRiemannRoch.gen k M := by omega
  have e4 : 1 ≤ Module.finrank (RatFunc k) M * (d + 1) := Nat.mul_pos hpos d.succ_pos
  have e5 : 1 ≤ n + n' := by
    obtain ⟨j, -⟩ := d1 0 1
    exact j.pos
  obtain ⟨ε, n1, n2⟩ := hN k M U _ _ α1 β1 x1 b' S' ρ' e5 (by omega) t2 b1 b2 u4.1 u4.2.1
    (fun γ h => (u4.2.2 γ).2 h) (d2 x1 t1)
  obtain rfl : ε = ε0 := funext fun l => (algebraMap k (AlgebraicClosure M)).injective
    (hE k M F0 _ y D S' π ζ ν U ρ' _ b' cb tb x1 ε y1 hl y2 hπ z1 z2 u1 u3 ⟨b1, b2⟩ t1 n1 n2 l)
  obtain ⟨q, q1, q2, q3⟩ := hK k M F U S S' ρ ρ' n n' b' x1 hρ u4 ⟨b1, b2⟩ (b3 ▸ hb) (d2 x1 t1)
  refine ⟨_, _, _, hC U F _ n n' α1 β1 x1 q t2 q2, b3 ▸ q3, fun c => ?_⟩
  obtain ⟨γ, g1, g2⟩ := n2 (Fin.castAdd n' c)
  exact ⟨γ, congrFun b3 c ▸ g1, q1 γ ▸ q.map_isConj g2⟩

theorem as_nu_conj {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] {V : Place k M} {ε : ℕ+ → k}
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) {γ γ' : GaM M} (h : NuA ε V γ) (h' : NuA ε V γ') : IsConj γ γ' := by
  obtain ⟨O, h1, h2⟩ := h
  obtain ⟨O', h3, h4⟩ := h'
  obtain ⟨g, hg⟩ := as_conj h1.1 h3.1
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  refine isConj_iff.2 ⟨g, ?_⟩
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := (g * γ * g⁻¹)⁻¹ * γ')) (fun h => hne (inv_mul_eq_one.1 (Eq.symm h)))
  refine hN ?_ rfl
  have : Finite (GaM M ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have : DiscreteTopology (GaM M ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  let m : ℕ+ := ⟨N.toSubgroup.index, Nat.card_pos⟩
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) m.pos
  have key := as_pow hε h3 h4 (inertia_conj_of_valuationSubring_iff h1 h3.1 hg) (QuotientGroup.mk' N.toSubgroup)
    ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) m 1 pow_card_eq_one' ht hr (by
      obtain ⟨r, rfl⟩ := g.surjective r
      show g (γ (g.symm (g r))) = _
      rw [g.symm_apply_apply, h2 t m r ht (g.injective (by rw [map_pow, hr, AlgEquiv.commutes])), map_mul,
        AlgEquiv.commutes, pow_one, ← IsScalarTower.algebraMap_apply])
  rw [pow_one] at key
  exact QuotientGroup.eq.1 key

theorem curveGroupIffMarkedExtension_of_typeMarked (p : ℕ) [Fact p.Prime] (h2 : IsGaloisGroupUnramifiedOutside p) (hT : CurveGroupTypeMarked) (hM : BranchCycleArgument p) (hQ : PuncturedLineGroup.CurveQuotientField p)
    (hC : PuncturedLineGroup.LocalTheoremConverse p) : MarkedExtensionIsCurveGroupIff p := by
  intro hp Γ E _ _ _ _ _ _ π g n x h1 h2' h3 h4 h5
  constructor
  · rintro ⟨α, β, x', hx, h⟩
    obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩, hP⟩ :=
      h2 hp Γ E π g n α β x' h1 h2' h3 h4 h5 h.1 h.2.1 h.2.2
    exact ⟨M, _, _, inferInstance, _, inferInstance, b, S, ρ, a, ε, Φ, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13,
      fun c => (q14 c).imp fun γ hγ => ⟨hγ.1, hγ.2.trans (hx c).symm⟩⟩, hP⟩
  · rintro ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW, hP, hF⟩
    have := TowerChain.as_cpt p h2'
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ := hW
    subst q1
    obtain ⟨α, β, x', t1, -, t4⟩ := hT (Qb p) M π.ker n b S ρ ε (as_card p) ⟨q2, q3⟩
      ⟨q4, q5, fun γ => ⟨hF trivial γ, q6 γ⟩⟩ q13
    have hW' : IsQuotW p π.ker.subtype π x' _ M b S ρ a ε Φ :=
      ⟨rfl, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, t4⟩
    have hE : IsQuotE p π.ker.subtype π x' _ True := ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, hW', hP, hF⟩
    have hm := hM Γ E π M _ n x' b S ρ a ε Φ hW'
    obtain ⟨KK, _, _, ac, hA⟩ := hQ Γ E π _ n x' True h2' hE
    refine ⟨α, β, x', fun c => ?_, t1, hm, (hC hp Γ E π _ n α β x' KK ac h1 h2' h3 h4 h5 t1 hm hA).2⟩
    obtain ⟨γ, g1, g2⟩ := q14 c
    obtain ⟨γ', g3, g4⟩ := t4 c
    exact (g2.symm.trans (ρ.map_isConj (as_nu_conj q13 g1 g3))).trans g4

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
