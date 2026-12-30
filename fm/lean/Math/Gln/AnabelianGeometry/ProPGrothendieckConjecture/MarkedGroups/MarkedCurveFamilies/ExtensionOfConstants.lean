import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedFieldGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FixedBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.FieldOfDefinition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {I N : Type} [Field N]
theorem isCurveWithLiftedAction_of_specialization (Φ : I → N → N) (κ : I → MulAut Y.Q) (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (i : N →+* k) (n : ℕ) (u : Fin n → Ω)
    (tb : IsTranscendenceBasis k u) (h0 : IsCurveWithLiftedAction Φ κ ((algebraMap k Ω).comp i) fun _ => True) : IsCurveWithLiftedAction Φ κ i fun _ => True := by
  classical
  obtain ⟨T, B, C, fl, gB, H⟩ := h0
  obtain ⟨x, D, x1, -, -, -, x2⟩ := smallDegreeCoordinate_holds Ω _ Y.g ∅ fl.1 Set.finite_empty
  have Eo := openImage_eo_holds p Y Ω T fl x D ⟨x1, fun P u n l z m => (x2 P u n l).2.2 z m⟩
  obtain ⟨y, hy⟩ := oneFibre_GP_holds k Ω n u ((D ∪ Finset.image₂ (· - ·) D D).erase 0) tb (Finset.notMem_erase _ _)
  obtain ⟨O, π, rs, ry, rc⟩ := oneFibre_LX_holds k Ω n u (CoordinateIntegralClosure k u).toSubring y.toRingHom tb.1 tb.isAlgebraic_field (fun _ => Iff.rfl) fun z a e => (congrArg y (Subtype.ext e)).trans (y.commutes a)
  have un : ∀ b ∈ D ∪ Finset.image₂ (· - ·) D D, b ≠ 0 → O.valuation b = 1 := fun b m n => by
    obtain ⟨v, w, e, v0, w0⟩ := hy b (Finset.mem_erase.2 ⟨n, m⟩)
    have o : ∀ v : CoordinateIntegralClosure k u, y v ≠ 0 → O.valuation v.1 = 1 := fun v h => ((O.valuation_le_one_iff _).2 (ry v).1).eq_of_not_lt fun l => h ((ry v).2.symm.trans ((rs.ker _ (ry v).1).2 l))
    have := congrArg O.valuation e
    rwa [map_mul, o v v0, o w w0, mul_one] at this
  have mD : ∀ b ∈ D, b ∈ O := fun b m => (eq_or_ne b 0).elim (· ▸ zero_mem _) fun n => (O.valuation_le_one_iff _).1 (un b (Finset.mem_union_left _ m) n).le
  obtain ⟨R, U, r, uq, rr, rk, f0, ra⟩ := openImage_gt_holds p Y Ω T fl k O π x rs x.2 D Eo mD fun a m b m' e => by_contra fun n =>
    ((residue_eq_iff_valuation_sub_lt_one₃ rs (mD a m) (mD b m')).1 e).ne (un _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem m m')) (sub_ne_zero.2 n))
  have : CharZero U.KK := charZero_of_injective_algebraMap (algebraMap k _).injective
  have kd : ∀ d, PreservesValuationSubring₃ (T.af d) R := fun d => kp_of_unique_gs (T.af d) id (T.lin.1 d) (fun _ => Iff.rfl) ((tower_mem_fixedField_top_iff T _).1 x.2 d) uq
  obtain ⟨B0, g0, -⟩ := liftsDifferByInner_holds p k Y.Q (tp Y.a) (tp Y.b) U
  have lf : ∀ b : B0, ∃ w ∈ R, r w = b ∧ w ∈ adjoin Ω (B : Set T.KK) := fun b => by
    obtain ⟨z, z1, z2⟩ := rr.sur b
    obtain ⟨w, w1, w2, w3⟩ := exists_fixed_lift_of_fixed_residue T.lin.2 rr ⊤ z fun d _ => ⟨(kd d z).2 z1, by rw [ra d z z1, z2, (tower_mem_fixedField_top_iff U _).1 (g0 ▸ subset_adjoin _ _ b.2) d]⟩
    exact ⟨w, w1, w2.trans z2, gB.ge ((tower_mem_fixedField_top_iff T w).2 fun d => w3 d trivial)⟩
  choose l l1 l2 l3 using lf
  choose f hf using fun b => exists_finset_fixing_of_mem_adjoin _ (l3 b)
  obtain ⟨g, hg⟩ := exists_finset_fixing_of_mem_adjoin _ (gB.ge x.2)
  obtain ⟨c, hc⟩ := rc (C ∪ (g ∪ Finset.univ.biUnion f))
  refine ⟨U, B0, c, f0, g0, fun σ e _ h1 h2 => ?_⟩
  obtain ⟨s, s1, -, s2, s3⟩ := hc σ h1
  obtain ⟨τ, o⟩ := H s e trivial (fun z m => s2 z (Finset.mem_union_left _ m)) fun z => (s1 _).trans (congrArg _ (h2 z))
  have fx : ∀ a ∈ g ∪ Finset.univ.biUnion f, τ (algebraMap Ω _ a) = algebraMap Ω _ a := fun a m => (o.1 a).trans (congrArg _ (s2 a (Finset.mem_union_right _ m)))
  have k2 := kp_of_unique_gs τ s o.1 s3 (hg τ.toRingHom (fun a m => fx a (Finset.mem_union_left _ m)) o.2.2) uq
  have pc : ∀ a, algebraMap k Ω a ∈ O ∧ π (algebraMap k Ω a) = a := fun a => ⟨(ry (algebraMap k (CoordinateIntegralClosure k u) a)).1, (ry (algebraMap k (CoordinateIntegralClosure k u) a)).2.trans (y.commutes a)⟩
  obtain ⟨τ0, t0⟩ := exists_residue_ringAut_of_preserves rr τ k2
  refine ⟨τ0, fun a => ?_, fun d w => ?_, fun b m => ?_⟩
  · have := t0 _ ((((uq R).2 rfl).1 _).2 (pc a).1)
    rwa [o.1, s1, rk _ (pc _).1, rk _ (pc _).1, (pc _).2, (pc _).2] at this
  · obtain ⟨z, m, rfl⟩ := rr.sur w
    rw [← ra d z m, t0 _ ((kd d z).2 m), t0 _ m, o.2.1, ra _ _ ((k2 z).2 m)]
  · have := t0 _ (l1 ⟨b, m⟩)
    rwa [show τ (l ⟨b, m⟩) = _ from hf _ τ.toRingHom (fun a h => fx a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h⟩))) o.2.2, l2] at this
theorem isCurveWithLiftedAction_extend_constants {K : Type} [Field K] [Algebra K N] (t : Set N) [Algebra.IsAlgebraic (adjoin K t) N] (Φ : I → N → N) (κ : I → MulAut Y.Q) (hΦ : ∀ z ∈ adjoin K t, ∀ e, Φ e z = z)
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra N k] [Algebra.IsAlgebraic N k] (h0 : IsCurveWithLiftedAction Φ κ (algebraMap N k) fun _ => True)
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : N →+* Ω) : IsCurveWithLiftedAction Φ κ i fun _ => True := by
  classical
  obtain ⟨T, B, C, fl, gn, h⟩ := h0
  let _ := i.toAlgebra
  let ι : k →ₐ[N] Ω := IsAlgClosed.lift
  have hι : ∀ z, ι (algebraMap _ _ z) = i z := ι.commutes
  obtain ⟨U, J, e⟩ := bcx_holds k Ω Y.Q ι T
  refine ⟨U, B.image J, C.image ι, ((glu_holds₂ k Ω Y.Q ι T T U U J J e e).2.2.2.2 _).1 fl, (adjoin_eq_fixedField_iff_adjoin_image e B).1 gn, fun s a _ c m => ?_⟩
  have := Algebra.IsAlgebraic.trans (adjoin K t) N k
  obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict_of_fixes_base₄ (K := adjoin K t) (ι : k →+* Ω) s fun z => by
    show s (ι (algebraMap N k z.1)) = ι (algebraMap N k z.1)
    rw [hι, m, hΦ _ z.2]
  obtain ⟨τ, o⟩ := h σ.toRingEquiv a trivial (fun z n => ι.injective ((hσ z).trans (c _ (Finset.mem_image_of_mem _ n)))) fun z => ι.injective ((hσ _).trans (by
    show s (ι _) = ι _
    rw [hι, hι, m]))
  obtain ⟨τ', o', k⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ k Ω Y.Q) e σ.toRingEquiv s hσ o
  exact ⟨τ', o'.1, o'.2.1, fun z n => by obtain ⟨y, l, rfl⟩ := Finset.mem_image.1 n; rw [k, o.2.2 y l]⟩
end
theorem extensionOfConstants_of_lemmas (_cn : ProPGrothendieck.MarkedSurfaceGroups.DoubleOfMapProperties) : ProPGrothendieck.MarkedSurfaceGroups.DL := by
  classical
  rintro p _ M E E' _ _ _ _ _ _ _ _ _ _ _ j' κ' W j κ m - - - - ι Z V _ i y hBc l R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ - - hFw
  obtain ⟨T, B, C, hT, hB, hF⟩ := hFw
  obtain ⟨C', hC'⟩ := fieldOfDefinition_holds p l.Y V.Ω T hT (m_emb V) B
  obtain ⟨hc, ht, -, -⟩ := hBc
  let _ : Algebra W.K (Qb p) := (ι.comp (algebraMap W.K W.k)).toAlgebra
  let _ : Algebra W.K V.Ω := (i.comp (algebraMap W.K W.N)).toAlgebra
  have : IsScalarTower W.K (Qb p) V.Ω := IsScalarTower.of_algebraMap_eq fun c => hc c
  let i' : W.N →ₐ[W.K] V.Ω := { i with commutes' := fun _ => rfl }
  have htb : IsTranscendenceBasis (Qb p) ((↑) : (i' '' Set.range W.t) → V.Ω) := by
    have : i' '' Set.range W.t = Set.range V.t := ht.symm
    rw [this]
    exact V.tb.to_subtype_range
  obtain ⟨n, Ω₁, u, hcl, hu, hC, hs⟩ := pointLifting_D1 W.K (Qb p) V.Ω (i' '' Set.range W.t) (C ∪ C') htb _ rfl
  have : Algebra.IsAlgebraic (adjoin W.K (Set.range W.t)) W.N := W.tb.isAlgebraic_field
  let i₀ : W.N →+* algebraicClosure (adjoin W.K (i' '' Set.range W.t)) V.Ω := i.codRestrict _ (map_mem_algebraicClosure_adjoin_image i' _)
  let _ := i₀.toAlgebra
  have := isAlgebraic_algebraicClosure_adjoin_image i' (Set.range W.t) fun _ => rfl
  have : IsAlgClosed (algebraicClosure (adjoin W.K (i' '' Set.range W.t)) V.Ω) :=
    IsAlgClosure.isAlgClosed (adjoin W.K (i' '' Set.range W.t))
  refine isCurveWithLiftedAction_extend_constants (Set.range W.t) _ _ (fun z a e => (W.fix z).2 (adjoin.mono _ _ _ Set.subset_union_left a) _) _ (isCurveWithLiftedAction_of_specialization _ _ _ Ω₁ i₀ n u hu ?_)
  obtain ⟨T₁, J, hE, hT₁, hJ, hr⟩ := hC' Ω₁ (algebraMap Ω₁ V.Ω) fun a ha => ⟨⟨a, hC a (Finset.mem_union_right _ ha)⟩, rfl⟩
  obtain ⟨A, hA, hA'⟩ := exists_finset_adjoin_eq_fixedField _ T₁ T J hE B hB hJ
  refine ⟨T₁, A, C.preimage Subtype.val Subtype.val_injective.injOn ∪ Finset.univ.image u, hT₁, hA', fun s₁ e _ h1 h2 => ?_⟩
  obtain ⟨s, σ, e1, e2⟩ := hs s₁ (fun l => h1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))) (by
    intro z hz
    obtain ⟨w, hw, hz'⟩ := (mem_adjoin_image_iff_exists i' _ _).1 hz
    have h3 : s₁ (((algebraMap _ Ω₁).comp i₀) w) = ((algebraMap _ Ω₁).comp i₀) (W.Φ (m e.1) w) := h2 w
    rw [(W.fix w).2 (adjoin.mono _ _ _ Set.subset_union_left hw) _] at h3
    have h4 : ((algebraMap _ Ω₁).comp i₀) w = z := Subtype.ext hz'
    rwa [h4] at h3)
  obtain ⟨τ, hτ⟩ := hF s e ⟨σ, e2⟩ (fun z hz => by
    have h3 := h1 ⟨z, hC z (Finset.mem_union_left _ hz)⟩ (Finset.mem_union_left _ (Finset.mem_preimage.2 hz))
    exact (e1 ⟨z, _⟩).trans (congrArg Subtype.val h3)) fun z => (e1 (((algebraMap _ Ω₁).comp i₀) z)).trans (congrArg Subtype.val (h2 z))
  obtain ⟨τ₀, h5, h6⟩ := hr s₁ s τ _ (fun a => (e1 a).symm) ⟨hτ.1, hτ.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
  exact ⟨τ₀, h5.1, h5.2.1, fun z hz => J.injective ((h6 z).trans (hτ.2.2 _ (hA z hz)))⟩
end ProPGrothendieck.MarkedSurfaceGroups
