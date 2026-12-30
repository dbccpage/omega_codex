import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.PuncturedCurveGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.UnramifiedSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.UnramifiedSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Points

namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.L1 (IsCurve1)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.ClosedSurfaceTowers.PuncturedCurveTower (exists_fullTower_in_algebraicClosure exists_ringHom_factor_of_range_le)
open AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneInjectivity (semidirectProduct_conj_inl additiveOn_conj)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (SplitWeightOneHoms GaloisSemidirectProduct Pre0)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA (gal_main)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerInAlgebraicClosure (towerEmbeddingOverFixedField towerAction_eq_act_inl towerAction_mul towerAction_one₂ exists_towerEmbeddingOverFixedField exists_tower_lift_of_section)
open AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneInjectivity (logFormPullbackAt_comp_pr)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A)
  (hr0 : ∃ S : Finset (Place (Qb p) T.KK), ∀ (O : Place (Qb p) T.KK) (e : T.E), (e : GaloisSemidirectProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : T.E, (d : GaloisSemidirectProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ T.act d z ∈ O.1)
include hr0

theorem injKill {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {ι : T.KK →+* AlgebraicClosure (T.M V)} {π : GaM (T.M V) →* X.F}
    (h : towerEmbeddingOverFixedField T V ι π) : ∃ S0 : Finset (Place (Qb p) (T.M V)), ∀ S, S0 ⊆ S → ∀ γ : GaM (T.M V), AbsoluteGrothendieck.CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S γ → π γ = 1 := by
  obtain ⟨R, hR⟩ := hr0
  have := V.quotient_finite_of_isOpen hV
  have fin : (⋃ O0 ∈ R, ⋃ c : X.F ⧸ V, {W : Place (Qb p) (T.M V) | ∃ f ∈ T.D, (f : X.F ⧸ V) = c ∧ ∀ r : T.M V, r ∈ W.1 ↔ T.a f r ∈ O0.1}).Finite := by
    refine R.finite_toSet.biUnion fun O0 _ => Set.finite_iUnion fun c => Set.Subsingleton.finite ?_
    rintro W ⟨f, a1, rfl, a2⟩ W' ⟨f', b1, b2, b3⟩
    have m := T.D.mul_mem (T.D.inv_mem b1) a1
    refine Subtype.ext (ValuationSubring.ext _ _ fun r => ?_)
    rw [a2, b3, ← mul_inv_cancel_left f' f, towerAction_mul T b1 m, show T.a (f'⁻¹ * f) r = r from r.2 _ ⟨m, QuotientGroup.eq.1 b2⟩]
  refine ⟨fin.toFinset, fun S hS γ hγ => ?_⟩
  refine AbsoluteGrothendieck.CurveSurfaceGroup.as_eq_one _ fun N hN hNo => ?_
  refine hγ (N.comap π) (hN.comap π) (hNo.preimage h.cont) ?_ fun W O δ hW hδ => ?_
  · obtain ⟨e, he⟩ := X.hyp.1.2.2.1 N hNo hN
    have h1 : (N.comap π).index ∣ p ^ e := by
      rw [Subgroup.index_comap, ← he]
      exact Subgroup.relIndex_dvd_index_of_normal _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
    exact ⟨j, hj⟩
  · show π δ ∈ N
    have key : ∀ r : T.M V, (r : T.KK) ∈ O.comap ι ↔ r ∈ W.1 := fun r => by
      rw [← hδ.1, ValuationSubring.mem_comap, ValuationSubring.mem_comap, h.alg]
    let O' : Place (Qb p) T.KK := ⟨O.comap ι, fun c => (key (algebraMap (Qb p) (T.M V) c)).2 (W.2.1 c),
      fun e => W.2.2 (eq_top_iff.2 fun r _ => (key r).1 (by rw [e]; exact ValuationSubring.mem_top _))⟩
    by_contra n
    obtain ⟨O0, o1, d, o2, o3⟩ := hR O' ⟨SemidirectProduct.inl (π δ), (h.mem δ).1⟩ rfl (fun e => n (by
      rw [SemidirectProduct.inl_injective ((congrArg Subtype.val e).trans (map_one _).symm)]; exact N.one_mem)) fun z => by
      show ι z ∈ O ↔ ι _ ∈ O
      rw [← towerAction_eq_act_inl T (h.mem δ).1, ← h.act]
      exact hδ.2 _
    have e : SemidirectProduct.inl ((d⁻¹ : T.E) : GaloisSemidirectProduct A).left = ((d⁻¹ : T.E) : GaloisSemidirectProduct A) := SemidirectProduct.ext rfl (by simp [o2])
    have m : ((d⁻¹ : T.E) : GaloisSemidirectProduct A).left ∈ T.D := (congrArg (· ∈ T.E) e).mpr (d⁻¹).2
    refine hW (hS (fin.mem_toFinset.2 (Set.mem_biUnion o1 (Set.mem_iUnion.2 ⟨_, _, m, rfl, fun r => ?_⟩))))
    rw [o3, towerAction_eq_act_inl T m, show (⟨_, m⟩ : T.E) = d⁻¹ from Subtype.ext e, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    exact (key r).symm

theorem injPlus (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) :
    ∃ (Y : AbsoluteGrothendieck.L0.Ctx p) (B : AbsoluteGrothendieck.L0.Arith Y) (T' : AbsoluteGrothendieck.CrossedProductTowers.Pre B) (pr : Y.F →* X.F)
      (j : T.KK →ₐ[RatFunc (Qb p)] T'.KK) (c0 : Fin Y.n), T'.Full ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ 3 ≤ Y.n ∧
      IsCurve1 p B.ρ1 Y.x Y.g ∧ Continuous pr ∧ pr.range = T.D ⊓ V ∧ (∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z)) ∧
      ∀ e' : T'.E, ∃ e : T.E, (e : GaloisSemidirectProduct A).left ∈ V ∧
        (((e : GaloisSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right : B.G1) ∧ ∀ d : Y.F,
          SemidirectProduct.inl (pr ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right d *
            (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left⁻¹)) = (e : GaloisSemidirectProduct A) * SemidirectProduct.inl (pr d) * (e : GaloisSemidirectProduct A)⁻¹ := by
  obtain ⟨ι, π0, hE⟩ := exists_towerEmbeddingOverFixedField T (gal_main p) V hV
  obtain ⟨B0, G2, hG2, hsec⟩ := exists_tower_lift_of_section T hV hE
  obtain ⟨S0, h0⟩ := injKill T hr0 hV hE
  obtain ⟨Y, B, c0, b, S, π, ε, s, k1, k2, k3, k4, hπ, hε, hC, hs, hj, hS, hle, hB⟩ :=
    exists_marked_group_punctured_curve X.hyp.1.1 (T.M V) 3 S0 B0 G2 hG2
  obtain ⟨T', κ, hF, t1, t2, t3, t4, t5⟩ := exists_fullTower_in_algebraicClosure Y B (T.M V) b S π ε s k3.ge hπ hε hC hs hj
  have : CharZero (T.M V) := algebraRat.charZero _
  have : IsGalois (T.M V) (AlgebraicClosure (T.M V)) := inferInstance
  have hk : ∀ γ : GaM (T.M V), π γ = 1 → π0 γ = 1 := fun γ h => h0 S hS γ ((hπ.2.2 γ).1 h)
  obtain ⟨pr, hpr, hq⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π π0 hπ.1 hπ.2.1 hE.cont hk
  obtain ⟨j0, hj0⟩ := exists_ringHom_factor_of_range_le ι κ fun z => t2 _ fun γ h => by rw [hE.act, hk γ h, towerAction_one₂]
  let j : T.KK →ₐ[RatFunc (Qb p)] T'.KK := { j0 with
    commutes' := fun r => κ.injective ((hj0 _).trans ((hE.alg (algebraMap (RatFunc (Qb p)) (T.M V) r)).trans
      (t1 r).symm)) }
  have hjj : ∀ z, κ (j z) = ι z := hj0
  have hm : ∀ d : Y.F, pr d ∈ T.D ⊓ V := fun d => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 d
    rw [hq]
    exact hE.mem γ
  have ha : ∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z) := fun d z => by
    obtain ⟨γ, rfl⟩ := hπ.2.1 d
    exact κ.injective (by rw [hjj, t3, hjj, hq, hE.act])
  refine ⟨Y, B, T', pr, j, c0, hF, k1, k2, k4, hpr, ?_, ha, fun e' => ?_⟩
  · ext d
    constructor
    · rintro ⟨d, rfl⟩
      exact hm d
    · intro hd
      obtain ⟨γ, rfl⟩ := hE.onto d hd
      exact ⟨π γ, hq γ⟩
  · obtain ⟨e0, a1, a2, a3⟩ := hsec B.G1 s hs hle hB (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right
    obtain ⟨γ, hγ⟩ := hπ.2.1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left
    let e : T.E := ⟨SemidirectProduct.inl (π0 γ), (hE.mem γ).1⟩ * e0
    have he : ∀ z : T.KK, j (T.act e z) = T'.act e' (j z) := fun z => κ.injective (by
      rw [t4 e' γ _ hγ, hjj, hjj, a3, hE.act, towerAction_eq_act_inl T (hE.mem γ).1, map_mul]
      rfl)
    refine ⟨e, ?_, ?_, fun d => ?_⟩
    · simpa [e] using V.mul_mem (hE.mem γ).2 a1
    · simpa [e] using a2
    · clear_value e
      generalize hd' : (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right d * (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left⁻¹ = d'
      have hT : ∀ f : Y.F, SemidirectProduct.inl f ∈ T'.E := fun f => hF.1 ▸ Subgroup.mem_top _
      have h1 : (⟨_, hT d'⟩ : T'.E) * e' = e' * ⟨_, hT d⟩ := Subtype.ext (SemidirectProduct.ext
        (by simp [← hd']) (by simp))
      have h2 : (⟨_, (hm d').1⟩ : T.E) * e = e * ⟨_, (hm d).1⟩ := T.faith (RingEquiv.ext fun z => j.toRingHom.injective (by
        show j _ = j _
        rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← towerAction_eq_act_inl T (hm d').1,
          ← towerAction_eq_act_inl T (hm d).1, ha, he, he, ha, AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly.tower_action_eq_act_inl T'.toPre0 (hT d'),
          AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly.tower_action_eq_act_inl T'.toPre0 (hT d), ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, h1]))
      exact eq_mul_inv_of_mul_eq (congrArg Subtype.val h2)

theorem injOf (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∀ w ∈ SplitWeightOneHoms A V, T.IsSplitFormOfHom V w 0 → ∀ v ∈ T.D ⊓ V, w v = 0 := by
  intro w hw hO v hv
  have := (gal_main p X A T V hV).1
  obtain ⟨Y, B, T', pr, j, c0, hF, hc, hn, hC, hpc, hr, ha, he⟩ := injPlus T hr0 V hV
  have hm : ∀ d, pr d ∈ T.D ⊓ V := fun d => hr ▸ ⟨d, rfl⟩
  have hns : NoStableNoncuspidalClass p Y.ρ Y.x := AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext Y.hyp ⟨B.G1_open, B.cont, B.mem, B.res, B.marked⟩
    (SmoothCurveNoNode.smoothCurveGroupNoNode_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) X.hyp.1.1 B.G1 Y.F B.ρ1 Y.g Y.n Y.x B.G1_open (by omega) (by omega) hC)
  obtain ⟨hw1, hw2, U, hU, hw3⟩ := hw
  have hw' : (fun d => w (pr d)) ∈ AbsoluteGrothendieck.CrossedProductTowers.WeightOneHomomorphisms B ⊤ := by
    refine ⟨hw1.comp hpc.continuousOn fun d _ => (hm d).2, fun d _ d' _ => ?_, U, hU, fun u hu d _ =>
      ⟨Subgroup.mem_top _, ?_⟩⟩
    · show w (pr (d * d')) = w (pr d) + w (pr d')
      rw [map_mul, hw2 _ (hm d).2 _ (hm d').2]
    · obtain ⟨e, e1, e2, e3⟩ := he ⟨SemidirectProduct.inr u, by rw [hF.1]; exact Subgroup.mem_top _⟩
      have e4 := e3 d
      rw [semidirectProduct_conj_inl] at e4
      have e5 := SemidirectProduct.inl_injective e4
      simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one, mul_one] at e5 e2
      obtain ⟨k1, k2⟩ := hw3 (e : GaloisSemidirectProduct A).right (e2 ▸ hu) (pr d) (hm d).2
      show w (pr (B.ρ1 u d)) = chi p u * (u : padicAbsGaloisGroup p) • w (pr d)
      rw [e5, additiveOn_conj hw2 e1 k1, k2, e2]
  have hO' : T'.IsFormOfHomomorphism ⊤ (fun d => w (pr d)) 0 := by
    obtain ⟨h, c, P, o1, o2, o3⟩ := hO
    refine ⟨h, c, fun d => P (pr d), fun i => ⟨(o1 i).1.comp hpc.continuousOn fun d _ => (hm d).2,
      fun d _ d' _ => ?_⟩, fun d _ => o2 _ (hm d).2, ?_⟩
    · show P (pr (d * d')) i = P (pr d) i + P (pr d') i
      rw [map_mul]
      exact (o1 i).2 _ (hm d).2 _ (hm d').2
    · have hx : (j : T.KK →+* T'.KK) T.x = T'.x := j.commutes _
      rw [← hx]
      refine logFormPullbackAt_comp_pr (j : T.KK →+* T'.KK) (fun s => ?_) pr hm ha o3
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK,
        IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T'.KK]
      exact j.commutes _
  rw [← hr] at hv
  obtain ⟨d, rfl⟩ := hv
  exact W83.differentialInjective_holds p Y B c0 T' hc (by omega) hns hF _ hw' hO' d

end
theorem inj_main (p : ℕ) [Fact p.Prime] : FormMapInjective p := fun _ _ P => injOf P.toPre0 P.ram
end ProPGrothendieck
