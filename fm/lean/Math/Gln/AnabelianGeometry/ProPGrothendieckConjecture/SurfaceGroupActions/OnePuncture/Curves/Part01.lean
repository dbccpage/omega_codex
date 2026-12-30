import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CosetSpaces

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem heisenberg_relator_eq {n g : ℕ} (α β : Fin g → kap_Heis n) : rel α β = ⟨0, 0, ∑ i, ((α i).a * (β i).b - (β i).a * (α i).b)⟩ := by
  unfold rel
  induction g with
  | zero => rfl
  | succ g h =>
    rw [List.ofFn_succ, List.prod_cons, h, Fin.sum_univ_succ]
    simp only [kap_t_heis_mul, kap_t_heis_inv]
    ext <;> dsimp only <;> ring
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q}
theorem om_eq_mul_om_of_conj (f : SurfaceActionLimitTower.F1 p a b) {u : Multiplicative ℤ_[p] →* Q} (cu : Continuous u) (e : u (.ofAdd 1) = rel a b) {v w : Fin g → Q} {q c} (h : rel v w = q * u (.ofAdd c) * q⁻¹)
    (l m : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (cm : Continuous m) : om p v w l m = c * om p a b l m := PadicInt.ext_of_toZModPow.1 fun k => by
  let φ := PadicInt.toZModPow (p := p) k
  have lc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 (CurveFamilyReduction.continuous_padicInt_toZModPow p k)
  have : Finite (kap_Heis (p ^ k)) := Nat.finite_of_card_ne_zero (by rw [kap_t_heis_card]; have := (Fact.out : p.Prime).pos; positivity)
  have F := f.2 (kap_Heis (p ^ k)) (.of_card (n := k * 3) (by rw [kap_t_heis_card, pow_mul]))
  let Z {G : Type} [Group G] (s : G → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) : G →* kap_Heis (p ^ k) := .mk' (fun x => ⟨0, 0, s x⟩) fun x y => by simp [kap_t_heis_mul, h]
  obtain ⟨T, ⟨t, ta, tb⟩, -⟩ := F (fun i => ⟨φ (l (a i)).toAdd, φ (m (a i)).toAdd, 0⟩) fun i => ⟨φ (l (b i)).toAdd, φ (m (b i)).toAdd, 0⟩
  have U (s : kap_Heis (p ^ k) → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) (l : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (x : ∀ i, s (T (a i)) = φ (l (a i)).toAdd ∧ s (T (b i)) = φ (l (b i)).toAdd) (y) :
      s (T y) = φ (l y).toAdd := congrArg kap_Heis.c (DFunLike.congr_fun ((F _ _).unique (y₁ := (Z s h).comp T) (y₂ := Z (fun y => φ (l y).toAdd) (by simp)) ⟨t.comp (Z s h), rfl, rfl⟩
        ⟨(lc.comp_continuous (continuous_toAdd.comp cl)).comp fun x => (⟨0, 0, x⟩ : kap_Heis _), funext fun i => congrArg _ (x i).1.symm, funext fun i => congrArg _ (x i).2.symm⟩) y)
  have R (v w : Fin g → Q) : T (rel v w) = ⟨0, 0, φ (om p v w l m)⟩ := by
    simp [ProSigmaSurfaceGroups.map_surfaceRel, heisenberg_relator_eq, om, U (·.a) (fun _ _ => rfl) l cl fun i => ⟨congrArg (·.a) (congrFun ta i), congrArg (·.a) (congrFun tb i)⟩,
      U (·.b) (fun _ _ => rfl) m cm fun i => ⟨congrArg (·.b) (congrFun ta i), congrArg (·.b) (congrFun tb i)⟩]
  let : TopologicalSpace (kap_Heis (p ^ k)) := ⊥
  have : DiscreteTopology (kap_Heis (p ^ k)) := ⟨rfl⟩
  have x := padicInt_hom_ext_one p (T.comp u) (Z (fun s => φ (s.toAdd * om p a b l m)) (by simp [add_mul])) (t.comp_continuous cu).continuous
    ((lc.comp_continuous (continuous_toAdd.mul continuous_const)).comp fun x => (⟨0, 0, x⟩ : kap_Heis _)).continuous (by simp [Z, e, R]) (.ofAdd c)
  have y := R v w
  rw [h, map_mul, map_mul, map_inv, show T (u _) = _ from x] at y
  have := congrArg kap_Heis.c y
  simp [Z, kap_t_heis_mul, kap_t_heis_inv] at this
  rw [map_mul]; linear_combination -this
theorem onePunctureCurves_CP_holds : LoopAndCapProperties := by
  intro p _ Q _ _ _ _ _ _ g a b u h2 hP f cu e
  have r1 {G : Type} [Group G] (a b : Fin g → G) (x : Fin 1 → G) : CuspedSurfaceGroupWeights.rel a b x = rel a b * x 0 := by simp [CuspedSurfaceGroupWeights.rel, rel]
  have M : CuspedSurfaceGroupWeights.MarkSys p a b fun _ : Fin 1 => (rel a b)⁻¹ := ⟨le_rfl, by have := f.1; omega, by simp [r1], fun P _ _ i α β ξ r => by
    obtain ⟨t, ⟨c, ta, tb⟩, un⟩ := f.2 P i α β
    exact ⟨t, ⟨c, congrFun ta, congrFun tb, fun c => by rw [Subsingleton.elim c 0, map_inv, ProSigmaSurfaceGroups.map_surfaceRel, ta, tb]; exact inv_eq_of_mul_eq_one_right ((r1 ..).symm.trans r)⟩,
      fun s h => un s ⟨h.1, funext h.2.1, funext h.2.2.1⟩⟩⟩
  have ur : u.range = Cyc (rel a b) := Subgroup.ext fun y => by rw [← e, kap_range p u cu]; rfl
  have ci : Cyc (rel a b)⁻¹ = Cyc (rel a b) := by simp [Cyc]
  refine ⟨M, ur, fun d h => ?_, fun κ q c ck h => ⟨fun s => ?_, om_eq_mul_om_of_conj f cu e (by rw [← h, ProSigmaSurfaceGroups.map_surfaceRel])⟩, ?_⟩
  · rw [ur, ← ci] at h ⊢
    exact (cusp_malnormal₂ p (CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) h2 hP M 0 0 d _ (inv_ne_one.1 (grp_cusp_max p h2 hP M 0).1) (ci ▸ grp_self _) h).2
  · exact padicInt_hom_ext_one p (κ.comp u) (((MulAut.conj q).toMonoidHom.comp u).comp (padicMulHom p c)) (ck.comp cu)
      ((continuous_const.mul (cu.comp (padicMulHom_cont p c))).mul continuous_const) (by simp [e, h, padicMulHom_apply₂]) (.ofAdd s)
  let N := Kx (rel a b)
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have cN : IsClosed (N : Set Q) := Subgroup.isClosed_topologicalClosure _
  have := MarkedGraphOfGroups.Pt.totallySeparatedSpace_quotient_closed N cN
  have x : rel a b ∈ N := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure rfl)
  have K {G : Type} [Group G] [TopologicalSpace G] [T1Space G] (t : Q →* G) (c : Continuous t) (h : t (rel a b) = 1) : N ≤ t.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 h)) (isClosed_singleton.preimage c)
  have qm := QuotientGroup.isQuotientMap_mk N
  have sj := QuotientGroup.mk'_surjective N
  refine ⟨Q ⧸ N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QuotientGroup.mk' N, qm.continuous, sj, QuotientGroup.ker_mk' N,
    fun U => ?_, ⟨f.1, by rw [← ProSigmaSurfaceGroups.map_surfaceRel]; exact (QuotientGroup.eq_one_iff _).2 x, fun P _ _ i α β r => ?_⟩,
    fun l c => ⟨QuotientGroup.lift N l (K l c (by simp [rel, map_list_prod, List.map_ofFn, Function.comp_def])), qm.continuous_iff.2 c, rfl⟩, fun E _ _ κ c h => ?_⟩
  · rw [← Subgroup.index_comap_of_surjective _ sj]
    exact A.index_eq_prime_pow_of_proP hP (U.comap _ qm.continuous)
  · obtain ⟨t, ⟨c, ta, tb⟩, un⟩ := f.2 P i α β
    let : TopologicalSpace P := ⊥
    have : DiscreteTopology P := ⟨rfl⟩
    refine ⟨QuotientGroup.lift N t (K t c.continuous (by rw [ProSigmaSurfaceGroups.map_surfaceRel, ta, tb, r])), ⟨(IsLocallyConstant.iff_continuous _).2 (qm.continuous_iff.2 c.continuous), ta, tb⟩, fun s h => ?_⟩
    exact QuotientGroup.monoidHom_ext N (un _ ⟨h.1.comp_continuous qm.continuous, h.2⟩)
  · let k (e : E) : Q ⧸ N →* Q ⧸ N := QuotientGroup.lift N _ (K ((QuotientGroup.mk' N).comp (κ e)) (qm.continuous.comp (c.comp (.prodMk_right e))) (h e))
    have km (e d y) : k (e * d) y = k e (k d y) := by obtain ⟨y, rfl⟩ := sj y; simp [k]
    have k1 (y) : k 1 y = y := by obtain ⟨y, rfl⟩ := sj y; simp [k]
    refine ⟨.mk' (fun e => ⟨⟨k e, k e⁻¹, fun y => by rw [← km, inv_mul_cancel, k1], fun y => by rw [← km, mul_inv_cancel, k1]⟩, map_mul _⟩) fun e d => MulEquiv.ext (km e d), ?_, fun _ _ => rfl⟩
    exact (IsOpenQuotientMap.id.prodMap (QuotientGroup.isOpenQuotientMap_mk (N := N))).continuous_comp_iff.1 (qm.continuous.comp c)
end ProPGrothendieck.SurfaceGroupOuterActions.K
