import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin 1 → Q}
theorem om_eq_mul_om (f : SurfaceActionLimitTower.F2 p a b) {u : Multiplicative ℤ_[p] →* Q} (cu : Continuous u) (e : u (.ofAdd 1) = rel a b) {v w : Fin 1 → Q} {q c} (h : rel v w = q * u (.ofAdd c) * q⁻¹)
    (l m : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (cm : Continuous m) : om p v w l m = c * om p a b l m := PadicInt.ext_of_toZModPow.1 fun k => by
  let φ := PadicInt.toZModPow (p := p) k
  have lc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous _).2 (CurveFamilyReduction.continuous_padicInt_toZModPow p k)
  have : Finite (kap_Heis (p ^ k)) := Nat.finite_of_card_ne_zero (by rw [kap_t_heis_card]; have := (Fact.out : p.Prime).pos; positivity)
  have F := f (kap_Heis (p ^ k)) (.of_card (n := k * 3) (by rw [kap_t_heis_card, pow_mul]))
  let Z {G : Type} [Group G] (s : G → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) : G →* kap_Heis (p ^ k) := .mk' (fun x => ⟨0, 0, s x⟩) fun x y => by simp [kap_t_heis_mul, h]
  obtain ⟨T, ⟨t, ta, tb⟩, -⟩ := F (fun i => ⟨φ (l (a i)).toAdd, φ (m (a i)).toAdd, 0⟩) fun i => ⟨φ (l (b i)).toAdd, φ (m (b i)).toAdd, 0⟩
  have U (s : kap_Heis (p ^ k) → ZMod (p ^ k)) (h : ∀ x y, s (x * y) = s x + s y) (l : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) (x : ∀ i, s (T (a i)) = φ (l (a i)).toAdd ∧ s (T (b i)) = φ (l (b i)).toAdd) (y) :
      s (T y) = φ (l y).toAdd := congrArg kap_Heis.c (DFunLike.congr_fun ((F _ _).unique (y₁ := (Z s h).comp T) (y₂ := Z (fun y => φ (l y).toAdd) (by simp)) ⟨t.comp (Z s h), rfl, rfl⟩
        ⟨(lc.comp_continuous (continuous_toAdd.comp cl)).comp fun x => (⟨0, 0, x⟩ : kap_Heis _), funext fun i => congrArg _ (x i).1.symm, funext fun i => congrArg _ (x i).2.symm⟩) y)
  have R (v w : Fin 1 → Q) : T (rel v w) = ⟨0, 0, φ (om p v w l m)⟩ := by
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
theorem cuspLoopProperties_holds : CuspLoopProperties := by
  intro p _ Q _ _ _ _ _ _ a b u h2 hP f cu e
  have r1 {G : Type} [Group G] (a b : Fin 1 → G) (x : Fin 1 → G) : CuspedSurfaceGroupWeights.rel a b x = rel a b * x 0 := by simp [CuspedSurfaceGroupWeights.rel, rel]
  have M : CuspedSurfaceGroupWeights.MarkSys p a b fun _ : Fin 1 => (rel a b)⁻¹ := ⟨le_rfl, by omega, by simp [r1], fun P _ _ i α β ξ r => by
    obtain ⟨t, ⟨c, ta, tb⟩, un⟩ := f P i α β
    exact ⟨t, ⟨c, congrFun ta, congrFun tb, fun c => by rw [Subsingleton.elim c 0, map_inv, ProSigmaSurfaceGroups.map_surfaceRel, ta, tb]; exact inv_eq_of_mul_eq_one_right ((r1 ..).symm.trans r)⟩,
      fun s h => un s ⟨h.1, funext h.2.1, funext h.2.2.1⟩⟩⟩
  have ur : u.range = Cyc (rel a b) := Subgroup.ext fun y => by rw [← e, kap_range p u cu]; rfl
  have ci : Cyc (rel a b)⁻¹ = Cyc (rel a b) := by simp [Cyc]
  refine ⟨M, ur, fun d h => ?_, fun κ q c ck h => ⟨fun s => ?_, om_eq_mul_om f cu e (by rw [← h, ProSigmaSurfaceGroups.map_surfaceRel])⟩⟩
  · rw [ur, ← ci] at h ⊢
    exact (cusp_malnormal₂ p (CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) h2 hP M 0 0 d _ (inv_ne_one.1 (grp_cusp_max p h2 hP M 0).1) (ci ▸ grp_self _) h).2
  · exact padicInt_hom_ext_one p (κ.comp u) (((MulAut.conj q).toMonoidHom.comp u).comp (padicMulHom p c)) (ck.comp cu)
      ((continuous_const.mul (cu.comp (padicMulHom_cont p c))).mul continuous_const) (by simp [e, h, padicMulHom_apply₂]) (.ofAdd s)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
