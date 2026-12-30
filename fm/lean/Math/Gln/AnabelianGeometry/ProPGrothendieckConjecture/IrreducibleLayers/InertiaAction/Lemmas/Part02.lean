import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n}
theorem additive_apply_pow_eq_smul {O : Subgroup X.F} {l : X.F → ℂ_[p]} (h : IsZeroExtendedHom O l) {y} (m : y ∈ O) (k : ℕ) : l (y ^ k) = (k : ℂ_[p]) • l y := by
  induction k with
  | zero => simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
  | succ k i => rw [pow_succ, h.2.2 _ (pow_mem m k) _ m, i, Nat.cast_succ, add_smul, one_smul]
theorem e1_on (k3 : K3) (th : AdmissibleSpaceThickening) (o : p ≠ 2) {ζ} (z : IsSemisimplePoint ζ) (cf : TracesAreFixed (X := X) ζ) : IsIdentityOnLayerHomology (KernelConj X.M) ζ := by
  intro O l oO h y
  obtain ⟨O, rfl⟩ : ∃ U : OpenSubgroup X.F, U.toSubgroup = O := ⟨⟨O, oO⟩, rfl⟩
  by_cases u : y ∈ O
  swap
  · rw [h.2.1 y u]
    exact z.2.1 _ ((eventually_action_mem_iff O).mono fun e k => h.2.1 _ (mt (k _).1 u))
  have : Module.Finite ℂ_[p] (DualNumber ℂ_[p]) := inferInstanceAs (Module.Finite ℂ_[p] (ℂ_[p] × ℂ_[p]))
  let c : X.F → DualNumber ℂ_[p] := fun y => (1, l y)
  have c1 : ∀ y, (c y).fst = 1 ∧ (c y).snd = l y := fun _ => ⟨rfl, rfl⟩
  have a : IsAdmissibleFunction O c := (((k3 p g n X O o ℂ_[p] ℂ_[p] ℂ_[p] (fun _ => 1) l).2 ((k3 p g n X O o ℂ_[p] ℂ_[p] ℂ_[p] l l).1 _ (.inl (.const _)))).2.2.2.2 (am_ho th o h)).1
  obtain ⟨V, -, t⟩ := cf O (DualNumber ℂ_[p]) 1 (fun y => c y • 1) ⟨(((k3 p g n X O o _ _ _ c fun _ => 1).2 a).2.2.2.2 ((k3 p g n X O o ℂ_[p] ℂ_[p] _ l l).1 _ (.inl (.const _)))).2
    (Algebra.lsmul ℂ_[p] ℂ_[p] _).toLinearMap, by beta_reduce; rw [show c 1 = 1 from Prod.ext rfl (show l 1 = 0 by simpa using additive_apply_pow_eq_smul h u 0), one_smul], fun x a y b => by
      rw [smul_mul_smul_comm, one_mul]
      exact congrArg (· • _) (TrivSqZeroExt.ext (by simp [c1]) (by simp [c1, h.2.2 x a y b, add_comm]))⟩
  obtain ⟨k, k0, -, m⟩ := V.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite y
  refine smul_right_injective ℂ_[p] (Nat.cast_ne_zero (R := ℂ_[p]).2 k0.ne') ?_
  beta_reduce
  rw [← map_smul, ← additive_apply_pow_eq_smul h u]
  refine .trans (point_apply_eq_of_eventuallyEq z ((eventually_action_mem_iff O).mono fun e w => ?_)) ((t (TrivSqZeroExt.sndHom _ _) _ m).symm.trans (by simp [c1]))
  simp [LinearMap.funLeft_apply, c1, additive_apply_pow_eq_smul h ((w y).2 u)]
theorem e1_of (_ : K1) (k3 : K3) (k4 : K4) (th : AdmissibleSpaceThickening) : E1 := by
  intro p _ g n X _ o ζ _ _ _ z cf
  have on := e1_on k3 th o z cf
  refine ⟨on, fun g0 => ?_⟩
  obtain ⟨l, l1, l2, l3⟩ := exists_padic_character_trivial_on_cusps X.M.S (_root_.Pi.single ⟨0, Nat.pos_of_ne_zero g0⟩ 1) 0
  obtain ⟨m, m1, m2, m3⟩ := exists_padic_character_trivial_on_cusps X.M.S 0 (fun _ => 1)
  have s : X.M.S.om l m = 1 := by simp [ProPSurfaceGroup.om, l1, l2, m1, m2]
  let f : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have ho : ∀ l : X.F →ₜ* Multiplicative ℤ_[p], IsZeroExtendedHom (⊤ : OpenSubgroup X.F).toSubgroup fun y => f (l y).toAdd := fun l =>
    ⟨(continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_subtype_val.comp l.continuous), fun _ h => (h trivial).elim, fun _ _ _ _ => by simp⟩
  have k : ∀ x y, (ζ fun e => f (l (KernelConj X.M e x)).toAdd * f (m (KernelConj X.M e y)).toAdd) = f (l x).toAdd * f (m y).toAdd := fun x y =>
    (z.2.2.1 _ ((k4 p g n X ⊤ o ζ _ z _ (am_ho th o (ho l))).1 .id x trivial) _ ((k4 p g n X ⊤ o ζ _ z _ (am_ho th o (ho m))).1 .id y trivial)).trans
      (congrArg₂ _ (on _ _ isOpen_univ (ho l) x) (on _ _ isOpen_univ (ho m) y))
  have : (ch fun e => X.χ (X.M.π e)) = ∑ i, ((fun e => f (l (KernelConj X.M e (X.M.S.a i))).toAdd * f (m (KernelConj X.M e (X.M.S.b i))).toAdd) -
      fun e => f (l (KernelConj X.M e (X.M.S.b i))).toAdd * f (m (KernelConj X.M e (X.M.S.a i))).toAdd) := funext fun e => by
    have := congrArg f ((X.M.mark e _ (j_kernelConj X.M e)).2 l m l3 m3)
    rw [s, mul_one] at this
    refine this.symm.trans ?_
    simp [ProPSurfaceGroup.om, Finset.sum_apply]
  rw [this, ← map_one f, ← s]
  simp only [map_sum, map_sub, k, ProPSurfaceGroup.om, map_mul]
end ProPGrothendieck.IR.J2
