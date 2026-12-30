import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.RelationOnForms

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u S : MulAut Y.Q}
  {υ : Multiplicative ℤ_[p] →* MulAut Y.Q} {η : Y.Q} {q μ : ℤ_[p]ˣ} {k : ℕ}
theorem mdB.te (B : mdB X O I) {a b : FrattiniTowerIntersection X O} {c : ℤ_[p]} (h : ∀ i (l : Y.Q → ℂ_[p]), IsZeroExtendedHom (FrattiniTowerStep X O i) l → l a = zC p c * l b) : B.f a = c • B.f b :=
  Subtype.ext (funext fun i => funext fun z => by
    show I (FrattiniTowerStep X O i) a z = c * I (FrattiniTowerStep X O i) b z
    have := h i _ (C.isForm_padicComplex_comp (B.ho i (towerTop_le_floor i z.2)))
    simp only [Function.comp_apply, ← map_mul] at this
    rw [B.an, B.an i b, C.zC_injective this, mul_neg])
namespace mdD
variable (D : mdD X O I u S υ η q μ k)
def TowerAutomorphismAction : Module.End ℤ_[p] D.tomdB.M := D.tomdB.LevelPreservingAction D.hu D.eu
def TowerActionSubOne : Module.End ℤ_[p] D.tomdB.M := D.TowerAutomorphismAction - 1
def IntertwiningEndomorphism : Module.End ℤ_[p] D.tomdB.M := D.tomdB.LevelPreservingAction D.hS D.eS
def dH (y : FrattiniTowerIntersection X O) : FrattiniTowerIntersection X O := mdK u D.eu y * y⁻¹
def cc (z : Multiplicative ℤ_[p]) (w : O) : D.tomdB.M := D.tomdB.f ⟨w * (υ z w)⁻¹, by simpa using inv_mem (D.kυ z w w.2)⟩
theorem Dl_apply_eq_map_dH (y : FrattiniTowerIntersection X O) : D.TowerActionSubOne (D.tomdB.f y) = D.tomdB.f (D.dH y) := by
  rw [dH, D.tomdB.f_mul, D.tomdB.f_inv, ← sub_eq_add_neg, ← D.tomdB.Op_f D.hu D.eu]; rfl
theorem coe_dH_iterate (r : ℕ) (y : FrattiniTowerIntersection X O) : ((D.dH^[r] y : FrattiniTowerIntersection X O) : Y.Q) = (differenceMap u)^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
theorem Dl_pow_apply_eq_map_dH_iterate (r : ℕ) (y : FrattiniTowerIntersection X O) : (D.TowerActionSubOne ^ r) (D.tomdB.f y) = D.tomdB.f (D.dH^[r] y) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, D.Dl_apply_eq_map_dH, Function.iterate_succ_apply']
theorem nil : D.TowerActionSubOne ^ (k + 1) = 0 := D.tomdB.e_ext fun y => by
  rw [D.Dl_pow_apply_eq_map_dH_iterate, LinearMap.zero_apply, ← zero_smul ℤ_[p] (D.tomdB.f 1)]
  refine D.tomdB.te fun i l hl => ?_
  rw [D.coe_dH_iterate, form_differenceMap_iterate D.hu.1 (D.eu i) _ l hl _ (towerTop_le_floor i y.2), D.nu i l hl]
  simp
theorem r1 : D.IntertwiningEndomorphism * D.TowerActionSubOne ^ k = q ^ k • (D.TowerActionSubOne ^ k * D.IntertwiningEndomorphism) := D.tomdB.e_ext fun y => by
  rw [Module.End.mul_apply, D.Dl_pow_apply_eq_map_dH_iterate, LinearMap.smul_apply, Module.End.mul_apply, IntertwiningEndomorphism, D.tomdB.Op_f, D.tomdB.Op_f, D.Dl_pow_apply_eq_map_dH_iterate, Units.smul_def]
  refine D.tomdB.te fun i l hl => ?_
  have hy := towerTop_le_floor i y.2
  rw [D.coe_dH_iterate]
  show pb S l ((D.dH^[k] y : FrattiniTowerIntersection X O) : Y.Q) = _
  rw [D.coe_dH_iterate, form_differenceMap_iterate D.hu.1 (D.eu i) k (pb S l) (C.isForm_comp_of_isOpenInvariant hl D.hS.1 (D.eS i)) _ hy, D.c1 i k l hl]
  show ((pb (υ (ofAdd q.1)) - 1) ^ k) l (S y) = _
  rw [← form_differenceMap_iterate (D.cz _) (D.eυ _ i) _ l hl _ (((D.eS i).2 _).2 hy), D.c2 i q.1 hl (((D.eS i).2 _).2 hy)]
  simp [mdK]
include D in
theorem ku (y : O) : u y * (y : Y.Q)⁻¹ ∈ FrattiniTowerIntersection X O := by have := D.kυ (ofAdd 1) y y.2; rwa [D.υ1] at this
theorem cm (y : O) : Commute D.TowerActionSubOne (D.tomdB.R y) := by
  refine Commute.sub_left (D.tomdB.e_ext fun z => ?_) (Commute.one_left _)
  rw [Module.End.mul_apply, Module.End.mul_apply, D.tomdB.R_f, TowerAutomorphismAction, D.tomdB.Op_f, D.tomdB.Op_f, D.tomdB.R_f, ← D.tomdB.f_conj_eq ⟨_, D.ku y⟩ ⟨(y : Y.Q) * _ * (y : Y.Q)⁻¹, _⟩]
  exact congrArg _ (Subtype.ext (by simp [mdK]; group))
theorem co (z : Multiplicative ℤ_[p]) (a b : O) : D.cc z (a * b) = D.cc z a + D.tomdB.R a (D.cc z b) := by
  rw [cc, cc, cc, D.tomdB.R_f, add_comm, ← D.tomdB.f_mul]
  exact congrArg _ (Subtype.ext (by simp; group))
theorem rg (y : O) (h : y.1 ∈ FrattiniTowerIntersection X O) : D.cc (ofAdd 1) y ∈ LinearMap.range D.TowerActionSubOne := ⟨-D.tomdB.f ⟨y, h⟩, by
  rw [map_neg, D.Dl_apply_eq_map_dH, ← D.tomdB.f_inv]
  exact congrArg _ (Subtype.ext (by simp [dH, mdK, D.υ1]))⟩
theorem cs (n : ℕ) (w : O) : D.cc (ofAdd ((n + 1 : ℕ) : ℤ_[p])) w = D.cc (ofAdd 1) w + D.TowerAutomorphismAction (D.cc (ofAdd (n : ℤ_[p])) w) := by
  rw [cc, cc, cc, TowerAutomorphismAction, D.tomdB.Op_f, ← D.tomdB.f_mul]
  exact congrArg _ (Subtype.ext (by simp only [D.υn, D.υ1, mdK, pow_succ', MulAut.mul_apply, Subgroup.coe_mul, map_mul, map_inv]; group))
theorem dn (n : ℕ) (w : O) : (D.TowerActionSubOne ^ k) (D.cc (ofAdd (n : ℤ_[p])) w) = n • (D.TowerActionSubOne ^ k) (D.cc (ofAdd 1) w) := by
  induction n with
  | zero =>
    rw [zero_smul, cc, ← map_zero (D.TowerActionSubOne ^ k), ← D.tomdB.f_one]
    exact congrArg _ (congrArg _ (Subtype.ext (by simp)))
  | succ n ih =>
    have : (D.TowerActionSubOne ^ k) (D.TowerAutomorphismAction (D.cc (ofAdd (n : ℤ_[p])) w)) = (D.TowerActionSubOne ^ k) (D.cc (ofAdd (n : ℤ_[p])) w) := by
      have e : D.TowerAutomorphismAction = 1 + D.TowerActionSubOne := by simp [TowerActionSubOne]
      rw [e, ← Module.End.mul_apply, mul_add, mul_one, ← pow_succ, D.nil, add_zero]
    rw [D.cs, map_add, this, ih, succ_nsmul, add_comm]
theorem continuous_towerActionSubOne : Continuous D.TowerActionSubOne := (D.tomdB.Op_cont D.hu D.eu).sub continuous_id
theorem continuous_towerActionSubOne_pow (r : ℕ) : Continuous (D.TowerActionSubOne ^ r) := by rw [Module.End.coe_pow]; exact D.continuous_towerActionSubOne.iterate r
theorem r2' (w : O) (z : ℤ_[p]) : (D.TowerActionSubOne ^ k) (D.cc (ofAdd z) w - z • D.cc (ofAdd 1) w) = 0 := by
  have c : Continuous fun z : ℤ_[p] => D.cc (ofAdd z) w :=
    D.tomdB.f_cont.comp (Continuous.subtype_mk (continuous_const.mul (D.cυ.comp (continuous_ofAdd.prodMk continuous_const)).inv) _)
  refine PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => (D.TowerActionSubOne ^ k) (D.cc (ofAdd z) w - z • D.cc (ofAdd 1) w) = 0) z
    (isClosed_eq ((D.continuous_towerActionSubOne_pow k).comp (c.sub (continuous_id.smul continuous_const))) continuous_const) fun n => ?_
  rw [map_sub, D.dn, Nat.cast_smul_eq_nsmul, map_nsmul, sub_self]
theorem r2 (y y' : O) (h : y'.1 = S y) :
    (D.TowerActionSubOne ^ k) (D.IntertwiningEndomorphism (D.cc (ofAdd 1) y) + D.tomdB.f ⟨η, D.ηH⟩ - D.tomdB.R y' (D.tomdB.f ⟨η, D.ηH⟩) - q • D.cc (ofAdd 1) y') = 0 := by
  have e : D.IntertwiningEndomorphism (D.cc (ofAdd 1) y) = D.tomdB.R y' (D.tomdB.f ⟨η, D.ηH⟩) + D.cc (ofAdd q.1) y' - D.tomdB.f ⟨η, D.ηH⟩ := by
    have a := congrArg (fun κ : MulAut Y.Q => κ y.1) D.rel
    simp only [MulAut.mul_apply, MulAut.conj_apply] at a
    rw [cc, cc, IntertwiningEndomorphism, D.tomdB.Op_f, D.tomdB.R_f, sub_eq_add_neg, ← D.tomdB.f_inv, ← D.tomdB.f_mul, ← D.tomdB.f_mul]
    exact congrArg _ (Subtype.ext (by simp only [mdK, D.υ1, map_mul, map_inv, a, h, Subgroup.coe_mul, Subgroup.coe_inv]; group))
  rw [e, Units.smul_def, ← D.r2' y' q.1]
  congr 1
  abel
theorem bj : Function.Bijective D.IntertwiningEndomorphism := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun m h => ?_, fun m => ?_⟩
  · obtain ⟨y, rfl⟩ := D.tomdB.f_sur m
    rw [IntertwiningEndomorphism, D.tomdB.Op_f] at h
    refine Subtype.ext (funext fun i => funext fun z => ?_)
    have a := congrFun (congrFun (congrArg Subtype.val h) i) (mdK S D.eS z)
    exact (Units.mul_right_eq_zero μ).1 ((D.tomdB.iv i D.hS (D.eS i) y z).symm.trans a)
  · obtain ⟨y, rfl⟩ := D.tomdB.f_sur m
    exact ⟨D.tomdB.f (mdK S⁻¹ (fun i => (D.eS i).inv) y), by rw [IntertwiningEndomorphism, D.tomdB.Op_f]; exact congrArg _ (Subtype.ext (by simp [mdK]))⟩
theorem sr (y y' : O) (h : y'.1 = S y) : D.IntertwiningEndomorphism * D.tomdB.R y = D.tomdB.R y' * D.IntertwiningEndomorphism := D.tomdB.e_ext fun z => by
  rw [Module.End.mul_apply, Module.End.mul_apply, D.tomdB.R_f, IntertwiningEndomorphism, D.tomdB.Op_f, D.tomdB.Op_f, D.tomdB.R_f]
  exact congrArg _ (Subtype.ext (by simp [mdK, h]))
end mdD
end ProPGrothendieck.SO.A.B
