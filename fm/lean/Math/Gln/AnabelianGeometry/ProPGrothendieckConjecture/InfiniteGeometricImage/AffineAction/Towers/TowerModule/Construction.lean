import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.TowerModule.Intertwining

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.C (IsOpenInvariant)
open ProPGrothendieck.SO.U (FrattiniTowerStep FrattiniTowerIntersection)
open MulAut (conj)
open Multiplicative
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {O : Subgroup Y.Q} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u S : MulAut Y.Q}
  {υ : Multiplicative ℤ_[p] →* MulAut Y.Q} {η : Y.Q} {q μ : ℤ_[p]ˣ} {k : ℕ}
namespace mdD
variable (D : mdD X O I u S υ η q μ k)
theorem j4 (i : ℕ) (y : O) (m m' : D.tomdB.M) : D.tomdB.J i (D.tomdB.R y m) (D.tomdB.R y m') = D.tomdB.J i m m' ∧ D.tomdB.J i m m' = -D.tomdB.J i m' m ∧
    D.tomdB.J i (m + D.TowerActionSubOne m) (m' + D.TowerActionSubOne m') = D.tomdB.J i m m' ∧ D.tomdB.J i (D.IntertwiningEndomorphism m) (D.IntertwiningEndomorphism m') = μ * D.tomdB.J i m m' := by
  obtain ⟨a, rfl⟩ := D.tomdB.f_sur m
  obtain ⟨b, rfl⟩ := D.tomdB.f_sur m'
  have e : ∀ x, x + D.TowerActionSubOne x = D.TowerAutomorphismAction x := fun x => by simp [TowerActionSubOne]
  rw [e, e, TowerAutomorphismAction, IntertwiningEndomorphism]
  simp only [D.tomdB.R_f, D.tomdB.Op_f, D.tomdB.J_f]
  refine ⟨?_, D.tomdB.an i a b, ?_, D.tomdB.iv i D.hS (D.eS i) a b⟩
  · simpa using D.tomdB.iv i (C.hasMultiplier_conj_one y.1) (D.nV i y y.2) a b
  · simpa [mdK] using D.tomdB.iv i D.hu (D.eu i) a b
theorem nd (m : D.tomdB.M) (h : ∀ i, D.tomdB.J i m = 0) : m = 0 := by
  obtain ⟨a, rfl⟩ := D.tomdB.f_sur m
  refine Subtype.ext (funext fun i => funext fun z => ?_)
  have := DFunLike.congr_fun (h i) (D.tomdB.f z)
  rwa [D.tomdB.J_f] at this
theorem c4 : (∀ m, Continuous (D.tomdB.R · m)) ∧ (∀ y, Continuous (D.tomdB.R y)) ∧ (∀ i m, Continuous (D.tomdB.J i m)) ∧ Continuous (D.cc (ofAdd 1)) := by
  refine ⟨fun m => ?_, fun y => D.tomdB.Op_cont (C.hasMultiplier_conj_one y.1) (fun i => D.nV i y y.2), fun i m => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := D.tomdB.f_sur m
    simp only [D.tomdB.R_f]
    exact D.tomdB.f_cont.comp (Continuous.subtype_mk (by fun_prop) _)
  · have : ⇑(D.tomdB.J i m) = fun m' : D.tomdB.M => -(m'.1 i (D.tomdB.s m)) := funext fun m' => D.tomdB.J_ap i m m'
    rw [this]
    have c1 : Continuous fun m' : D.tomdB.M => m'.1 i := (continuous_apply i).comp continuous_subtype_val
    have c2 : Continuous fun m' : D.tomdB.M => m'.1 i (D.tomdB.s m) := (continuous_apply (D.tomdB.s m)).comp c1
    exact c2.neg
  · exact D.tomdB.f_cont.comp (Continuous.subtype_mk (continuous_subtype_val.mul ((D.cz _).comp continuous_subtype_val).inv) _)
def TowerModuleStructure (k0 : k ≠ 0) (fo : IsOfFinOrder (μ / q ^ (k + 2))) (σ : MulAut O) (hσ : ∀ y, (σ y).1 = S y) : FloorPairingModule p O (RelativeTowerStep X O) σ k where
  M := D.tomdB.M
  m6 := D.tomdB.cM
  ρ := D.tomdB.R
  I := D.tomdB.J
  D := D.TowerActionSubOne
  S := D.IntertwiningEndomorphism
  c := D.cc (ofAdd 1)
  η := D.tomdB.f ⟨η, D.ηH⟩
  q := q
  μ := μ
  co := D.c4
  iv := ⟨fun i y m m' => D.j4 i y m m', fun m m' => D.tomdB.ms D.mo (fun i => D.mo 0 i (Nat.zero_le i)) m m', D.nd⟩
  du := ⟨k0, D.nil, D.cm, D.co _, fun y h => D.rg y (Subgroup.mem_iInf.2 fun i => Subgroup.mem_iInf.1 h i)⟩
  sm := ⟨D.bj, D.r1, fo, fun y => ⟨D.sr y (σ y) (hσ y), D.r2 y (σ y) (hσ y)⟩⟩
def pi (y : Y.Q) : D.tomdB.M := if h : y ∈ FrattiniTowerIntersection X O then D.tomdB.f ⟨y, h⟩ else 0
theorem pi_h {y : Y.Q} (h : y ∈ FrattiniTowerIntersection X O) : D.pi y = D.tomdB.f ⟨y, h⟩ := dif_pos h
theorem pq (σ : MulAut O) (hσ : ∀ y, (σ y).1 = S y) : AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (FrattiniTowerIntersection X O) D.pi ∧ D.pi '' FrattiniTowerIntersection X O = Set.univ ∧ (∀ y : O, D.cc (ofAdd 1) y = D.pi (y * (u y)⁻¹)) ∧
      ∀ z : O, z.1 ∈ FrattiniTowerIntersection X O → D.pi z + D.TowerActionSubOne (D.pi z) = D.pi (u z) ∧ D.IntertwiningEndomorphism (D.pi z) = D.pi (σ z) ∧
        ∀ y : O, D.tomdB.R y (D.pi z) = D.pi (y * z * y⁻¹) ∧ (y.1 ∈ FrattiniTowerIntersection X O → ∀ i, D.tomdB.J i (D.pi y) (D.pi z) = I (FrattiniTowerStep X O i) y z) := by
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, Set.eq_univ_of_forall fun m => ?_, fun y => ?_, fun z hz => ⟨?_, ?_, fun y => ⟨?_, fun hy i => ?_⟩⟩⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : (fun y : FrattiniTowerIntersection X O => D.pi y) = D.tomdB.f := funext fun y => D.pi_h y.2
    show Continuous fun y : FrattiniTowerIntersection X O => D.pi y
    rw [e]
    exact D.tomdB.f_cont
  · rw [D.pi_h hy, D.pi_h hz, D.pi_h (mul_mem hy hz)]
    exact D.tomdB.f_mul ⟨y, hy⟩ ⟨z, hz⟩
  · obtain ⟨y, rfl⟩ := D.tomdB.f_sur m
    exact ⟨y, y.2, D.pi_h y.2⟩
  · have h : (y : Y.Q) * (u y)⁻¹ ∈ FrattiniTowerIntersection X O := by simpa using inv_mem (D.ku y)
    rw [D.pi_h h]
    simp only [cc, D.υ1]
  · have h : u z ∈ FrattiniTowerIntersection X O := (mdK u D.eu ⟨z, hz⟩).2
    rw [D.pi_h hz, D.pi_h h, TowerActionSubOne, LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel, TowerAutomorphismAction, D.tomdB.Op_f]
    rfl
  · have h : S z ∈ FrattiniTowerIntersection X O := (mdK S D.eS ⟨z, hz⟩).2
    rw [D.pi_h hz, hσ, D.pi_h h]
    exact D.tomdB.Op_f D.hS D.eS _
  · have e : ((y⁻¹ : O) : Y.Q) = (y : Y.Q)⁻¹ := rfl
    rw [D.pi_h hz, e, D.pi_h (D.tomdB.hn y.2 hz)]
    exact D.tomdB.R_f y _
  · rw [D.pi_h hz, D.pi_h hy]
    exact D.tomdB.J_f i _ _
include D in
theorem mod (k0 : k ≠ 0) (fo : IsOfFinOrder (μ / q ^ (k + 2))) (σ : MulAut O) (hσ : ∀ y, (σ y).1 = S y) :
    ∃ (Γ : FloorPairingModule p O (RelativeTowerStep X O) σ k) (π : Y.Q → Γ.M), Γ.q = q ∧ π η = Γ.η ∧ AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (FrattiniTowerIntersection X O) π ∧ π '' FrattiniTowerIntersection X O = Set.univ ∧ (∀ y : O, Γ.c y = π (y * (u y)⁻¹)) ∧
      ∀ z : O, z.1 ∈ FrattiniTowerIntersection X O → π z + Γ.D (π z) = π (u z) ∧ Γ.S (π z) = π (σ z) ∧ ∀ y : O, Γ.ρ y (π z) = π (y * z * y⁻¹) ∧ (y.1 ∈ FrattiniTowerIntersection X O → ∀ i, Γ.I i (π y) (π z) = I (FrattiniTowerStep X O i) y z) :=
  ⟨D.TowerModuleStructure k0 fo σ hσ, D.pi, rfl, D.pi_h D.ηH, D.pq σ hσ⟩
end mdD
end ProPGrothendieck.SO.A.B
