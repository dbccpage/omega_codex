import Gln.GaussianModel.AllRanks.GeneratingSeries.Theta
import Gln.GaussianModel.AllRanks.Column.AdmissibleOperations
import Gln.GaussianModel.AllRanks.Column.Level
import Gln.GaussianModel.AllRanks.Chart.Field.Defs

noncomputable section

namespace Grand.Series
open Limit 𝔸 Matrix Tube Column
open RamanujanBound.Cusp (GA global compArch)
open Test (slide turn twoSidedMulGL)
open Zeta (theta)
open _root_.Grand.Zero (pullTest level_pullTest mapSlices HasSharp adelic value straight chartTest)
open scoped SchwartzMap

variable {n k M M' : ℕ} [HasField n] {P E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : Window} {γ : GA k (Fld n)} {Ψ : Test (Fin n × Fin k) ℂ}

theorem ext_slice {ι : Type} [Fintype ι] {φ ψ : Test ι E} (h : ∀ y, φ.slice y = ψ.slice y) : φ = ψ := Test.ext fun x => congr($(h (finite x)) (real x))

omit [HasField n] in
theorem ext_parts {X Y : Matrix (Fin n) (Fin k) 𝔸} (a : X.map (RingHom.fst ℝ 𝔸f) = Y.map (RingHom.fst ℝ 𝔸f))
    (b : X.map (RingHom.snd ℝ 𝔸f) = Y.map (RingHom.snd ℝ 𝔸f)) : X = Y := Matrix.ext fun i c => Prod.ext congr($a i c) congr($b i c)

theorem map_mul_rmul {R : Type} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) {G : Matrix (Fin n) (Fin n) 𝔸} (h : ∀ a, Commute (G.map f) (multIn n R a))
    (X : Matrix (Fin n) (Fin k) 𝔸) (γ : GA k (Fld n)) : ((G * X) *ᶠ γ.1).map f = (G * (X *ᶠ γ.1)).map f := by
  simp only [Matrix.map_mul, map_rmul, Matrix.mul_sum, ← Matrix.mul_assoc, (h _).eq]

theorem snd_rmul_infPart (X : Matrix (Fin n) (Fin k) 𝔸) (δ : GA k (Fld n)) : (X *ᶠ (infPart δ).1).map Prod.snd = X.map Prod.snd := by
  have := congrArg finite (inv_adelicColumnGL_mulVec (n := n) (infPart δ) fun p => X p.1 p.2)
  rw [adelicColumnGL_infPart, joinGL_inv, joinGL_mulVec, finite_vec, inv_one, Units.val_one, one_mulVec] at this
  exact Matrix.ext fun i c => (congrFun this (i, c)).symm

theorem theta_left (F : Test (Fin n × Fin k) E) (A : GL (Fin n) ℚ) : theta (slide (ratGL A) 1 F).mat 1 = theta F.mat 1 := by
  refine .trans (tsum_congr fun t => ?_) (Equiv.tsum_eq ⟨(A.1 * ·), (A⁻¹.1 * ·),
    fun t : Matrix (Fin n) (Fin k) ℚ => by simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul],
    fun t => by simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]⟩ _)
  simp only [Test.mat_slide, Units.val_one, Column.rmul_one, Matrix.mul_one, Equiv.coe_fn_mk, Matrix.map_mul]; rfl

def spinGL (U : Chart n N) (γ : GA k (Fld n)) : GL (Fin n × Fin k) 𝔸 := twoSidedMulGL (ratGL U.frame) 1 * adelicColumnGL n γ * (twoSidedMulGL (ratGL U.frame) 1)⁻¹

def spin (U : Chart n N) (γ : GA k (Fld n)) (Φ : Test (Fin n × Fin k) E) : Test (Fin n × Fin k) E :=
  slide (ratGL U.frame⁻¹) 1 (turn γ (slide (ratGL U.frame) 1 Φ))

theorem spin_eq (U : Chart n N) (γ) (Φ : Test (Fin n × Fin k) E) : spin U γ Φ = spinGL U γ • Φ := by
  rw [spin, spinGL, Test.slide_eq, Test.slide_eq, Test.turn_eq, mul_smul, mul_smul]; rfl

theorem slice_spin (r : compArch γ = 1) (U : Chart n N) (Φ : Test (Fin n × Fin k) E) (y) :
    (spin U γ Φ).slice y = Φ.slice ((finiteGL (spinGL U γ))⁻¹.1 *ᵥ y) := SchwartzMap.ext fun u => by
  have e : realGL (spinGL U γ) = 1 := by simp [spinGL, realGL_adelicColumnGL_eq_one r]
  rw [spin_eq, Test.slice_apply, Test.act_apply, ← joinGL_parts (spinGL U γ), joinGL_inv, joinGL_mulVec, e]
  simp only [inv_one, Units.val_one, one_mulVec, real_vec, finite_vec, finiteGL_joinGL]; rfl

theorem theta_straight (U : Chart n N) (F : Test (Fin n × Fin k) E) (γ) : theta (straight U F).mat γ = theta (spin U γ F).mat 1 := by
  rw [spin, theta_left, theta_turn, one_mul]; rfl

theorem theta_finite (r : compArch γ = 1) (U : Chart n N) (T : 𝓢(Euc (Fin n × Fin k), ℂ) →ₗ[ℂ] 𝓢(Euc (Fin n × Fin k), E)) (φ) :
    theta (straight U (mapSlices T φ)).mat γ = theta (mapSlices T (spin U γ φ)).mat 1 := by
  rw [theta_straight, show spin U γ (mapSlices T φ) = mapSlices T (spin U γ φ) from ext_slice fun y => by simp only [slice_spin r, Zero.slice_mapSlices]]

variable [NeZero M] [NeZero M'] {U : Chart n (.sym M)} {U' : Chart n (.sym M')}

theorem theta_chartTest (r : compArch γ = 1) (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) :
    theta (chartTest U Ψ).mat γ = Θ U.box (spin U γ (pullTest U.datum Ψ)) := theta_finite r U _ _

theorem pull_infPart (d : Datum n (.sym M)) (δ) (Ψ : Test (Fin n × Fin k) ℂ) : pullTest d (turn (infPart δ) Ψ) = turn (infPart δ) (pullTest d Ψ) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : Euc _ → Euc _, ∀ (Ψ : Test (Fin n × Fin k) ℂ) y u, (turn (infPart δ) Ψ).slice y u = Ψ.slice y (ρ u) :=
    ⟨fun u => .toLp 2 ((realGL (adelicColumnGL n (infPart δ)))⁻¹.1 *ᵥ u.ofLp), fun Ψ y u => by
      rw [Test.slice_apply, turn_vec, finiteGL_adelicColumnGL_infPart, inv_one, Units.val_one, one_mulVec]; rfl⟩
  refine ext_slice fun y => SchwartzMap.ext fun u => ?_
  rw [e]
  by_cases m : y ∈ lattice _ (M : ℚ)⁻¹
  · obtain ⟨z, rfl⟩ := Zero.exists_over.1 m
    simp only [Zero.slice_pullTest, Zero.cellSum, _root_.sum_apply, e]
  · simp only [Zero.slice_of_notMem (level_pullTest d _) m, _root_.zero_apply]

variable [NeZero n] [Setting n P] {p : P}

def labAt (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) (γ : GA k (Fld n)) : P → ℂ := value U (theta (chartTest U Ψ).mat γ)

theorem labAt_one (U : Chart n (.sym M)) (Ψ : Test (Fin n × Fin k) ℂ) : labAt (P := P) U Ψ 1 = lab U Ψ :=
  congrArg (value U) (theta_left (spreadTest U.box (pullTest U.datum Ψ)) U.frame)

variable (d : fieldLevel n ∣ M)
include d

theorem labAt_infPart (m : chain p ∈ U.patch) (Ψ : Test (Fin n × Fin k) ℂ) (γ δ) : labAt U (turn (infPart δ) Ψ) γ p = labAt U Ψ (γ * infPart δ) p := by
  by_cases s : HasSharp U.box
  swap
  · simp only [labAt, chartTest, theta, Zero.mat_straight]
    simp [Zero.labelTest, Test.mat, Zero.mapSlices_apply, Zero.near_anchor s]
  let G := adelic (of.symm (U.g (chain p))) 1 * (ratGL U.frame).1
  have key (Ψ : Test (Fin n × Fin k) ℂ) (γ) : labAt U Ψ γ p = theta (fun X => (pullTest U.datum Ψ).mat (G * X)) γ := by
    refine (congrFun (Zeta.theta_map (Jet.eval (of.symm (U.g (chain p)))) (chartTest U Ψ)) γ).symm.trans (congrArg (theta · γ) (funext fun X => ?_))
    have a := spreadTest_vec (pullTest U.datum Ψ) s (point_mem s (chain p)) (real fun q => ((ratGL U.frame).1 * X) q.1 q.2)
      (finite fun q => ((ratGL U.frame).1 * X) q.1 q.2)
    rw [Chart.point, Coord.g_mk] at a
    rw [show (chartTest U Ψ).mat X = _ from Test.mat_slide _ 1 _ X, Units.val_one, Matrix.mul_one, Matrix.mul_assoc]
    refine a.trans (congrArg (pullTest U.datum Ψ) (funext fun q => ?_))
    simp [Zero.adelic_mul_apply, Zero.act_apply, Matrix.one_apply, apply_ite Subtype.val]
  rw [key, key, ← Zeta.theta_rmul, pull_infPart]
  refine congrArg (theta · γ) (funext fun X => (Test.mat_turn ..).trans (congrArg _ (ext_parts (map_mul_rmul _ (fun a => ?_) _ _) ?_)))
  · rw [Matrix.map_mul]; exact Chart.commute_g d (isFixed p) m a
  · rw [Matrix.map_mul (L := G) (M := X *ᶠ _)]
    exact (snd_rmul_infPart _ δ).trans ((Matrix.map_mul (f := RingHom.snd ℝ 𝔸f)).trans (congrArg _ (snd_rmul_infPart X δ).symm))

theorem labAt_global (m : chain p ∈ U.patch) (Ψ : Test (Fin n × Fin k) ℂ) (δ) (r : compArch γ = 1) :
    labAt U (turn (infPart (global δ)) Ψ) (finPart (global δ) * γ) p = labAt U Ψ γ p := by
  rw [labAt_infPart d m, mul_assoc, ← (commute_infPart r _).eq, ← mul_assoc, finPart_mul_infPart, labAt, Zeta.theta_global, labAt]

theorem exists_spin (s : U'.IsSheet U) (m : chain p ∈ U'.patch) (l : Ψ.level ∣ M) (r : compArch γ = 1) :
    ∃ g, IsLift U' g ∧ spin U γ (pullTest U.datum Ψ) = slide (leftGL g) 1 (turn γ Ψ) := by
  obtain ⟨g, e : IsLift U' g, c⟩ := s.exists_linear d (isFixed p) m
  have key (X : Matrix (Fin n) (Fin k) 𝔸) : ((leftGL g * ratGL U.frame).1 * X) *ᶠ γ.1 = (leftGL g * ratGL U.frame).1 * (X *ᶠ γ.1) := by
    refine ext_parts ?_ (map_mul_rmul _ (fun a => ?_) _ _)
    · rw [Matrix.map_mul (M := X *ᶠ _)]
      exact (fst_rmul_finite r _).trans ((Matrix.map_mul (f := RingHom.fst ℝ 𝔸f)).trans (congrArg _ (fst_rmul_finite r X).symm))
    · rw [Units.val_mul, Matrix.map_mul]; exact mem_linearIn.1 c a
  refine ⟨g, e, ext_mat fun X => ?_⟩
  rw [(e.base s).pull l, spin, slide_slide]
  simp only [Test.mat_slide, Test.mat_turn, mul_one, Units.val_one, Matrix.mul_one, ← key]
  rw [← Matrix.mul_assoc, ← Units.val_mul, map_inv, mul_inv_cancel_right]

theorem chartTestFunction_spin (s : U'.IsSheet U) (m : chain p ∈ U'.patch) (l : Ψ.level ∣ M) (r : compArch γ = 1) (l' : (spin U γ (pullTest U.datum Ψ)).level ∣ M') :
    chartTestFunction U' (spin U γ (pullTest U.datum Ψ)) = turn γ Ψ := by
  obtain ⟨g, e, q⟩ := exists_spin d s m l r
  rw [e.sheet l', q]; simp [slide_slide]

theorem label_turn_eq_labAt (s : U'.IsSheet U) (m : chain p ∈ U'.patch) (l : Ψ.level ∣ M) (r : compArch γ = 1) (l' : (turn γ Ψ).level ∣ M') :
    lab U' (turn γ Ψ) p = labAt U Ψ γ p := by
  obtain ⟨g, e, q⟩ := exists_spin d s m l r
  rw [lab, e.pull l', ← q, labAt, theta_chartTest r, value, s.g_eq m, s.box]; rfl

end Grand.Series
