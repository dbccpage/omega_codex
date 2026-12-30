import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open Polynomial Filter Topology PadicSections.GrothendieckTeichmullerTheory.X

section
variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
theorem discretePathClass_eq_of_apply_eq {x y x' y' : Y} (p : Path x y) (q : Path x' y') (h : ∀ s, p s = q s) :
    discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  rw [show p = q from Path.ext (funext h)]
theorem discretePathClass_refl_eq_one₃ (x : Y) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)
theorem discretePathClass_symm_eq_inv₂ {x y : Y} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl_eq_one₃]
theorem discretePathMap_discretePathClass_eq_map (f : C(Y, Y')) {x y : Y} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p
theorem discretePathMap_discretePathClass_of_apply_eq (f : C(Y, Y')) {x y : Y} (p : Path x y) {x' y' : Y'} (q : Path x' y')
    (h : ∀ s, f (p s) = q s) : umap f (discretePathClass p) = discretePathClass q := (discretePathMap_discretePathClass_eq_map f p).trans (discretePathClass_eq_of_apply_eq _ _ h)
theorem discretePathClass_loop_eq_one_of_simplyConnected [SimplyConnectedSpace Y] {x : Y} (p : Path x x) : discretePathClass p = 1 :=
  (ucls_eq_of_homotopic (SimplyConnectedSpace.paths_homotopic p (Path.refl x))).trans (discretePathClass_refl_eq_one₃ x)
end

theorem wr_holds₃ : CloseCurveWindingNumber := by
  intro g c n h0 h
  have hc : c ≠ 0 := by rintro rfl; exact absurd (h 0) (by simp)
  have hn : ∀ s : ℝ, ‖c * unitCirclePoint₂ s ^ n‖ = ‖c‖ := fun s => by simp [xa_norm]
  have hz : ∀ s : ℝ, c * unitCirclePoint₂ s ^ n ≠ 0 := fun s => by rw [← norm_ne_zero_iff, hn]; simpa using hc
  have cc : Continuous fun s : unitInterval => c * unitCirclePoint₂ s ^ n := by
    refine continuous_const.mul (Continuous.zpow₀ (by unfold unitCirclePoint₂; fun_prop) n fun s => Or.inl ?_)
    exact Complex.exp_ne_zero _
  have sl : ∀ s : unitInterval, g s / (c * unitCirclePoint₂ s ^ n) ∈ Complex.slitPlane := fun s => by
    have : g s / (c * unitCirclePoint₂ s ^ n) = 1 + (g s - c * unitCirclePoint₂ s ^ n) / (c * unitCirclePoint₂ s ^ n) := by
      rw [sub_div, div_self (hz s)]; ring
    rw [this]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, hn, div_lt_one (norm_pos_iff.2 hc)]; exact h s
  refine ⟨⟨fun s => Complex.log c + n * (2 * Real.pi * Complex.I * (s : ℝ)) +
    Complex.log (g s / (c * unitCirclePoint₂ s ^ n)), ?_⟩, fun s => ?_, ?_⟩
  · exact Continuous.add (by fun_prop) ((g.continuous.div cc fun s => hz s).clog sl)
  · simp only [ContinuousMap.coe_mk]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hc, Complex.exp_int_mul,
      Complex.exp_log (Complex.slitPlane_ne_zero (sl s))]
    change g s = c * unitCirclePoint₂ s ^ n * _
    rw [mul_div_cancel₀ _ (hz s)]
  · simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one, h0]; ring

theorem wz_holds₂ : DiscreteWindingNumbers := by
  intro Y _ φ hφ
  have cov := Complex.isCoveringMap_exp
  let ψ : C(Y, {z : ℂ // z ≠ 0}) := ⟨fun y => ⟨φ y, hφ y⟩, φ.continuous.subtype_mk _⟩
  let L : Y → ℂ := fun y => Complex.log (φ y)
  have hL : ∀ y, Complex.exp (L y) = φ y := fun y => Complex.exp_log (hφ y)
  have h0 : ∀ {x y} (p : Path x y), (ψ.comp p.toContinuousMap) 0 = ⟨_, (L x).exp_ne_zero⟩ :=
    fun p => Subtype.ext (by simp [ψ, hL])
  let Θ : ∀ {x y} (_ : Path x y), C(unitInterval, ℂ) := fun p => cov.liftPath _ _ (h0 p)
  have t1 : ∀ {x y} (p : Path x y) s, Complex.exp (Θ p s) = φ (p s) := fun p s =>
    congrArg Subtype.val (congrFun (cov.liftPath_lifts _ _ (h0 p)) s)
  have t0 : ∀ {x y} (p : Path x y), Θ p 0 = L x := fun p => cov.liftPath_zero _ _ _
  have uq : ∀ {x y} (p : Path x y) (θ : C(unitInterval, ℂ)), (∀ s, φ (p s) = Complex.exp (θ s)) →
      Θ p 1 - L x = θ 1 - θ 0 := fun {x y} p θ h => by
    have e : Complex.exp (θ 0) = φ x := by rw [← h, p.source]
    have : (fun s => θ s + (L x - θ 0)) = Θ p := (cov.eq_liftPath_iff (h0 p)).2 ⟨by fun_prop,
      funext fun s => Subtype.ext (by
        change Complex.exp _ = φ (p s)
        rw [Complex.exp_add, Complex.exp_sub, hL, e, div_self (hφ x), mul_one, h]), by simp⟩
    rw [← this]; ring
  have ex : ∀ x y (p : Path x y), ∃ n : ℤ, Θ p 1 = L y + n * (2 * Real.pi * Complex.I) := fun x y p =>
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [t1, hL, p.target])
  choose n hn using ex
  have inj : ∀ a b : ℤ, (a : ℂ) * (2 * Real.pi * Complex.I) = b * (2 * Real.pi * Complex.I) → a = b :=
    fun a b h => Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero h)
  refine ⟨PathGroupoidUniversalGroup.lift (fun x y p => Multiplicative.ofAdd (n x y p)) (fun x y z p q => ?_)
    (fun x y p q H => ?_), fun y γ θ m h1 h2 => ?_⟩
  · rw [← ofAdd_add]; congr 1; apply inj
    let a : Path (L x) (Θ p 1) := ⟨Θ p, t0 p, rfl⟩
    let b : Path (Θ p 1) (Θ q 1 + n x y p * (2 * Real.pi * Complex.I)) :=
      ⟨⟨fun s => Θ q s + n x y p * (2 * Real.pi * Complex.I), by fun_prop⟩, by simp [t0, hn x y p], rfl⟩
    have := uq (p.trans q) (a.trans b).toContinuousMap fun s => by
      change _ = Complex.exp (a.trans b s)
      simp only [Path.trans_apply]
      split_ifs
      · exact (t1 p _).symm
      · change _ = Complex.exp (Θ q _ + _)
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, t1]
    simp only [Path.coe_toContinuousMap, Path.source, Path.target] at this
    rw [hn, hn y z q] at this
    push_cast; linear_combination this
  · congr 1; apply inj
    have : Θ p 1 = Θ q 1 := cov.liftPath_apply_one_eq_of_homotopicRel
      (ContinuousMap.HomotopicRel.comp_continuousMap H ψ) _ _ _
    rw [hn, hn] at this; exact add_left_cancel this
  · rw [PathGroupoidUniversalGroup.lift_apply_ucls]; congr 1; apply inj
    have := uq γ θ h1
    rw [hn, h2] at this; linear_combination this

end PadicSections.GrothendieckTeichmullerTheory.Z
