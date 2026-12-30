import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.UnitFiltration
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Mathlib.MeasureTheory.Measure.Haar.Unique
section
open Topology AdelicSymplecticBasics
open SimpleTraceFormula.BoundedConductorFiniteness (nm)
namespace SimpleTraceFormula.DivisionAlgebraNormShell
variable {F : Type} [Field F] [NumberField F]

theorem facts (v : Pl F) {n : ℕ} {D : Type} [iR : Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D]
    [τ : TopologicalSpace D] [hτ : IsModuleTopology (Fv F v) D] (hn : 0 < n) (hdiv : ∀ x : D, x ≠ 0 → IsUnit x)
    (hc : Algebra.IsCentral (Fv F v) D) (hd : Module.finrank (Fv F v) D = n ^ 2) :
    (∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) ∧ Continuous (nm v : D → ℝ) ∧
      (∀ ε : ℝ, IsCompact {x : D | nm v x ≤ ε}) ∧ ∀ V ∈ 𝓝 (0 : D), ∃ ε > 0, {x : D | nm v x ≤ ε} ⊆ V := by
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  obtain ⟨i, rfl⟩ : ∃ i : DivisionRing D, i.toRing = iR :=
    ⟨DivisionRing.ofIsUnitOrEqZero fun x => or_iff_not_imp_right.2 (hdiv x), rfl⟩
  have hu : IsUnit (n : Fv F v) := IsUnit.mk0 _ (by exact_mod_cast hn.ne')
  have ex := BaseChangeAndInduction.T.exists_reducedCharpoly (k := Fv F v) (D := D) hn hd
  have mul := BaseChangeAndInduction.T.reducedNorm_mul₃ (k := Fv F v) (D := D) hn hd
  have e1 : τ = moduleTopology (Fv F v) D := eq_moduleTopology (Fv F v) D
  clear hτ
  subst e1
  obtain ⟨a, a1, a2, a3, -⟩ := DefiniteUnitaryGroup.exists_abs hn hd hu ex mul
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra (Fv F v) D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper (Fv F v) D
  have hmt : IsModuleTopology (Fv F v) D := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology (Fv F v) D]
  have hN : ∀ x : D, nm v x = ‖x‖ ^ (n ^ 2) := fun x => Div.normN hn hd a1 x
  have n2 : n ^ 2 ≠ 0 := pow_ne_zero _ hn.ne'
  have hcont : Continuous (nm v : D → ℝ) := by
    have : (nm v : D → ℝ) = fun x => ‖x‖ ^ (n ^ 2) := funext hN
    rw [this]; exact continuous_norm.pow _
  refine ⟨fun x y => ?_, hcont, fun ε => ?_, fun V hV => ?_⟩
  · rw [hN, hN, hN]
    rcases le_total ‖x‖ ‖y‖ with h | h
    · refine le_max_of_le_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le h le_rfl)
    · refine le_max_of_le_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h)
  · refine (isCompact_closedBall (0 : D) (max ε 1)).of_isClosed_subset
      (isClosed_le hcont continuous_const) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    by_cases h : ‖x‖ ≤ 1
    · exact h.trans (le_max_right _ _)
    · refine le_max_of_le_left ?_
      have h1 : ‖x‖ ≤ ‖x‖ ^ (n ^ 2) := le_self_pow₀ (not_le.1 h).le n2
      exact h1.trans ((hN x).symm.le.trans hx)
  · obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨(δ / 2) ^ (n ^ 2), by positivity, fun x hx => hδ ?_⟩
    rw [mem_ball_zero_iff]
    have h2 : ‖x‖ ^ (n ^ 2) ≤ (δ / 2) ^ (n ^ 2) := (hN x).symm.le.trans hx
    have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) n2).1 h2
    linarith
end SimpleTraceFormula.DivisionAlgebraNormShell
end
section
open MeasureTheory Topology Matrix
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.DivisionAlgebraNormShell
section mat
variable {G : Type} [Group G] [MeasurableSpace G] {d : ℕ}

noncomputable def MatrixValuedIntegral (ν : Measure G) (f : G → ℂ) (R : G → Mat d ℂ) : Mat d ℂ := fun i j => ∫ x, f x * R x i j ∂ν

theorem mul_l (f : ℂ) (A B : Mat d ℂ) (i j) : f * (A * B) i j = ∑ l, A i l * (f * B l j) := by
  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

theorem mul_r (f : ℂ) (A B : Mat d ℂ) (i j) : f * (A * B) i j = ∑ l, (f * A i l) * B l j := by
  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

theorem int_left {ν : Measure G} {f : G → ℂ} {R : G → Mat d ℂ} (h : ∀ i j, Integrable (fun x => f x * R x i j) ν)
    (A : Mat d ℂ) (i j) : Integrable (fun x => f x * (A * R x) i j) ν := by
  simp only [mul_l]
  exact integrable_finsetSum _ fun l _ => (h l j).const_mul _

theorem mul_MI_eq_MI_mul_left {ν : Measure G} {f : G → ℂ} {R : G → Mat d ℂ} (h : ∀ i j, Integrable (fun x => f x * R x i j) ν)
    (A : Mat d ℂ) : A * MatrixValuedIntegral ν f R = MatrixValuedIntegral ν f fun x => A * R x := by
  ext i j
  simp only [MatrixValuedIntegral, mul_l]
  rw [Matrix.mul_apply, integral_finsetSum _ fun l _ => (h l j).const_mul _]
  exact Finset.sum_congr rfl fun l _ => (integral_const_mul _ _).symm

theorem MI_mul_eq_MI_mul_right {ν : Measure G} {f : G → ℂ} {R : G → Mat d ℂ} (h : ∀ i j, Integrable (fun x => f x * R x i j) ν)
    (A : Mat d ℂ) : MatrixValuedIntegral ν f R * A = MatrixValuedIntegral ν f fun x => R x * A := by
  ext i j
  simp only [MatrixValuedIntegral, mul_r]
  rw [Matrix.mul_apply, integral_finsetSum _ fun l _ => (h i l).mul_const _]
  exact Finset.sum_congr rfl fun l _ => (integral_mul_const _ _).symm

theorem fix_zero (r : G →* Mat d ℂ) (hi : WeilDeligneTheory.Irred r) (H : Subgroup G) [hH : H.Normal] (hne : ∃ h ∈ H, r h ≠ 1)
    (M : Mat d ℂ) (hM : ∀ h ∈ H, r h * M = M) : M = 0 := by
  let W : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {w | ∀ h ∈ H, r h *ᵥ w = w}
      add_mem' := fun {a b} ha hb h hh => by rw [Matrix.mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => Matrix.mulVec_zero _
      smul_mem' := fun c a ha h hh => by rw [Matrix.mulVec_smul, ha h hh] }
  have hW : ∀ g, ∀ w ∈ W, r g *ᵥ w ∈ W := fun g w hw h hh => by
    have h1 := hw (g⁻¹ * h * g) (by simpa using hH.conj_mem h hh g⁻¹)
    have e : r h * r g = r g * r (g⁻¹ * h * g) := by
      rw [← map_mul, ← map_mul]; congr 1; group
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, h1]
  rcases hi.2 W hW with h0 | h1
  · ext i j
    have : (fun a => M a j) ∈ W := fun h hh => by
      ext a
      have := congrFun (congrFun (hM h hh) a) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    rw [h0] at this
    exact congrFun ((Submodule.mem_bot _).1 this) i
  · exfalso
    obtain ⟨h, hh, hn⟩ := hne
    apply hn
    have : ∀ w, r h *ᵥ w = w := fun w => (h1 ▸ Submodule.mem_top : w ∈ W) h hh
    ext a b
    have := congrFun (this (Pi.single b 1)) a
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem trans_zero [MeasurableMul G] (ν : Measure G) [ν.IsMulLeftInvariant] (r : G →* Mat d ℂ) (hi : WeilDeligneTheory.Irred r)
    (H : Subgroup G) [H.Normal] (hne : ∃ h ∈ H, r h ≠ 1) {f : G → ℂ} (hf : ∀ h ∈ H, ∀ x, f (h * x) = f x)
    (hI : ∀ i j, Integrable (fun x => f x * r x i j) ν) : MatrixValuedIntegral ν f r = 0 :=
  fix_zero r hi H hne _ fun h hh => by
    rw [mul_MI_eq_MI_mul_left hI]
    ext i j
    change ∫ x, f x * (r h * r x) i j ∂ν = ∫ x, f x * r x i j ∂ν
    rw [← integral_mul_left_eq_self (fun x => f x * r x i j) h]
    exact integral_congr_ae (.of_forall fun x => by simp only [hf h hh, map_mul])

theorem conj_sc (ν : Measure G) (r : G →* Mat d ℂ) (hi : WeilDeligneTheory.Irred r)
    (hc : ∀ (g : G) (F : G → ℂ), ∫ x, F (g * x * g⁻¹) ∂ν = ∫ x, F x ∂ν) {f : G → ℂ}
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (hI : ∀ i j, Integrable (fun x => f x * r x i j) ν) :
    ∃ b : ℂ, MatrixValuedIntegral ν f r = b • (1 : Mat d ℂ) := by
  refine hi.scalar _ fun g => ?_
  have h1 : r g * MatrixValuedIntegral ν f r * r g⁻¹ = MatrixValuedIntegral ν f r := by
    rw [mul_MI_eq_MI_mul_left hI, MI_mul_eq_MI_mul_right (int_left hI _)]
    ext i j
    change ∫ x, f x * (r g * r x * r g⁻¹) i j ∂ν = ∫ x, f x * r x i j ∂ν
    rw [← hc g (fun x => f x * r x i j)]
    exact integral_congr_ae (.of_forall fun x => by simp only [hf, map_mul])
  calc r g * MatrixValuedIntegral ν f r = r g * MatrixValuedIntegral ν f r * (r g⁻¹ * r g) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]
    _ = MatrixValuedIntegral ν f r * r g := by rw [← mul_assoc, h1]

theorem conj_int [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] (S : Set G) (hS : MeasurableSet S) (h0 : ν S ≠ 0) (hT : ν S ≠ ⊤)
    (hinv : ∀ g x, g * x * g⁻¹ ∈ S ↔ x ∈ S) (g : G) (F : G → ℂ) : ∫ x, F (g * x * g⁻¹) ∂ν = ∫ x, F x ∂ν := by
  let e : G ≃* G := MulAut.conj g
  have hc : Continuous e := by
    change Continuous fun x => g * x * g⁻¹
    fun_prop
  have hs : Continuous e.symm := by
    change Continuous fun x => g⁻¹ * x * g
    fun_prop
  let e' : G ≃ₜ G := { toEquiv := e.toEquiv, continuous_toFun := hc, continuous_invFun := hs }
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν hc hs
  have h1 := Measure.isMulLeftInvariant_eq_smul (ν.map e) ν
  have h2 : (ν.map e) S = ν S := by
    rw [Measure.map_apply hc.measurable hS]
    congr 1
    ext x
    exact hinv g x
  have h3 : Measure.haarScalarFactor (ν.map e) ν = 1 := by
    have h4 := congrArg (fun m : Measure G => m S) h1
    simp only [h2, Measure.smul_apply] at h4
    have h5 : (1 : ENNReal) * ν S = ((Measure.haarScalarFactor (ν.map e) ν : NNReal) : ENNReal) * ν S := by
      rw [one_mul]; simpa [ENNReal.smul_def] using h4
    have := (ENNReal.mul_left_inj h0 hT).1 h5
    exact_mod_cast this.symm
  have h6 : ν.map e = ν := by rw [h3, one_smul] at h1; exact h1
  have h7 := e'.measurableEmbedding.integral_map (μ := ν) F
  change ∫ y, F y ∂(ν.map e) = _ at h7
  rw [h6] at h7
  exact h7.symm
end mat
end SimpleTraceFormula.DivisionAlgebraNormShell
end
section
open MeasureTheory Topology AdelicSymplecticBasics
open SimpleTraceFormula.BoundedConductorFiniteness
open scoped Classical
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.DivisionAlgebraNormShell
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]

theorem divisionNorm_mul (x y : D) : nm v (x * y) = nm v x * nm v y := by simp [nm, map_mul, norm_mul]
theorem divisionNorm_one : nm v (1 : D) = 1 := by simp [nm]
theorem divisionNorm_nonneg (x : D) : 0 ≤ nm v x := norm_nonneg _
theorem nm_neg (x : D) : nm v (-x) = nm v x := by
  have h : nm v (-1 : D) = 1 := by
    have h1 : nm v (-1 : D) * nm v (-1 : D) = 1 := by rw [← divisionNorm_mul]; simp [divisionNorm_one]
    have h2 := divisionNorm_nonneg (v := v) (-1 : D)
    nlinarith
  rw [← neg_one_mul, divisionNorm_mul, h, one_mul]
theorem divisionNorm_units_inv (u : Dˣ) : nm v ((u⁻¹ : Dˣ) : D) = (nm v (u : D))⁻¹ := by
  have h : nm v (u : D) * nm v ((u⁻¹ : Dˣ) : D) = 1 := by rw [← divisionNorm_mul]; simp [divisionNorm_one]
  exact eq_inv_of_mul_eq_one_right h
theorem divisionNorm_units_ne_zero (u : Dˣ) : nm v (u : D) ≠ 0 := by
  intro h0
  have h : nm v (u : D) * nm v ((u⁻¹ : Dˣ) : D) = 1 := by rw [← divisionNorm_mul]; simp [divisionNorm_one]
  simp [h0] at h
theorem divisionNorm_conj (g : Dˣ) (x : D) : nm v ((g : D) * x * ((g⁻¹ : Dˣ) : D)) = nm v x := by
  rw [divisionNorm_mul, divisionNorm_mul, divisionNorm_units_inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ (divisionNorm_units_ne_zero g), one_mul]

variable (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y))
include um
theorem add_mem_principalUnits_iff {x a : D} {m : ℕ} (ha : nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹) : a + x ∈ PrincipalUnitSet v m ↔ x ∈ PrincipalUnitSet v m := by
  constructor
  · intro h
    have e : x - 1 = (a + x - 1) + -a := by abel
    change nm v (x - 1) ≤ _
    rw [e]
    exact (um _ _).trans (max_le h (by rwa [nm_neg]))
  · intro h
    have e : a + x - 1 = a + (x - 1) := by abel
    change nm v (a + x - 1) ≤ _
    rw [e]
    exact (um _ _).trans (max_le ha h)

variable [TopologicalSpace D] [IsTopologicalRing D] [MeasurableSpace D] [BorelSpace D]
  (cont : Continuous (nm v : D → ℝ))
include cont
theorem isClosed_Um (m : ℕ) : IsClosed (PrincipalUnitSet v m : Set D) :=
  isClosed_le (cont.comp (continuous_id.sub continuous_const)) continuous_const

theorem FTe (ψ : AddChar D ℂ) (μ : Measure D) [μ.IsAddLeftInvariant] (m : ℕ) (y : D) :
    FT ψ μ ((PrincipalUnitSet v m).indicator 1) y =
      if ∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * y) = 1 then ψ y * μ.real (PrincipalUnitSet v m) else 0 := by
  split_ifs with h
  · have e : ∀ x, (PrincipalUnitSet v m).indicator (1 : D → ℂ) x * ψ (x * y) = (PrincipalUnitSet v m).indicator (fun _ => ψ y) x := by
      intro x
      by_cases hx : x ∈ PrincipalUnitSet v m
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        have e1 : x * y = (x - 1) * y + y := by noncomm_ring
        rw [e1, AddChar.map_add_eq_mul, h _ hx]
        simp
      · simp [hx]
    simp only [FT, e]
    rw [integral_indicator (isClosed_Um um cont m).measurableSet, setIntegral_const]
    simp [mul_comm]
  · push Not at h
    obtain ⟨a, ha, hne⟩ := h
    have e : FT ψ μ ((PrincipalUnitSet v m).indicator 1) y = ψ (a * y) * FT ψ μ ((PrincipalUnitSet v m).indicator 1) y := by
      unfold FT
      rw [← integral_const_mul]
      conv_lhs => rw [← integral_add_left_eq_self _ a]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change (PrincipalUnitSet v m).indicator (1 : D → ℂ) (a + x) * ψ ((a + x) * y) = ψ (a * y) * _
      rw [add_mul, AddChar.map_add_eq_mul]
      by_cases hx : x ∈ PrincipalUnitSet v m
      · rw [Set.indicator_of_mem ((add_mem_principalUnits_iff um ha).2 hx), Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem (fun h => hx ((add_mem_principalUnits_iff um ha).1 h)), Set.indicator_of_notMem hx]; simp
    have h0 : (1 - ψ (a * y)) * FT ψ μ ((PrincipalUnitSet v m).indicator 1) y = 0 := by linear_combination e
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne.symm)

variable {ψ : AddChar D ℂ} (hcz : ∀ x y, ψ (x * y) = ψ (y * x)) (μ : Measure D) [μ.IsAddLeftInvariant]
include hcz

theorem psi_conj (g : Dˣ) (z : D) : ψ ((g : D) * z * ((g⁻¹ : Dˣ) : D)) = ψ z := by
  rw [mul_assoc, hcz, mul_assoc]; simp

theorem shellFunction_congr {m : ℕ} {k : ℤ} {x x' : Dˣ} (h1 : nm v (x' : D) = nm v (x : D))
    (h2 : ψ ((x'⁻¹ : Dˣ) : D) = ψ ((x⁻¹ : Dˣ) : D))
    (h3 : (∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * ((x'⁻¹ : Dˣ) : D)) = 1) ↔
      ∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * ((x⁻¹ : Dˣ) : D)) = 1) :
    auxiliaryTransform v ψ μ m k x' = auxiliaryTransform v ψ μ m k x := by
  unfold auxiliaryTransform
  rw [h1, FTe um cont, FTe um cont, h2]
  simp only [h3]

theorem shf_conj_eq {m : ℕ} {k : ℤ} (g x : Dˣ) : auxiliaryTransform v ψ μ m k (g * x * g⁻¹) = auxiliaryTransform v ψ μ m k x := by
  have e : ((g * x * g⁻¹)⁻¹ : Dˣ) = g * x⁻¹ * g⁻¹ := by group
  refine shellFunction_congr um cont hcz μ ?_ ?_ ?_
  · simp only [Units.val_mul]; exact divisionNorm_conj g _
  · rw [e]; simp only [Units.val_mul]; exact psi_conj um cont hcz g _
  · rw [e]
    simp only [Units.val_mul]
    constructor
    · intro h a ha
      have h1 := h ((g : D) * a * ((g⁻¹ : Dˣ) : D)) (by rwa [divisionNorm_conj])
      have e2 : (g : D) * a * ((g⁻¹ : Dˣ) : D) * ((g : D) * ((x⁻¹ : Dˣ) : D) * ((g⁻¹ : Dˣ) : D)) =
          (g : D) * (a * ((x⁻¹ : Dˣ) : D)) * ((g⁻¹ : Dˣ) : D) := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      rwa [e2, psi_conj um cont hcz] at h1
    · intro h a ha
      have h1 := h (((g⁻¹ : Dˣ) : D) * a * (g : D)) (by
        have := divisionNorm_conj (v := v) g⁻¹ a
        rw [inv_inv] at this
        rw [this]; exact ha)
      have e2 : a * ((g : D) * ((x⁻¹ : Dˣ) : D) * ((g⁻¹ : Dˣ) : D)) =
          (g : D) * (((g⁻¹ : Dˣ) : D) * a * (g : D) * ((x⁻¹ : Dˣ) : D)) * ((g⁻¹ : Dˣ) : D) := by
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [e2, psi_conj um cont hcz]; exact h1

theorem shf_mul_left_eq {m : ℕ} {k : ℤ} {c₁ : ℤ} (hc1 : ∀ x : D, nm v x ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ → ψ x = 1) {u : Dˣ}
    (hu : nm v (u : D) = 1) {j : ℕ} (hj : nm v (((u⁻¹ : Dˣ) : D) - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹) (hk : c₁ ≤ k + j) (x : Dˣ) :
    auxiliaryTransform v ψ μ m k (u * x) = auxiliaryTransform v ψ μ m k x := by
  by_cases hx : nm v (x : D) = SymplecticTransfer.qv v ^ k
  · have e : ((u * x)⁻¹ : Dˣ) = x⁻¹ * u⁻¹ := mul_inv_rev _ _
    have q1 := SymplecticTransfer.one_lt_residueCard₇ v
    have q0 := SymplecticTransfer.residueCard_pos₃ v
    refine shellFunction_congr um cont hcz μ ?_ ?_ ?_
    · simp only [Units.val_mul]; rw [divisionNorm_mul, hu, one_mul]
    · rw [e, Units.val_mul]
      have e1 : ((x⁻¹ : Dˣ) : D) * ((u⁻¹ : Dˣ) : D) = ((x⁻¹ : Dˣ) : D) * (((u⁻¹ : Dˣ) : D) - 1) + ((x⁻¹ : Dˣ) : D) := by
        noncomm_ring
      rw [e1, AddChar.map_add_eq_mul, hc1, one_mul]
      rw [divisionNorm_mul, divisionNorm_units_inv, hx]
      calc (SymplecticTransfer.qv v ^ k)⁻¹ * nm v (((u⁻¹ : Dˣ) : D) - 1) ≤ (SymplecticTransfer.qv v ^ k)⁻¹ * (SymplecticTransfer.qv v ^ j)⁻¹ := by gcongr
        _ = (SymplecticTransfer.qv v ^ (k + j))⁻¹ := by
          rw [zpow_add₀ q0.ne', mul_inv, zpow_natCast]
        _ ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ := by
          gcongr
          exact q1.le
    · rw [e, Units.val_mul]
      have key : ∀ b : D, ψ (b * (((x⁻¹ : Dˣ) : D) * ((u⁻¹ : Dˣ) : D))) =
          ψ (((u⁻¹ : Dˣ) : D) * b * ((x⁻¹ : Dˣ) : D)) := fun b => by
        rw [← mul_assoc, hcz, mul_assoc]
      constructor
      · intro h a ha
        have h1 := h ((u : D) * a) (by rw [divisionNorm_mul, hu, one_mul]; exact ha)
        rw [key, ← mul_assoc, Units.inv_mul, one_mul] at h1
        exact h1
      · intro h a ha
        rw [key]
        exact h _ (by rw [divisionNorm_mul, divisionNorm_units_inv, hu]; simpa using ha)
  · have : nm v ((u * x : Dˣ) : D) ≠ SymplecticTransfer.qv v ^ k := by
      simp only [Units.val_mul]; rwa [divisionNorm_mul, hu, one_mul]
    simp only [auxiliaryTransform, if_neg hx, if_neg this]
end
end SimpleTraceFormula.DivisionAlgebraNormShell
end
section
open MeasureTheory Topology
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula.BoundedConductorFiniteness
open WeilDeligneTheory (Mat)
open scoped Classical
set_option linter.unusedSectionVars false
namespace SimpleTraceFormula.DivisionAlgebraNormShell
theorem r_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ} (r : G →* Mat d ℂ)
    (hr : IsOpen {g | r g = 1}) (i j : Fin d) : Continuous fun x => r x i j := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h1 : {g | r g = 1} ∈ 𝓝 (x₀⁻¹ * x₀) := by
    rw [inv_mul_cancel]; exact hr.mem_nhds (map_one r)
  have h2 : Filter.Tendsto (fun x => x₀⁻¹ * x) (𝓝 x₀) (𝓝 (x₀⁻¹ * x₀)) :=
    (continuous_const.mul continuous_id).continuousAt
  have h3 : ∀ᶠ x in 𝓝 x₀, r x i j = r x₀ i j := by
    filter_upwards [h2 h1] with x hx
    have h4 : r x₀⁻¹ * r x = 1 := by rw [← map_mul]; exact hx
    have h5 : r x = r x₀ := by
      calc r x = r x₀ * (r x₀⁻¹ * r x) := by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        _ = r x₀ := by rw [h4, mul_one]
    rw [h5]
  exact (continuousAt_const (y := r x₀ i j)).congr (h3.mono fun x hx => hx.symm)

section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D]

theorem nm_zero : nm v (0 : D) = 0 := by simp [nm]

def Sh (v : Pl F) (D : Type) [Ring D] [Algebra (Fv F v) D] (k : ℤ) : Set Dˣ := {x | nm v (x : D) = SymplecticTransfer.qv v ^ k}

variable (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y))
theorem nm_eq_of_nm_sub_lt {x y : D} (h : nm v (y - x) < nm v x) (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) :
    nm v y = nm v x := by
  have e1 : y = x + (y - x) := by abel
  have e2 : x = y + -(y - x) := by abel
  have h1 : nm v y ≤ nm v x := by
    rw [e1]; exact (um _ _).trans (max_le le_rfl h.le)
  have h2 := um y (-(y - x))
  rw [← e2, nm_neg] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h1.antisymm h3
  · exact absurd h3 (not_le.2 h)

variable [TopologicalSpace D] [IsTopologicalRing D] (cont : Continuous (nm v : D → ℝ))
include cont
theorem sh_closed (k : ℤ) : IsClosed (Sh v D k) :=
  isClosed_eq (cont.comp Units.continuous_val) continuous_const

include um
theorem sh_open (k : ℤ) : IsOpen (Sh v D k) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hc : Continuous fun y : Dˣ => nm v ((y : D) - (x : D)) :=
    cont.comp (Units.continuous_val.sub continuous_const)
  have h0 : 0 < nm v (x : D) := lt_of_le_of_ne (divisionNorm_nonneg _) (divisionNorm_units_ne_zero x).symm
  have ho : IsOpen {y : Dˣ | nm v ((y : D) - (x : D)) < nm v (x : D)} := isOpen_lt hc continuous_const
  have hm : x ∈ {y : Dˣ | nm v ((y : D) - (x : D)) < nm v (x : D)} := by
    simpa [nm_zero] using h0
  filter_upwards [ho.mem_nhds hm] with y hy
  change nm v (y : D) = _
  rw [nm_eq_of_nm_sub_lt hy um]; exact hx

omit um
theorem sh_compact [IsTopologicalGroup Dˣ] (wc : IsCompact (SimpleTraceFormula.UniformizerFundamentalDomain v D)) (wu : ∀ x : Dˣ, ∃ w : Dˣ, w * x ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D)
    (k : ℤ) : IsCompact (Sh v D k) := by
  rcases (Sh v D k).eq_empty_or_nonempty with h | ⟨x₀, h₀⟩
  · rw [h]; exact isCompact_empty
  obtain ⟨w, hw⟩ := wu x₀
  refine (wc.image (continuous_const.mul continuous_id : Continuous fun y : Dˣ => w⁻¹ * y)).of_isClosed_subset
    (sh_closed cont k) fun x hx => ⟨w * x, ?_, by simp⟩
  have e : nm v ((w * x : Dˣ) : D) = nm v ((w * x₀ : Dˣ) : D) := by
    simp only [Units.val_mul]; rw [divisionNorm_mul, divisionNorm_mul, hx, h₀]
  have h : (_ < nm v ((w * x₀ : Dˣ) : D)) ∧ nm v ((w * x₀ : Dˣ) : D) ≤ 1 := hw
  rw [← e] at h
  exact h

theorem psi_triv {ψ : AddChar D ℂ} (hψ : Continuous ψ) (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y))
    (nhd : ∀ V ∈ 𝓝 (0 : D), ∃ ε > 0, {x : D | nm v x ≤ ε} ⊆ V) :
    ∃ c₁ : ℕ, ∀ x : D, nm v x ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ → ψ x = 1 := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have hV : {x : D | ‖ψ x - 1‖ < 1 / 2} ∈ 𝓝 (0 : D) :=
    (isOpen_lt (continuous_norm.comp (hψ.sub continuous_const)) continuous_const).mem_nhds (by simp)
  obtain ⟨ε, ε0, hε⟩ := nhd _ hV
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one ε0 (inv_lt_one_of_one_lt₀ q1)
  refine ⟨c, ?_⟩
  rw [inv_pow] at hc
  have key : ∀ (t : ℕ) (y : D), nm v y ≤ (SymplecticTransfer.qv v ^ c)⁻¹ → (3 / 2 : ℝ) ^ t * ‖ψ y - 1‖ ≤ 1 / 2 := by
    intro t
    induction t with
    | zero =>
      intro y hy
      have : ‖ψ y - 1‖ < 1 / 2 := hε (hy.trans hc.le)
      simpa using this.le
    | succ t ih =>
      intro y hy
      have h1 := ih (y + y) ((um _ _).trans (max_le hy hy))
      have h2 : ‖ψ y - 1‖ < 1 / 2 := hε (hy.trans hc.le)
      have h3 : ψ (y + y) - 1 = (ψ y - 1) * (ψ y + 1) := by
        rw [AddChar.map_add_eq_mul]; ring
      have h4 : (3 / 2 : ℝ) ≤ ‖ψ y + 1‖ := by
        have e : (2 : ℂ) = (ψ y + 1) - (ψ y - 1) := by ring
        have := norm_sub_le (ψ y + 1) (ψ y - 1)
        rw [← e] at this
        have h5 : ‖(2 : ℂ)‖ = 2 := by simp
        linarith
      rw [h3, norm_mul] at h1
      have h6 : (3 / 2 : ℝ) ^ t * (‖ψ y - 1‖ * (3 / 2)) ≤ (3 / 2 : ℝ) ^ t * (‖ψ y - 1‖ * ‖ψ y + 1‖) := by gcongr
      calc (3 / 2 : ℝ) ^ (t + 1) * ‖ψ y - 1‖ = (3 / 2 : ℝ) ^ t * (‖ψ y - 1‖ * (3 / 2)) := by ring
        _ ≤ 1 / 2 := h6.trans h1
  intro x hx
  by_contra hne
  have a0 : 0 < ‖ψ x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / ‖ψ x - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := key t x hx
  rw [div_lt_iff₀ a0] at ht
  linarith

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ] [IsTopologicalGroup Dˣ]
  [SecondCountableTopology Dˣ] [LocallyCompactSpace Dˣ] [T2Space Dˣ] (ψ : AddChar D ℂ) (μ : Measure D) (ν : Measure Dˣ)

theorem continuous_fourier_indicator_principalUnits_inv [LocallyCompactSpace D] [IsFiniteMeasureOnCompacts μ] (hψ : Continuous ψ)
    (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D)) (m : ℕ) :
    Continuous fun x : Dˣ => FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) := by
  have e : ∀ y, FT ψ μ ((PrincipalUnitSet v m).indicator 1) y = ∫ a in PrincipalUnitSet v m, ψ (a * y) ∂μ := by
    intro y
    unfold FT
    rw [← integral_indicator (isClosed_Um um cont m).measurableSet]
    refine integral_congr_ae (.of_forall fun a => ?_)
    by_cases ha : a ∈ PrincipalUnitSet v m
    · simp [ha]
    · simp [ha]
  simp only [e]
  exact continuous_parametric_integral_of_continuous (f := fun (x : Dˣ) a => ψ (a * ((x⁻¹ : Dˣ) : D)))
    (hψ.comp (continuous_snd.mul (Units.continuous_val.comp continuous_fst.inv))) (hU m)

theorem integrable_shf_mul_matrixCoeff [LocallyCompactSpace D] [ν.IsHaarMeasure] [IsFiniteMeasureOnCompacts μ] (hψ : Continuous ψ)
    (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D)) (hS : ∀ k, IsCompact (Sh v D k)) {d : ℕ} {r : Dˣ →* Mat d ℂ}
    (hr : IsOpen {g | r g = 1}) (m : ℕ) (k : ℤ) (i j : Fin d) :
    Integrable (fun x => auxiliaryTransform v ψ μ m k x * r x i j) ν := by
  have e : (fun x => auxiliaryTransform v ψ μ m k x * r x i j) =
      (Sh v D k).indicator fun x => FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) * r x i j := by
    ext x
    by_cases hx : x ∈ Sh v D k
    · rw [Set.indicator_of_mem hx]
      have hx' : nm v (x : D) = SymplecticTransfer.qv v ^ k := hx
      simp only [auxiliaryTransform, if_pos hx']
    · rw [Set.indicator_of_notMem hx]
      have hx' : ¬ nm v (x : D) = SymplecticTransfer.qv v ^ k := hx
      simp only [auxiliaryTransform, if_neg hx', zero_mul]
  rw [e, integrable_indicator_iff (sh_closed cont k).measurableSet]
  exact ((continuous_fourier_indicator_principalUnits_inv cont ψ μ hψ um hU m).mul (r_cont r hr i j)).continuousOn.integrableOn_compact (hS k)
end
end SimpleTraceFormula.DivisionAlgebraNormShell
end
section
open MeasureTheory Topology
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula.BoundedConductorFiniteness
open WeilDeligneTheory (Mat)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraNormShell
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D]

def Ker (v : Pl F) (D : Type) [Ring D] [Algebra (Fv F v) D] : Subgroup Dˣ where
  carrier := {g | nm v (g : D) = 1}
  one_mem' := divisionNorm_one
  mul_mem' := fun {a b} (ha : nm v (a : D) = 1) (hb : nm v (b : D) = 1) => by
    change nm v ((a : D) * b) = 1
    rw [divisionNorm_mul, ha, hb, one_mul]
  inv_mem' := fun {a} (ha : nm v (a : D) = 1) => by
    change nm v ((a⁻¹ : Dˣ) : D) = 1
    rw [divisionNorm_units_inv, ha, inv_one]

instance : (Ker v D).Normal := ⟨fun x (hx : nm v (x : D) = 1) g => by
  change nm v ((g : D) * x * ((g⁻¹ : Dˣ) : D)) = 1
  rw [divisionNorm_conj]; exact hx⟩

theorem nm1 (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) {g : D} {j : ℕ} (hj : 1 ≤ j)
    (h : nm v (g - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹) : nm v g = 1 := by
  have q1 : (SymplecticTransfer.qv v ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) (by omega))
  rw [nm_eq_of_nm_sub_lt (x := 1) (by rw [divisionNorm_one]; exact h.trans_lt q1) um, divisionNorm_one]

def PrincipalUnitSubgroup (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (j : ℕ) (hj : 1 ≤ j) : Subgroup Dˣ where
  carrier := {g | nm v ((g : D) - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹}
  one_mem' := by
    change nm v ((1 : D) - 1) ≤ _
    rw [sub_self, nm_zero]; positivity [SymplecticTransfer.residueCard_pos₃ v]
  mul_mem' := fun {a b} (ha : nm v ((a : D) - 1) ≤ _) (hb : nm v ((b : D) - 1) ≤ _) => by
    change nm v ((a : D) * b - 1) ≤ _
    have e : (a : D) * b - 1 = a * (b - 1) + (a - 1) := by noncomm_ring
    rw [e]
    refine (um _ _).trans (max_le ?_ ha)
    rw [divisionNorm_mul, nm1 um hj ha, one_mul]; exact hb
  inv_mem' := fun {a} (ha : nm v ((a : D) - 1) ≤ _) => by
    change nm v (((a⁻¹ : Dˣ) : D) - 1) ≤ _
    have e : ((a⁻¹ : Dˣ) : D) - 1 = ((a⁻¹ : Dˣ) : D) * -((a : D) - 1) := by
      rw [mul_neg, mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e, divisionNorm_mul, nm_neg, divisionNorm_units_inv, nm1 um hj ha, inv_one, one_mul]
    exact ha

theorem normal_Uu (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (j : ℕ) (hj : 1 ≤ j) :
    (PrincipalUnitSubgroup um j hj).Normal := ⟨fun x (hx : nm v ((x : D) - 1) ≤ _) g => by
  change nm v ((g : D) * x * ((g⁻¹ : Dˣ) : D) - 1) ≤ _
  have e : (g : D) * x * ((g⁻¹ : Dˣ) : D) - 1 = (g : D) * ((x : D) - 1) * ((g⁻¹ : Dˣ) : D) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e, divisionNorm_conj]; exact hx⟩

variable [TopologicalSpace D] [IsTopologicalRing D] [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ] [IsTopologicalGroup Dˣ] [SecondCountableTopology Dˣ] [LocallyCompactSpace Dˣ]
  [T2Space Dˣ] {ψ : AddChar D ℂ} {μ : Measure D} {ν : Measure Dˣ} [μ.IsAddHaarMeasure] [ν.IsHaarMeasure]

structure Ctx (v : Pl F) [Algebra (Fv F v) D] (ψ : AddChar D ℂ) : Prop where
  um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)
  cont : Continuous (nm v : D → ℝ)
  hψ : Continuous ψ
  hcz : ∀ x y, ψ (x * y) = ψ (y * x)
  hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D)
  hS : ∀ k, IsCompact (Sh v D k)

variable (C : Ctx v ψ) {d : ℕ} {r : Dˣ →* Mat d ℂ} (hr : IsOpen {g | r g = 1})
include C hr

theorem sc (hi : WeilDeligneTheory.Irred r) (m : ℕ) (k : ℤ) : ∃ b : ℂ, shellCoefficient v ψ μ ν r m k = b • (1 : Mat d ℂ) := by
  change ∃ b : ℂ, MatrixValuedIntegral ν (auxiliaryTransform v ψ μ m k) r = b • (1 : Mat d ℂ)
  have h1 : (1 : Dˣ) ∈ Sh v D 0 := by
    change nm v (1 : D) = _
    simp [divisionNorm_one]
  refine conj_sc ν r hi (conj_int ν (Sh v D 0) (sh_closed C.cont 0).measurableSet
    ((sh_open C.um C.cont 0).measure_pos ν ⟨1, h1⟩).ne' (C.hS 0).measure_lt_top.ne fun g x => ?_)
    (fun g x => shf_conj_eq C.um C.cont C.hcz μ g x)
    (fun i j => integrable_shf_mul_matrixCoeff C.cont ψ μ ν C.hψ C.um C.hU C.hS hr m k i j)
  change nm v ((g : D) * x * ((g⁻¹ : Dˣ) : D)) = _ ↔ nm v (x : D) = _
  rw [divisionNorm_conj]

theorem van {c₁ : ℤ} (hc1 : ∀ x : D, nm v x ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ → ψ x = 1) (hi : WeilDeligneTheory.Irred r) (H : Subgroup Dˣ)
    [H.Normal] (hne : ∃ h ∈ H, r h ≠ 1) {j : ℕ}
    (hH : ∀ u ∈ H, nm v (u : D) = 1 ∧ nm v (((u⁻¹ : Dˣ) : D) - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹) (m : ℕ) {k : ℤ}
    (hk : c₁ ≤ k + j) : shellCoefficient v ψ μ ν r m k = 0 :=
  trans_zero ν r hi H hne
    (fun h hh x => shf_mul_left_eq C.um C.cont C.hcz μ hc1 (hH h hh).1 (hH h hh).2 hk x)
    (fun i j => integrable_shf_mul_matrixCoeff C.cont ψ μ ν C.hψ C.um C.hU C.hS hr m k i j)

omit hr
theorem low {x₀ : D} (hx : ψ x₀ ≠ 1) {c₂ : ℕ} (h2 : nm v x₀ ≤ SymplecticTransfer.qv v ^ c₂) (m : ℕ) {k : ℤ}
    (hk : k + m + c₂ ≤ 0) : shellCoefficient v ψ μ ν r m k = 0 := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have hz : ∀ x, auxiliaryTransform v ψ μ m k x = 0 := by
    intro x
    unfold auxiliaryTransform
    split_ifs with hx'
    · rw [FTe C.um C.cont, if_neg]
      intro hall
      apply hx
      have h3 := hall (x₀ * x) (by
        rw [divisionNorm_mul, hx']
        calc nm v x₀ * SymplecticTransfer.qv v ^ k ≤ SymplecticTransfer.qv v ^ c₂ * SymplecticTransfer.qv v ^ k := by gcongr
          _ = SymplecticTransfer.qv v ^ ((c₂ : ℤ) + k) := by rw [zpow_add₀ q0.ne', zpow_natCast]
          _ ≤ SymplecticTransfer.qv v ^ (-(m : ℤ)) := zpow_le_zpow_right₀ q1.le (by omega)
          _ = (SymplecticTransfer.qv v ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast])
      rwa [mul_assoc, Units.mul_inv, mul_one] at h3
    · rfl
  ext i j
  change ∫ x, auxiliaryTransform v ψ μ m k x * r x i j ∂ν = 0
  simp [hz]

include hr
theorem nonvan {c₁ : ℤ} (hc1 : ∀ x : D, nm v x ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ → ψ x = 1) (hall : ∀ h ∈ Ker v D, r h = 1)
    (hd : 0 < d) {x₀ : Dˣ} {k : ℤ} (hx0 : nm v (x₀ : D) = SymplecticTransfer.qv v ^ k) (hk : c₁ ≤ k) :
    shellCoefficient v ψ μ ν r 1 k ≠ 0 := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have hrx : ∀ x ∈ Sh v D k, r x = r x₀ := fun x (hx : nm v (x : D) = _) => by
    have h1 : x₀⁻¹ * x ∈ Ker v D := by
      change nm v (((x₀⁻¹ : Dˣ) : D) * x) = 1
      rw [divisionNorm_mul, divisionNorm_units_inv, hx, hx0, inv_mul_cancel₀ (zpow_ne_zero _ q0.ne')]
    calc r x = r x₀ * r (x₀⁻¹ * x) := by rw [← map_mul]; simp
      _ = r x₀ := by rw [hall _ h1, mul_one]
  have hkk : (SymplecticTransfer.qv v ^ k)⁻¹ ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ := by
    gcongr
    exact q1.le
  have hf : ∀ x ∈ Sh v D k, auxiliaryTransform v ψ μ 1 k x = μ.real (PrincipalUnitSet v 1) := fun x (hx : nm v (x : D) = _) => by
    unfold auxiliaryTransform
    rw [if_pos hx, FTe C.um C.cont, if_pos, hc1 _ (by rw [divisionNorm_units_inv, hx]; exact hkk), one_mul]
    intro a ha
    refine hc1 _ ?_
    rw [divisionNorm_mul, divisionNorm_units_inv, hx]
    have h1 : (SymplecticTransfer.qv v ^ 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using q1.le)
    calc nm v a * (SymplecticTransfer.qv v ^ k)⁻¹ ≤ 1 * (SymplecticTransfer.qv v ^ k)⁻¹ := by
          gcongr
          exact ha.trans h1
      _ ≤ _ := by rw [one_mul]; exact hkk
  have hm : MeasurableSet (Sh v D k) := (sh_closed C.cont k).measurableSet
  have e : ∀ i j, shellCoefficient v ψ μ ν r 1 k i j = (ν.real (Sh v D k) * μ.real (PrincipalUnitSet v 1) : ℝ) * r x₀ i j := by
    intro i j
    change ∫ x, auxiliaryTransform v ψ μ 1 k x * r x i j ∂ν = _
    have e1 : (fun x => auxiliaryTransform v ψ μ 1 k x * r x i j) =
        (Sh v D k).indicator fun _ => (μ.real (PrincipalUnitSet v 1) : ℂ) * r x₀ i j := by
      ext x
      by_cases hx : x ∈ Sh v D k
      · rw [Set.indicator_of_mem hx, hf x hx, hrx x hx]
      · have hx' : ¬ nm v (x : D) = SymplecticTransfer.qv v ^ k := hx
        rw [Set.indicator_of_notMem hx]
        simp only [auxiliaryTransform, if_neg hx', zero_mul]
    rw [e1, integral_indicator hm, setIntegral_const]
    simp [mul_assoc]
  have hν : 0 < ν.real (Sh v D k) :=
    ENNReal.toReal_pos ((sh_open C.um C.cont k).measure_pos ν ⟨x₀, hx0⟩).ne' (C.hS k).measure_lt_top.ne
  have hμ : 0 < μ.real (PrincipalUnitSet v 1) := by
    have ho : IsOpen {x : D | nm v (x - 1) < (SymplecticTransfer.qv v ^ 1)⁻¹} :=
      isOpen_lt (C.cont.comp (continuous_id.sub continuous_const)) continuous_const
    have h1 : (1 : D) ∈ {x : D | nm v (x - 1) < (SymplecticTransfer.qv v ^ 1)⁻¹} := by
      change nm v ((1 : D) - 1) < _
      rw [sub_self, nm_zero]; positivity [q0]
    have h2 := (ho.measure_pos μ ⟨1, h1⟩).trans_le (measure_mono fun x (hx : nm v (x - 1) < _) => le_of_lt hx :
      μ _ ≤ μ (PrincipalUnitSet v 1))
    exact ENNReal.toReal_pos h2.ne' (C.hU 1).measure_lt_top.ne
  intro h0
  have hz : r x₀ = 0 := by
    ext i j
    have h1 := congrFun (congrFun h0 i) j
    rw [e] at h1
    have h2 : ((ν.real (Sh v D k) * μ.real (PrincipalUnitSet v 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hν hμ).ne'
    exact (mul_eq_zero.1 h1).resolve_left h2
  have h1 : r (x₀ * x₀⁻¹) = 1 := by simp
  rw [map_mul, hz, zero_mul] at h1
  have h2 := congrFun (congrFun h1 ⟨0, hd⟩) ⟨0, hd⟩
  simp at h2
end
end SimpleTraceFormula.DivisionAlgebraNormShell
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def RamifiedCompletionProperties : Prop := GlB fun _ E _ _ B _ _ _ _ S => ∀ w : S,
  FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1) ∧ Nontrivial (LocalAlgebraAt B w.1) ∧ IsTopologicalRing (LocalAlgebraAt B w.1) ∧
  IsTopologicalGroup (LocalAlgebraAt B w.1)ˣ ∧ LocallyCompactSpace (LocalAlgebraAt B w.1) ∧ LocallyCompactSpace (LocalAlgebraAt B w.1)ˣ ∧
  T2Space (LocalAlgebraAt B w.1)ˣ ∧ SecondCountableTopology (LocalAlgebraAt B w.1)ˣ ∧
  (∀ x y : LocalAlgebraAt B w.1, BoundedConductorFiniteness.nm w.1 (x + y) ≤ max (BoundedConductorFiniteness.nm w.1 x) (BoundedConductorFiniteness.nm w.1 y)) ∧
  Continuous (BoundedConductorFiniteness.nm w.1 : LocalAlgebraAt B w.1 → ℝ) ∧ (∀ ε : ℝ, IsCompact {x : LocalAlgebraAt B w.1 | BoundedConductorFiniteness.nm w.1 x ≤ ε}) ∧
  (∀ k, IsCompact (DivisionAlgebraNormShell.Sh w.1 (LocalAlgebraAt B w.1) k)) ∧ (∀ m : ℕ, IsCompact (BoundedConductorFiniteness.PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1))) ∧
  ∀ V ∈ 𝓝 (1 : (LocalAlgebraAt B w.1)ˣ), ∃ j : ℕ, ∀ g : (LocalAlgebraAt B w.1)ˣ,
    BoundedConductorFiniteness.nm w.1 ((g : LocalAlgebraAt B w.1) - 1) ≤ (SymplecticTransfer.qv w.1 ^ j)⁻¹ → g ∈ V
end SimpleTraceFormula
end
end
section
open MeasureTheory Topology
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula.BoundedConductorFiniteness
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraNormShell
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D] [TopologicalSpace D] [IsTopologicalRing D]
  (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (cont : Continuous (nm v : D → ℝ))
  (cpt : ∀ ε : ℝ, IsCompact {x : D | nm v x ≤ ε})

include um cpt in
theorem psi_norm {ψ : AddChar D ℂ} (hψ : Continuous ψ) (y : D) : ‖ψ y‖ = 1 := by
  obtain ⟨C, hC⟩ := (cpt (nm v y)).exists_bound_of_continuousOn (f := fun z => ψ z) hψ.continuousOn
  have mem : ∀ k : ℕ, nm v ((k : ℕ) • y) ≤ nm v y := by
    intro k; induction k with
    | zero => simp [nm_zero]; exact divisionNorm_nonneg _
    | succ k ih => rw [succ_nsmul]; exact (um _ _).trans (max_le ih le_rfl)
  have pow_le : ∀ z : D, nm v z ≤ nm v y → ∀ k : ℕ, ‖ψ z‖ ^ k ≤ C := fun z hz k => by
    rw [← norm_pow, ← AddChar.map_nsmul_eq_pow]
    refine hC _ ?_
    have : nm v ((k : ℕ) • z) ≤ nm v z := by
      induction k with
      | zero => simp [nm_zero]; exact divisionNorm_nonneg _
      | succ k ih => rw [succ_nsmul]; exact (um _ _).trans (max_le ih le_rfl)
    exact this.trans hz
  have le1 : ∀ z : D, nm v z ≤ nm v y → ‖ψ z‖ ≤ 1 := fun z hz => by
    by_contra h; push Not at h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h
    exact absurd (pow_le z hz k) (not_le.2 hk)
  have h1 := le1 y le_rfl
  have h2 := le1 (-y) (by rw [nm_neg])
  rw [AddChar.map_neg_eq_inv, norm_inv] at h2
  have hne : ψ y ≠ 0 := fun h => by
    have := ψ.map_add_eq_mul y (-y)
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
    exact one_ne_zero this
  have hpos : 0 < ‖ψ y‖ := norm_pos_iff.2 hne
  have := (inv_le_one₀ hpos).1 h2
  linarith

section meas
variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ] [IsTopologicalGroup Dˣ]
  [SecondCountableTopology Dˣ] [LocallyCompactSpace Dˣ] [T2Space Dˣ] [LocallyCompactSpace D]
  {ψ : AddChar D ℂ} (hψ : Continuous ψ) (hcz : ∀ x y, ψ (x * y) = ψ (y * x)) {μ : Measure D} {ν : Measure Dˣ}
  [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] (hU : ∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D)) (hS : ∀ k, IsCompact (Sh v D k))

include hψ um cont hU hS in
theorem integrable_shf (m : ℕ) (k : ℤ) : Integrable (auxiliaryTransform v ψ μ m k) ν := by
  have := integrable_shf_mul_matrixCoeff cont ψ μ ν hψ um hU hS (r := (1 : Dˣ →* WeilDeligneTheory.Mat 1 ℂ)) (by simp) m k 0 0
  simpa using this

include hψ um cont cpt in
theorem norm_shf_le_indicator (m : ℕ) (k : ℤ) (x : Dˣ) :
    ‖auxiliaryTransform v ψ μ m k x‖ ≤ (Sh v D k).indicator (fun _ => μ.real (PrincipalUnitSet v m)) x := by
  unfold auxiliaryTransform
  split_ifs with h
  · rw [Set.indicator_of_mem (show x ∈ Sh v D k from h), FTe um cont]
    split_ifs
    · rw [norm_mul, psi_norm um cpt hψ, one_mul, Complex.norm_of_nonneg measureReal_nonneg]
    · simp
  · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ => measureReal_nonneg) _

include cont in
theorem sh_meas (k : ℤ) : ν.real (Sh v D k) ≤ ν.real (Sh v D 0) := by
  rcases (Sh v D k).eq_empty_or_nonempty with h | ⟨x0, h0⟩
  · rw [h]; simp
  have e : (fun y => x0 * y) ⁻¹' Sh v D k = Sh v D 0 := by
    ext y
    simp only [Set.mem_preimage]
    change nm v ((x0 * y : Dˣ) : D) = _ ↔ nm v (y : D) = _
    have hx : nm v (x0 : D) = SymplecticTransfer.qv v ^ k := h0
    rw [Units.val_mul, divisionNorm_mul, hx, zpow_zero]
    have : SymplecticTransfer.qv v ^ k ≠ 0 := zpow_ne_zero _ (SymplecticTransfer.residueCard_pos₃ v).ne'
    constructor
    · intro h; exact mul_left_cancel₀ this (h.trans (mul_one _).symm)
    · intro h; rw [h, mul_one]
  rw [← e, measureReal_def, measureReal_def, measure_preimage_mul]

include hψ um cont cpt hU hS in
theorem integral_norm_shf_le (m : ℕ) (k : ℤ) : ∫ x, ‖auxiliaryTransform v ψ μ m k x‖ ∂ν ≤ μ.real (PrincipalUnitSet v m) * ν.real (Sh v D 0) := by
  calc ∫ x, ‖auxiliaryTransform v ψ μ m k x‖ ∂ν ≤ ∫ x, (Sh v D k).indicator (fun _ => μ.real (PrincipalUnitSet v m)) x ∂ν :=
        integral_mono (integrable_shf um cont hψ hU hS m k).norm
          ((continuous_const.continuousOn.integrableOn_compact (hS k)).integrable_indicator (sh_closed cont k).measurableSet)
          (norm_shf_le_indicator um cont cpt hψ m k)
    _ = μ.real (PrincipalUnitSet v m) * ν.real (Sh v D k) := by
        rw [integral_indicator (sh_closed cont k).measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sh_meas cont k) measureReal_nonneg
end meas
end SimpleTraceFormula.DivisionAlgebraNormShell
end
end
section
open MeasureTheory Topology
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
theorem auxiliaryItem₄ (hD : DivisionAlgebraUnitsProperties) : LocalGaussShells := by
  intro F _ _ v n D _ _ _ _ _ hn hdiv hc hd
  obtain ⟨tg, lc, t2, sc', -, wc, -, wu, -⟩ := hD F v n D hn hdiv hc hd
  obtain ⟨um, cont, cpt, nhd⟩ := DivisionAlgebraNormShell.facts v hn hdiv hc hd
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  have tr : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (Fv F v) D
  have lcD : LocallyCompactSpace D := (cpt 1).locallyCompactSpace_of_mem_nhds_of_addGroup (x := 0)
    (Filter.mem_of_superset ((isOpen_lt cont continuous_const).mem_nhds (by
      change nm v (0 : D) < 1
      rw [DivisionAlgebraNormShell.nm_zero]; exact one_pos)) fun x (hx : nm v x < 1) => show nm v x ≤ 1 from le_of_lt hx)
  intro _ _ _ _ ψ μ ν hψ hμ hν
  obtain ⟨hψc, hcz, hnd⟩ := hψ
  have C : DivisionAlgebraNormShell.Ctx v ψ :=
    { um := um, cont := cont, hψ := hψc, hcz := hcz
      hU := fun m => ((cpt ((SymplecticTransfer.qv v ^ m)⁻¹)).image
        (continuous_id.add continuous_const : Continuous fun x : D => x + 1)).of_isClosed_subset
        (DivisionAlgebraNormShell.isClosed_Um um cont m) fun x hx => ⟨x - 1, hx, by simp⟩
      hS := fun k => DivisionAlgebraNormShell.sh_compact cont wc (fun x => by
        obtain ⟨j, hj, -⟩ := wu x
        exact ⟨_, hj⟩) k }
  obtain ⟨c₁, hc1⟩ := DivisionAlgebraNormShell.psi_triv cont hψc um nhd
  have hc1' : ∀ x : D, nm v x ≤ (SymplecticTransfer.qv v ^ (c₁ : ℤ))⁻¹ → ψ x = 1 := by simpa only [zpow_natCast] using hc1
  obtain ⟨x₀, hx₀⟩ := hnd 1 one_ne_zero
  rw [mul_one] at hx₀
  obtain ⟨c₂, h2⟩ := pow_unbounded_of_one_lt (nm v x₀) q1
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = n ^ 2 * c₁ := ⟨_, rfl⟩
  have htc : c₁ ≤ t := ht ▸ Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨1, (c₁ : ℤ) + c₂ + t, one_pos, fun d r m hi hm _ h2' =>
    ⟨fun k g x => DivisionAlgebraNormShell.shf_conj_eq um cont hcz μ g x, fun k => DivisionAlgebraNormShell.sc C hi.1 hi.2 m k, fun k hk => ?_, fun k hk => ?_⟩⟩
  · by_contra hlt
    refine hk (DivisionAlgebraNormShell.low C hx₀ h2.le m ?_)
    push_cast at hlt
    omega
  · rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      by_cases hne : ∃ h ∈ DivisionAlgebraNormShell.Ker v D, r h ≠ 1
      · refine ⟨k, ?_, hk⟩
        by_contra hlt
        refine hk (DivisionAlgebraNormShell.van C hi.1 hc1' hi.2 (DivisionAlgebraNormShell.Ker v D) hne (j := 0) (fun u hu => ⟨hu, ?_⟩) 1 ?_)
        · have hu' : nm v (u : D) = 1 := hu
          rw [sub_eq_add_neg]
          refine (um _ _).trans (max_le ?_ ?_)
          · rw [DivisionAlgebraNormShell.divisionNorm_units_inv, hu']; simp
          · rw [DivisionAlgebraNormShell.nm_neg, DivisionAlgebraNormShell.divisionNorm_one]; simp
        · simp at hlt ⊢
          omega
      · push Not at hne
        let w : (Fv F v)ˣ := SymplecticTransfer.unif v ^ (-(c₁ : ℤ))
        have hw : ‖(w : Fv F v)‖ = SymplecticTransfer.qv v ^ (c₁ : ℤ) := by
          rw [SymplecticTransfer.norm_unif_zpow, neg_neg]
        have hx : nm v ((Units.map (algebraMap (Fv F v) D).toMonoidHom w : Dˣ) : D) = SymplecticTransfer.qv v ^ (t : ℤ) := by
          change ‖Algebra.norm (Fv F v) (algebraMap (Fv F v) D (w : Fv F v))‖ = _
          rw [Algebra.norm_algebraMap, norm_pow, hd, hw, ht, ← zpow_natCast, ← zpow_mul]
          congr 1
          push_cast
          ring
        refine ⟨t, ?_, DivisionAlgebraNormShell.nonvan C hi.1 hc1' hne hi.2.1 hx (by exact_mod_cast htc)⟩
        simp
        omega
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have hj : 1 ≤ j := by omega
      obtain ⟨g, hg, hrg⟩ := h2' h
      simp only [Nat.add_sub_cancel] at hg
      have := DivisionAlgebraNormShell.normal_Uu um j hj
      refine ⟨k, ?_, hk⟩
      by_contra hlt
      refine hk (DivisionAlgebraNormShell.van C hi.1 hc1' hi.2 (DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj) ⟨g, hg, hrg⟩ (j := j)
        (fun u hu => ⟨DivisionAlgebraNormShell.nm1 um hj hu, (DivisionAlgebraNormShell.PrincipalUnitSubgroup um j hj).inv_mem hu⟩) (j + 1) ?_)
      simp only [Nat.add_sub_cancel, one_mul] at hlt
      omega
end BoundedConductorFiniteness
end SimpleTraceFormula
end
section
open Topology AdelicSymplecticBasics Filter
open SimpleTraceFormula.BoundedConductorFiniteness (nm)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace IsotypicTrace
def HasOpenNormalSubgroupBasis (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, J.Normal ∧ IsOpen (J : Set G) ∧ (J : Set G) ⊆ U

theorem nhdsBasis_pi {ι : Type} [Fintype ι] {G : ι → Type} [∀ k, Group (G k)] [∀ k, TopologicalSpace (G k)]
    (h : ∀ k, HasOpenNormalSubgroupBasis (G k)) : HasOpenNormalSubgroupBasis (∀ k, G k) := fun U hU => by
  rw [nhds_pi, mem_pi'] at hU
  obtain ⟨I, t, ht, s⟩ := hU
  choose J n a c using fun k => h k _ (ht k)
  exact ⟨Subgroup.pi Set.univ J, ⟨fun x hx g k _ => (n k).conj_mem _ (hx k trivial) (g k)⟩,
    isOpen_set_pi Set.finite_univ fun k _ => a k, fun x hx => s fun k _ => c k (hx k trivial)⟩

theorem nhdsBasis_units {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ} {D : Type} [Ring D] [Algebra (Fv F v) D]
    [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D] (hn : 0 < n)
    (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hc : Algebra.IsCentral (Fv F v) D) (hd : Module.finrank (Fv F v) D = n ^ 2)
    (tg : IsTopologicalGroup Dˣ) : HasOpenNormalSubgroupBasis Dˣ := fun U hU => by
  obtain ⟨um, cont, -, nhd⟩ := DivisionAlgebraNormShell.facts v hn hdiv hc hd
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  have tr : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (Fv F v) D
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨t, ht, s⟩ := hU
  rw [map_one, Prod.one_eq_mk, mem_nhds_prod_iff] at ht
  obtain ⟨A, hA, B', hB, st⟩ := ht
  have hB2 : MulOpposite.op ⁻¹' B' ∈ 𝓝 (1 : D) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB
  have hP : (fun x : D => x + 1) ⁻¹' (A ∩ MulOpposite.op ⁻¹' B') ∈ 𝓝 (0 : D) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using inter_mem hA hB2)
  obtain ⟨ε, ε0, hε⟩ := nhd _ hP
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ε⁻¹ q1
  have hq : (SymplecticTransfer.qv v ^ (m + 1))⁻¹ ≤ ε := by
    refine inv_le_of_inv_le₀ ε0 (hm.le.trans ?_)
    exact pow_le_pow_right₀ q1.le (by omega)
  have hj : 1 ≤ m + 1 := by omega
  have pos : 0 < (SymplecticTransfer.qv v ^ (m + 1))⁻¹ := by positivity
  have mem : ∀ g ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj, (g : D) ∈ A ∩ MulOpposite.op ⁻¹' B' := fun g hg => by
    have h1 : nm v ((g : D) - 1) ≤ _ := hg
    simpa using hε (show (g : D) - 1 ∈ {x : D | nm v x ≤ ε} from h1.trans hq)
  refine ⟨DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj, DivisionAlgebraNormShell.normal_Uu um _ hj, ?_, fun g hg => s ?_⟩
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset (IsOpen.mem_nhds (s := {g : Dˣ | nm v ((g : D) - 1) < (SymplecticTransfer.qv v ^ (m + 1))⁻¹})
      (isOpen_lt (cont.comp (Units.continuous_val.sub continuous_const)) continuous_const) ?_) fun g hg => ?_)
    · change nm v (((1 : Dˣ) : D) - 1) < _
      rw [Units.val_one, sub_self, DivisionAlgebraNormShell.nm_zero]; exact pos
    · exact le_of_lt (show nm v ((g : D) - 1) < (SymplecticTransfer.qv v ^ (m + 1))⁻¹ from hg)
  · exact st ⟨(mem g hg).1, (mem _ ((DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj).inv_mem hg)).2⟩
end IsotypicTrace
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open SimpleTraceFormula.BoundedConductorFiniteness (nm PrincipalUnitSet)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace LocalDivisionCompletion
theorem nhd_one {F : Type} [Field F] [NumberField F] (v : Pl F) {D : Type} [Ring D] [Algebra (Fv F v) D]
    [FiniteDimensional (Fv F v) D] [Nontrivial D] [TopologicalSpace D] [IsTopologicalRing D]
    (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y))
    (nhd : ∀ V ∈ 𝓝 (0 : D), ∃ ε > 0, {x : D | nm v x ≤ ε} ⊆ V) (V : Set Dˣ) (hV : V ∈ 𝓝 (1 : Dˣ)) :
    ∃ j : ℕ, ∀ g : Dˣ, nm v ((g : D) - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹ → g ∈ V := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap, mem_comap] at hV
  obtain ⟨t, ht, s⟩ := hV
  rw [map_one, Prod.one_eq_mk, mem_nhds_prod_iff] at ht
  obtain ⟨A, hA, B', hB, st⟩ := ht
  have hB2 : MulOpposite.op ⁻¹' B' ∈ 𝓝 (1 : D) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB
  have hP : (fun x : D => x + 1) ⁻¹' (A ∩ MulOpposite.op ⁻¹' B') ∈ 𝓝 (0 : D) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using inter_mem hA hB2)
  obtain ⟨ε, ε0, hε⟩ := nhd _ hP
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ε⁻¹ q1
  have hq : (SymplecticTransfer.qv v ^ (m + 1))⁻¹ ≤ ε := by
    refine inv_le_of_inv_le₀ ε0 (hm.le.trans ?_)
    exact pow_le_pow_right₀ q1.le (by omega)
  have hj : 1 ≤ m + 1 := by omega
  have mem : ∀ g ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj, (g : D) ∈ A ∩ MulOpposite.op ⁻¹' B' := fun g hg => by
    have h1 : nm v ((g : D) - 1) ≤ _ := hg
    simpa using hε (show (g : D) - 1 ∈ {x : D | nm v x ≤ ε} from h1.trans hq)
  refine ⟨m + 1, fun g hg => s ?_⟩
  have hg' : g ∈ DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj := hg
  exact st ⟨(mem g hg').1, (mem _ ((DivisionAlgebraNormShell.PrincipalUnitSubgroup um (m + 1) hj).inv_mem hg')).2⟩

theorem loc (hD : DivisionAlgebraUnitsProperties) {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ} {D : Type} [Ring D]
    [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
    (hn : 0 < n) (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hc : Algebra.IsCentral (Fv F v) D)
    (hd : Module.finrank (Fv F v) D = n ^ 2) :
    FiniteDimensional (Fv F v) D ∧ Nontrivial D ∧ IsTopologicalRing D ∧
    IsTopologicalGroup Dˣ ∧ LocallyCompactSpace D ∧ LocallyCompactSpace Dˣ ∧
    T2Space Dˣ ∧ SecondCountableTopology Dˣ ∧
    (∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) ∧
    Continuous (nm v : D → ℝ) ∧ (∀ ε : ℝ, IsCompact {x : D | nm v x ≤ ε}) ∧
    (∀ k, IsCompact (DivisionAlgebraNormShell.Sh v D k)) ∧ (∀ m : ℕ, IsCompact (PrincipalUnitSet v m : Set D)) ∧
    ∀ V ∈ 𝓝 (1 : Dˣ), ∃ j : ℕ, ∀ g : Dˣ, nm v ((g : D) - 1) ≤ (SymplecticTransfer.qv v ^ j)⁻¹ → g ∈ V := by
  obtain ⟨tg, lc, t2, sc', -, wc, -, wu, -⟩ := hD F v n D hn hdiv hc hd
  obtain ⟨um, cont, cpt, nhd⟩ := DivisionAlgebraNormShell.facts v hn hdiv hc hd
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  have tr : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (Fv F v) D
  have lcD : LocallyCompactSpace D := (cpt 1).locallyCompactSpace_of_mem_nhds_of_addGroup (x := 0)
    (Filter.mem_of_superset ((isOpen_lt cont continuous_const).mem_nhds (by
      change nm v (0 : D) < 1
      rw [DivisionAlgebraNormShell.nm_zero]; exact one_pos)) fun x (hx : nm v x < 1) => show nm v x ≤ 1 from le_of_lt hx)
  exact ⟨inferInstance, nt, tr, tg, lcD, lc, t2, sc', um, cont, cpt,
    fun k => DivisionAlgebraNormShell.sh_compact cont wc (fun x => by
      obtain ⟨j, hj, -⟩ := wu x
      exact ⟨_, hj⟩) k,
    fun m => ((cpt ((SymplecticTransfer.qv v ^ m)⁻¹)).image
      (continuous_id.add continuous_const : Continuous fun x : D => x + 1)).of_isClosed_subset
      (isClosed_le (cont.comp (continuous_id.sub continuous_const)) continuous_const) fun x hx => ⟨x - 1, hx, by simp⟩,
    nhd_one v um nhd⟩
end LocalDivisionCompletion
namespace BoundedConductorFiniteness
theorem ramifiedCompletionProperties_holds (hS : DivisionIdeleGroupProperties) (hD : DivisionAlgebraUnitsProperties) : RamifiedCompletionProperties := by
  intro n E _ _ _ B _ _ _ A S hn hc hd hdiv hspl w
  obtain ⟨-, -, -, hmt, hcd, -⟩ := hS n E B A S hn hc hd hdiv hspl
  have := hmt w.1
  exact LocalDivisionCompletion.loc hD w.1 (n := n) (by omega) (hdiv w.1 w.2) (hcd w.1).1 (hcd w.1).2
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open MeasureTheory Topology
open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory (Mat)
open scoped Classical
namespace SimpleTraceFormula
namespace PoissonOperatorIdentity
open BoundedConductorFiniteness
theorem loc (hD : DivisionAlgebraUnitsProperties) : LocalDivisionUnitsFacts := by
  intro F _ _ v n D _ _ _ _ _ hn hdiv hc hd
  obtain ⟨tg, lc, t2, sc', -, wc, -, wu, -⟩ := hD F v n D hn hdiv hc hd
  obtain ⟨um, cont, cpt, nhd⟩ := DivisionAlgebraNormShell.facts v hn hdiv hc hd
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  have tr : IsTopologicalRing D := IsModuleTopology.isTopologicalRing (Fv F v) D
  have lcD : LocallyCompactSpace D := (cpt 1).locallyCompactSpace_of_mem_nhds_of_addGroup (x := 0)
    (Filter.mem_of_superset ((isOpen_lt cont continuous_const).mem_nhds (by
      change nm v (0 : D) < 1
      rw [DivisionAlgebraNormShell.nm_zero]; exact one_pos)) fun x (hx : nm v x < 1) => show nm v x ≤ 1 from le_of_lt hx)
  intro _ _ _ _ ψ μ ν hψ hμ hν
  obtain ⟨hψc, hcz, hnd⟩ := hψ
  have C : DivisionAlgebraNormShell.Ctx v ψ :=
    { um := um, cont := cont, hψ := hψc, hcz := hcz
      hU := fun m => ((cpt ((SymplecticTransfer.qv v ^ m)⁻¹)).image
        (continuous_id.add continuous_const : Continuous fun x : D => x + 1)).of_isClosed_subset
        (DivisionAlgebraNormShell.isClosed_Um um cont m) fun x hx => ⟨x - 1, hx, by simp⟩
      hS := fun k => DivisionAlgebraNormShell.sh_compact cont wc (fun x => by
        obtain ⟨j, hj, -⟩ := wu x
        exact ⟨_, hj⟩) k }
  obtain ⟨x₀, hx₀⟩ := hnd 1 one_ne_zero
  rw [mul_one] at hx₀
  obtain ⟨c₂, h2⟩ := pow_unbounded_of_one_lt (nm v x₀) q1
  have hmeasU : ∀ m : ℕ, MeasurableSet (PrincipalUnitSet v m : Set D) := fun m => (DivisionAlgebraNormShell.isClosed_Um um cont m).measurableSet
  have hft : ∀ (m : ℕ) (y : D), FT ψ μ ((PrincipalUnitSet v m).indicator 1) y ≠ 0 →
      (∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * y) = 1) ∧
        FT ψ μ ((PrincipalUnitSet v m).indicator 1) y = ψ y * μ.real (PrincipalUnitSet v m) := by
    intro m y h
    rw [DivisionAlgebraNormShell.FTe um cont] at h ⊢
    by_cases hall : ∀ a : D, nm v a ≤ (SymplecticTransfer.qv v ^ m)⁻¹ → ψ (a * y) = 1
    · exact ⟨hall, if_pos hall⟩
    · exact absurd (if_neg hall) h
  have hlow : ∀ (m : ℕ) (x : Dˣ), FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) ≠ 0 →
      SymplecticTransfer.qv v ^ (-(m : ℤ) - c₂) ≤ nm v (x : D) := by
    intro m x h
    by_contra hlt
    refine hx₀ ?_
    have h3 := (hft m _ h).1 (x₀ * x) (by
      rw [DivisionAlgebraNormShell.divisionNorm_mul]
      calc nm v x₀ * nm v (x : D) ≤ SymplecticTransfer.qv v ^ c₂ * SymplecticTransfer.qv v ^ (-(m : ℤ) - c₂) := by
            gcongr
            · exact DivisionAlgebraNormShell.divisionNorm_nonneg _
            · exact (not_le.1 hlt).le
        _ = (SymplecticTransfer.qv v ^ m)⁻¹ := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ q0.ne']
            congr 1
            ring)
    rwa [mul_assoc, Units.mul_inv, mul_one] at h3
  have hsh : ∀ k : ℤ, ν (DivisionAlgebraNormShell.Sh v D k) ≤ ν (DivisionAlgebraNormShell.Sh v D 0) := by
    intro k
    rcases (DivisionAlgebraNormShell.Sh v D k).eq_empty_or_nonempty with h | ⟨x₁, h₁⟩
    · rw [h]; simp
    have e : DivisionAlgebraNormShell.Sh v D k = (fun x => x₁⁻¹ * x) ⁻¹' DivisionAlgebraNormShell.Sh v D 0 := by
      ext x
      have h₁' : nm v (x₁ : D) = SymplecticTransfer.qv v ^ k := h₁
      have hne := DivisionAlgebraNormShell.divisionNorm_units_ne_zero (v := v) x₁
      change nm v (x : D) = _ ↔ nm v ((x₁⁻¹ * x : Dˣ) : D) = _
      rw [Units.val_mul, DivisionAlgebraNormShell.divisionNorm_mul, DivisionAlgebraNormShell.divisionNorm_units_inv, ← h₁', zpow_zero, inv_mul_eq_one₀ hne, eq_comm]
    rw [e, measure_preimage_mul]
  refine ⟨q1, fun x => ?_, fun m hm => ⟨fun x hx => ?_, ?_, ?_, ?_, ⟨_, hlow m⟩, ?_⟩⟩
  · have h : Algebra.norm (Fv F v) (x : D) ≠ 0 := fun h => DivisionAlgebraNormShell.divisionNorm_units_ne_zero (v := v) x (by simp [nm, h])
    exact SymplecticTransfer.exists_norm_zpow h
  · refine (DivisionAlgebraNormShell.nm_eq_of_nm_sub_lt (x := (1 : D)) (y := (x : D)) ?_ um).trans DivisionAlgebraNormShell.divisionNorm_one
    rw [DivisionAlgebraNormShell.divisionNorm_one]
    exact lt_of_le_of_lt hx (inv_lt_one_of_one_lt₀ (one_lt_pow₀ q1 (by omega)))
  · exact (measurable_one.indicator (hmeasU m)).comp Units.continuous_val.measurable
  · have hTc : IsClosed {x : Dˣ | (x : D) ∈ PrincipalUnitSet v m} := (DivisionAlgebraNormShell.isClosed_Um um cont m).preimage Units.continuous_val
    have hTs : {x : Dˣ | (x : D) ∈ PrincipalUnitSet v m} ⊆ DivisionAlgebraNormShell.Sh v D 0 := fun x hx => by
      refine ((DivisionAlgebraNormShell.nm_eq_of_nm_sub_lt (x := (1 : D)) (y := (x : D)) ?_ um).trans DivisionAlgebraNormShell.divisionNorm_one).trans (by simp)
      rw [DivisionAlgebraNormShell.divisionNorm_one]
      exact lt_of_le_of_lt hx (inv_lt_one_of_one_lt₀ (one_lt_pow₀ q1 (by omega)))
    have hT := (C.hS 0).of_isClosed_subset hTc hTs
    have e : (fun x : Dˣ => (PrincipalUnitSet v m).indicator 1 (x : D) : Dˣ → ℂ) =
        {x : Dˣ | (x : D) ∈ PrincipalUnitSet v m}.indicator fun _ => 1 := by
      ext x
      by_cases hx : (x : D) ∈ PrincipalUnitSet v m
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ {x : Dˣ | (x : D) ∈ PrincipalUnitSet v m} from hx)]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ {x : Dˣ | (x : D) ∈ PrincipalUnitSet v m} from hx)]
    rw [e, integrable_indicator_iff hTc.measurableSet]
    exact continuous_const.continuousOn.integrableOn_compact hT
  · have e : ∀ y, FT ψ μ ((PrincipalUnitSet v m).indicator 1) y = ∫ a in PrincipalUnitSet v m, ψ (a * y) ∂μ := by
      intro y
      unfold FT
      rw [← integral_indicator (hmeasU m)]
      refine integral_congr_ae (.of_forall fun a => ?_)
      by_cases ha : a ∈ PrincipalUnitSet v m
      · simp [ha]
      · simp [ha]
    obtain ⟨c₁, hc1⟩ := DivisionAlgebraNormShell.psi_triv cont hψc um nhd
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hmem : {y' : D | nm v (y' - y) < (SymplecticTransfer.qv v ^ c₁)⁻¹} ∈ 𝓝 y :=
      (isOpen_lt (cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by
        change nm v (y - y) < _
        rw [sub_self, DivisionAlgebraNormShell.nm_zero]; positivity)
    have h3 : ∀ᶠ y' in 𝓝 y, FT ψ μ ((PrincipalUnitSet v m).indicator 1) y' = FT ψ μ ((PrincipalUnitSet v m).indicator 1) y := by
      filter_upwards [hmem] with y' hy'
      rw [e, e]
      refine setIntegral_congr_fun (hmeasU m) fun a ha => ?_
      have ha1 : nm v a ≤ 1 := by
        have e2 : a = (a - 1) + 1 := by abel
        rw [e2]
        refine (um _ _).trans (max_le ?_ DivisionAlgebraNormShell.divisionNorm_one.le)
        exact le_trans ha (inv_le_one_of_one_le₀ (one_le_pow₀ q1.le))
      have e1 : a * y' = a * y + a * (y' - y) := by noncomm_ring
      have h4 : ψ (a * (y' - y)) = 1 := by
        refine hc1 _ ?_
        rw [DivisionAlgebraNormShell.divisionNorm_mul]
        have h5 : nm v (y' - y) ≤ (SymplecticTransfer.qv v ^ c₁)⁻¹ := le_of_lt hy'
        calc nm v a * nm v (y' - y) ≤ 1 * (SymplecticTransfer.qv v ^ c₁)⁻¹ :=
              mul_le_mul ha1 h5 (DivisionAlgebraNormShell.divisionNorm_nonneg _) zero_le_one
          _ = _ := one_mul _
      change ψ (a * y') = ψ (a * y)
      rw [e1, AddChar.map_add_eq_mul, h4, mul_one]
    exact (continuousAt_const (y := FT ψ μ ((PrincipalUnitSet v m).indicator 1) y)).congr (h3.mono fun x hx => hx.symm)
  · obtain ⟨M, hM⟩ := (cpt ((SymplecticTransfer.qv v ^ (-(m : ℤ) - c₂))⁻¹)).exists_bound_of_continuousOn hψc.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by
      change nm v (0 : D) ≤ _
      rw [DivisionAlgebraNormShell.nm_zero]; positivity))
    have hU0 : 0 ≤ μ.real (PrincipalUnitSet v m) := measureReal_nonneg
    refine ⟨M * μ.real (PrincipalUnitSet v m) * ν.real (DivisionAlgebraNormShell.Sh v D 0), fun k => ?_⟩
    have hint : Integrable (auxiliaryTransform v ψ μ m k) ν := by
      have := DivisionAlgebraNormShell.integrable_shf_mul_matrixCoeff cont ψ μ ν hψc um C.hU C.hS (d := 1) (r := 1) (by simp) m k 0 0
      simpa using this
    refine ⟨hint, ?_⟩
    have hb : ∀ x, ‖auxiliaryTransform v ψ μ m k x‖ ≤ (DivisionAlgebraNormShell.Sh v D k).indicator (fun _ => M * μ.real (PrincipalUnitSet v m)) x := by
      intro x
      by_cases hx : x ∈ DivisionAlgebraNormShell.Sh v D k
      · rw [Set.indicator_of_mem hx]
        have hx' : nm v (x : D) = SymplecticTransfer.qv v ^ k := hx
        simp only [auxiliaryTransform, if_pos hx']
        by_cases h0 : FT ψ μ ((PrincipalUnitSet v m).indicator 1) ((x⁻¹ : Dˣ) : D) = 0
        · rw [h0, norm_zero]; positivity
        · rw [(hft m _ h0).2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hU0]
          refine mul_le_mul_of_nonneg_right (hM _ ?_) hU0
          change nm v ((x⁻¹ : Dˣ) : D) ≤ _
          rw [DivisionAlgebraNormShell.divisionNorm_units_inv]
          exact inv_anti₀ (zpow_pos q0 _) (hlow m x h0)
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ nm v (x : D) = SymplecticTransfer.qv v ^ k := hx
        simp [auxiliaryTransform, if_neg hx']
    have hSm := (DivisionAlgebraNormShell.sh_closed cont k : IsClosed (DivisionAlgebraNormShell.Sh v D k)).measurableSet
    calc ∫ x, ‖auxiliaryTransform v ψ μ m k x‖ ∂ν
        ≤ ∫ x, (DivisionAlgebraNormShell.Sh v D k).indicator (fun _ => M * μ.real (PrincipalUnitSet v m)) x ∂ν :=
          integral_mono hint.norm ((integrable_indicator_iff hSm).2
            (continuous_const.continuousOn.integrableOn_compact (C.hS k))) hb
      _ = M * μ.real (PrincipalUnitSet v m) * ν.real (DivisionAlgebraNormShell.Sh v D k) := by
          rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm]
      _ ≤ M * μ.real (PrincipalUnitSet v m) * ν.real (DivisionAlgebraNormShell.Sh v D 0) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact ENNReal.toReal_mono (C.hS 0).measure_lt_top.ne (hsh k)
end PoissonOperatorIdentity
end SimpleTraceFormula
end
section
open MeasureTheory Topology AdelicSymplecticBasics
open SimpleTraceFormula.BoundedConductorFiniteness
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.FourierProductFactorisation
section abs
variable {V G : Type} [AddCommGroup V] [AddCommGroup G] [MeasurableSpace V] [MeasurableAdd V]
  (μ : Measure V) [μ.IsAddRightInvariant] (Φ0 : V → ℂ) (c : V →+ G) (s : G →+ V)
def CharacterTwistedIntegral (h : G → ℂ) (θ : AddChar V ℂ) : ℂ := ∫ x, Φ0 x * h (c x) * θ x ∂μ
variable (hΦ : ∀ x d, Φ0 (x + s d) = Φ0 x) (hcs : ∀ d, c (s d) = d)
include hΦ hcs
theorem Fi_eq_zero_of_periodic {h : G → ℂ} {θ : AddChar V ℂ} {p : G} (hp : ∀ g, h (g + p) = h g) (hθ : θ (s p) ≠ 1) :
    CharacterTwistedIntegral μ Φ0 c h θ = 0 := by
  have e : CharacterTwistedIntegral μ Φ0 c h θ = θ (s p) * CharacterTwistedIntegral μ Φ0 c h θ := by
    unfold CharacterTwistedIntegral
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_right_eq_self _ (s p)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hΦ, map_add, hcs, hp, AddChar.map_add_eq_mul]
    ring
  have h0 : (1 - θ (s p)) * CharacterTwistedIntegral μ Φ0 c h θ = 0 := by linear_combination e
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hθ.symm)
omit hΦ hcs [MeasurableAdd V] [μ.IsAddRightInvariant] in
theorem Fi_eq_addChar_mul_Fi {h : G → ℂ} {θ θ0 : AddChar V ℂ} (o : G) (hp : ∀ g, h g ≠ 0 → θ (s (g - o)) = 1)
    (hθ : ∀ x, θ x = θ0 x * θ (s (c x))) : CharacterTwistedIntegral μ Φ0 c h θ = θ (s o) * CharacterTwistedIntegral μ Φ0 c h θ0 := by
  unfold CharacterTwistedIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases h0 : h (c x) = 0
  · simp [h0]
  · have e : c x = (c x - o) + o := by abel
    have h2 : θ (s (c x)) = θ (s o) := by
      have e2 : s (c x) = s (c x - o) + s o := by rw [← map_add, ← e]
      rw [e2, AddChar.map_add_eq_mul, hp _ h0, one_mul]
    have h1 : θ x = θ0 x * θ (s o) := by rw [hθ x, h2]
    simp only [h1]
    ring
theorem Fi_eq_card_mul_Fi {κ : Type} [Fintype κ] {h h1 : G → ℂ} {θ0 : AddChar V ℂ} (t : κ → G)
    (ht : ∀ g, h1 g = ∑ k, h (g + t k)) (hθ : ∀ d, θ0 (s d) = 1)
    (hi : Integrable (fun x => Φ0 x * h (c x) * θ0 x) μ) :
    CharacterTwistedIntegral μ Φ0 c h1 θ0 = Fintype.card κ * CharacterTwistedIntegral μ Φ0 c h θ0 := by
  have e : ∀ k x, Φ0 x * h (c x + t k) * θ0 x =
      (fun x => Φ0 x * h (c x) * θ0 x) (x + s (t k)) := fun k x => by
    simp only [hΦ, map_add, hcs, AddChar.map_add_eq_mul, hθ, mul_one]
  have e1 : ∀ x, Φ0 x * h1 (c x) * θ0 x = ∑ k, (fun x => Φ0 x * h (c x) * θ0 x) (x + s (t k)) := fun x => by
    rw [ht, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => e k x
  unfold CharacterTwistedIntegral
  simp only [e1]
  rw [integral_finsetSum _ fun k _ => hi.comp_add_right (s (t k))]
  simp only [integral_add_right_eq_self (fun x => Φ0 x * h (c x) * θ0 x)]
  simp [Finset.card_univ]
end abs
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [Nontrivial D] [TopologicalSpace D] [IsTopologicalRing D]
  (um : ∀ x y : D, nm v (x + y) ≤ max (nm v x) (nm v y)) (cont : Continuous (nm v : D → ℝ))
  (cpt : ∀ ε : ℝ, IsCompact {x : D | nm v x ≤ ε})
def NormBallAddSubgroup (m : ℕ) : AddSubgroup D where
  carrier := {x | nm v x ≤ (SymplecticTransfer.qv v ^ m)⁻¹}
  zero_mem' := by
    change nm v (0 : D) ≤ _
    rw [DivisionAlgebraNormShell.nm_zero]; positivity [SymplecticTransfer.residueCard_pos₃ v]
  add_mem' {x y} hx hy := (um x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change nm v (-x) ≤ _
    rw [DivisionAlgebraNormShell.nm_neg]; exact hx
include cont in
theorem isOpen_Pm (m : ℕ) : IsOpen (NormBallAddSubgroup um m : Set D) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  refine Filter.mem_of_superset ((isOpen_lt cont (continuous_const (y := (SymplecticTransfer.qv v ^ m)⁻¹))).mem_nhds (by
    change nm v (0 : D) < _
    rw [DivisionAlgebraNormShell.nm_zero]; positivity)) fun x (hx : nm v x < _) => le_of_lt hx
theorem normBallAddSubgroup_le_one {m : ℕ} (hm : 1 ≤ m) : NormBallAddSubgroup um m ≤ NormBallAddSubgroup um 1 := fun x (hx : nm v x ≤ _) => by
  refine hx.trans ?_
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  exact inv_anti₀ (by positivity) (by simpa using pow_le_pow_right₀ q1.le hm)
include um cont cpt in
theorem cos {m : ℕ} (hm : 1 ≤ m) : ∃ (κ : Type) (_ : Fintype κ) (t : κ → D),
    (∀ k, nm v (t k) ≤ (SymplecticTransfer.qv v ^ 1)⁻¹) ∧
    ∀ d, (PrincipalUnitSet v 1).indicator (1 : D → ℂ) d = ∑ k, (PrincipalUnitSet v m).indicator (1 : D → ℂ) (d + t k) := by
  have hc : CompactSpace (NormBallAddSubgroup um 1 : AddSubgroup D) := isCompact_iff_compactSpace.1 (cpt _)
  let Q : AddSubgroup (NormBallAddSubgroup um 1 : AddSubgroup D) := (NormBallAddSubgroup um m).addSubgroupOf (NormBallAddSubgroup um 1)
  have ho : IsOpen (Q : Set (NormBallAddSubgroup um 1 : AddSubgroup D)) := (isOpen_Pm um cont m).preimage continuous_subtype_val
  have : Finite ((NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q) := Q.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite ((NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q)
  refine ⟨(NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q, inferInstance, fun q => -((Quotient.out q : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D),
    fun q => ?_, fun d => ?_⟩
  · rw [DivisionAlgebraNormShell.nm_neg]; exact (Quotient.out q).2
  have key : ∀ q : (NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q, d + -((Quotient.out q : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D) ∈ PrincipalUnitSet v m →
      d - 1 ∈ NormBallAddSubgroup um 1 := fun q hq => by
    have e : d - 1 = (d + -((Quotient.out q : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D) - 1) +
      ((Quotient.out q : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D) := by abel
    rw [e]
    exact add_mem (normBallAddSubgroup_le_one um hm hq) (Quotient.out q).2
  have sw : ∀ r : (NormBallAddSubgroup um 1 : AddSubgroup D), -(r : D) + (d - 1) = d + -(r : D) - 1 := fun r => by abel
  by_cases hd : d - 1 ∈ NormBallAddSubgroup um 1
  · let q0 : (NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q := QuotientAddGroup.mk ⟨d - 1, hd⟩
    rw [Set.indicator_of_mem (show d ∈ PrincipalUnitSet v 1 from hd), Finset.sum_eq_single q0]
    · rw [Set.indicator_of_mem]; · rfl
      have h1 : (QuotientAddGroup.mk (Quotient.out q0) : (NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q) = q0 := Quotient.out_eq q0
      have h2 := QuotientAddGroup.eq.1 h1
      have h3 : -((Quotient.out q0 : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D) + (d - 1) ∈ NormBallAddSubgroup um m := by
        simpa [Q, AddSubgroup.mem_addSubgroupOf] using h2
      rw [sw] at h3
      exact h3
    · intro q _ hq
      refine Set.indicator_of_notMem (fun h => hq ?_) _
      have h3 : -((Quotient.out q : (NormBallAddSubgroup um 1 : AddSubgroup D)) : D) + (d - 1) ∈ NormBallAddSubgroup um m := by
        rw [sw]; exact h
      have h4 : (QuotientAddGroup.mk (Quotient.out q) : (NormBallAddSubgroup um 1 : AddSubgroup D) ⧸ Q) = q0 :=
        QuotientAddGroup.eq.2 (by simpa [Q, AddSubgroup.mem_addSubgroupOf] using h3)
      rw [← h4]; exact (Quotient.out_eq q).symm
    · simp
  · rw [Set.indicator_of_notMem (show d ∉ PrincipalUnitSet v 1 from hd)]
    symm
    exact Finset.sum_eq_zero fun q _ => Set.indicator_of_notMem (fun h => hd (key q h)) _
variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [μ.IsAddHaarMeasure]
include cont in
theorem measureReal_Um_one_pos (hU : IsCompact (PrincipalUnitSet v 1 : Set D)) : 0 < μ.real (PrincipalUnitSet v 1 : Set D) := by
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have ho : IsOpen {x : D | nm v (x - 1) < (SymplecticTransfer.qv v ^ 1)⁻¹} :=
    isOpen_lt (cont.comp (continuous_id.sub continuous_const)) continuous_const
  have h1 : (0 : ℝ≥0∞) < μ {x : D | nm v (x - 1) < (SymplecticTransfer.qv v ^ 1)⁻¹} := ho.measure_pos μ ⟨1, by
    change nm v ((1 : D) - 1) < _
    rw [sub_self, DivisionAlgebraNormShell.nm_zero]; positivity⟩
  have h2 : μ {x : D | nm v (x - 1) < (SymplecticTransfer.qv v ^ 1)⁻¹} ≤ μ (PrincipalUnitSet v 1 : Set D) := measure_mono fun x hx => show nm v (x - 1) ≤ _ from le_of_lt hx
  exact ENNReal.toReal_pos (lt_of_lt_of_le h1 h2).ne' hU.measure_lt_top.ne
include um cont in
theorem measureReal_Um_one_eq_card_mul {κ : Type} [Fintype κ] {t : κ → D} {m : ℕ} (hU : IsCompact (PrincipalUnitSet v m : Set D))
    (hU1 : MeasurableSet (PrincipalUnitSet v 1 : Set D))
    (ht : ∀ d, (PrincipalUnitSet v 1).indicator (1 : D → ℂ) d = ∑ k, (PrincipalUnitSet v m).indicator (1 : D → ℂ) (d + t k)) :
    μ.real (PrincipalUnitSet v 1 : Set D) = Fintype.card κ * μ.real (PrincipalUnitSet v m : Set D) := by
  have hm : MeasurableSet (PrincipalUnitSet v m : Set D) := (DivisionAlgebraNormShell.isClosed_Um um cont m).measurableSet
  have hi : Integrable ((PrincipalUnitSet v m).indicator (1 : D → ℂ)) μ :=
    (integrable_indicator_iff hm).2 (integrableOn_const hU.measure_lt_top.ne)
  have e1 : ∫ d, (PrincipalUnitSet v 1).indicator (1 : D → ℂ) d ∂μ = (μ.real (PrincipalUnitSet v 1 : Set D) : ℂ) := by
    rw [show ((PrincipalUnitSet v 1).indicator (1 : D → ℂ)) = (PrincipalUnitSet v 1).indicator (fun _ => (1 : ℂ)) from rfl,
      integral_indicator_const _ hU1]; simp
  have e2 : ∫ d, (PrincipalUnitSet v m).indicator (1 : D → ℂ) d ∂μ = (μ.real (PrincipalUnitSet v m : Set D) : ℂ) := by
    rw [show ((PrincipalUnitSet v m).indicator (1 : D → ℂ)) = (PrincipalUnitSet v m).indicator (fun _ => (1 : ℂ)) from rfl,
      integral_indicator_const _ hm]; simp
  have e3 : ∫ d, (PrincipalUnitSet v 1).indicator (1 : D → ℂ) d ∂μ = Fintype.card κ * (μ.real (PrincipalUnitSet v m : Set D) : ℂ) := by
    simp only [ht]
    rw [integral_finsetSum _ fun k _ => hi.comp_add_right (t k)]
    simp only [integral_add_right_eq_self ((PrincipalUnitSet v m).indicator (1 : D → ℂ)), e2]
    simp [Finset.card_univ]
  rw [e1] at e3
  exact_mod_cast e3
end loc
end SimpleTraceFormula.DivisionAlgebraPoissonSum.FourierProductFactorisation
end
end
