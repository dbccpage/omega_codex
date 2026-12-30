import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.UnitsLocalMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionUnits
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section one
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem split (hc : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (g : G k m) : ∃ g₁ x₁ : G k m, g = g₁ * x₁ ∧ glInfiniteComponent g₁ = glInfiniteComponent g ∧
    (∀ v ∈ S, gv v g₁ = gv v g) ∧ IsTrivialOff (S : Set (Pl k)) g₁ ∧ glInfiniteComponent x₁ = 1 ∧ ∀ v ∈ S, gv v x₁ = 1 := by
  obtain ⟨g₁, a, b⟩ := hc.ex (glInfiniteComponent g) (fun v => if v ∈ S then gv v g else 1) (by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun v hv => ?_
    by_contra h
    have h' : v ∉ S := h
    exact hv (by simp only [if_neg h']; exact one_mem _))
  refine ⟨g₁, g₁⁻¹ * g, by group, a, fun v hv => by rw [b, if_pos hv], fun v hv => ?_, by rw [map_mul, map_inv, a]; group,
    fun v hv => by rw [map_mul, map_inv, b, if_pos hv]; group⟩
  have h' : v ∉ S := hv
  rw [b, if_neg h']

theorem nrm_inv (v : Pl k) (a : (Ad k)ˣ) : ‖pv v a.val‖ * ‖pv v (a⁻¹).val‖ = 1 := by
  rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]

theorem norm_localPart_le_of_norm_inv_mul_le_one (v : Pl k) (a : (Ad k)ˣ) (x : Ad k) (h : ‖pv v ((a⁻¹).val * x)‖ ≤ 1) : ‖pv v x‖ ≤ ‖pv v a.val‖ := by
  rw [map_mul, norm_mul] at h
  calc ‖pv v x‖ = ‖pv v a.val‖ * (‖pv v (a⁻¹).val‖ * ‖pv v x‖) := by rw [← mul_assoc, nrm_inv, one_mul]
    _ ≤ ‖pv v a.val‖ * 1 := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := mul_one _

theorem near_one (S : Set (Pl k)) (M : (Ad k)ˣ) : Near S 0 M (1 : G k m) := by
  refine ⟨by simp, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by simp⟩⟩

theorem near_inf {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k m} (h : Near S 0 M y) : glInfiniteComponent y = 1 := by
  have := h.1
  rw [norm_le_zero_iff, sub_eq_zero] at this
  exact Units.ext this

theorem exists_near_lastRow_mul_eq_lastRow_one (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hM : MatApi (Ad k) m) (hm : 0 < m) (S : Finset (Pl k)) (M : (Ad k)ˣ)
    (hlt : ∀ v ∈ S, ‖pv v M.val‖ < 1) (g : G k m) (hg : cut M (lastRow₄ g)) :
    ∃ κ : G k m, Near (S : Set (Pl k)) 0 M κ ∧ ∀ v ∈ S, lastRow₄ (gv v g * gv v κ) = lastRow₄ 1 := by
  have h1 : ∀ v : Pl k, v ∈ S → ∃ κ : GL (Fin m) (v.adicCompletion k), lastRow₄ (gv v g) ᵥ* κ.val = lastRow₄ 1 ∧
      ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖pv v M.val‖ ∧ ‖κ.val a b‖ ≤ 1 ∧ ‖κ.inv a b‖ ≤ 1 := by
    intro v hv
    refine loc (fun x y => ((hb.nrm v x).2.2 y).2) hm _ (hlt v hv) _ fun b => ?_
    have e1 : lastRow₄ (gv v g) = pv v ∘ lastRow₄ g := ((hM.map _ (pv v)).2.2.2 g).1
    have e2 : (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) (LastIndex₅ hm) b = pv v (lastRow₄ (1 : G k m) b) := by
      rw [lastRow_eq_val_lastIndex hm, Units.val_one, one_apply, one_apply, apply_ite (pv v), map_one, map_zero]
    rw [e1, e2, Function.comp_apply, ← map_sub]
    exact norm_localPart_le_of_norm_inv_mul_le_one v M _ (hg b v)
  choose! f hf using h1
  obtain ⟨κ, a, b⟩ := hc.ex 1 (fun v => if v ∈ S then f v else 1) (by
    rw [eventually_cofinite]
    refine S.finite_toSet.subset fun v hv => ?_
    by_contra h
    have h' : v ∉ S := h
    exact hv (by simp only [if_neg h']; exact one_mem _))
  refine ⟨κ, ⟨by rw [a]; simp, fun v hv => ?_, fun v => ?_⟩, fun v hv => ?_⟩
  · have h' : v ∉ S := hv
    rw [b, if_neg h']
  · by_cases hv : v ∈ S
    · rw [b, if_pos hv]
      exact ⟨(hc.ko v _).2 fun a b => ((hf v hv).2 a b).2, fun a b => ((hf v hv).2 a b).1⟩
    · rw [b, if_neg hv]
      exact ⟨one_mem _, fun a b => by simp⟩
  · rw [b, if_pos hv]
    have := (hf v hv).1
    rw [lastRow_eq_val_lastIndex hm, lastRow_eq_val_lastIndex hm] at this ⊢
    rw [← this]
    ext j
    simp [vecMul, dotProduct, mul_apply]

theorem comm (hc : AdelicGLComponentProperties k m) {S : Set (Pl k)} {M : (Ad k)ˣ} {x y : G k m} (hy : Near S 0 M y) (hx : ∀ w ∈ S, gv w x = 1) :
    x * y = y * x := by
  refine hc.ext _ _ (by simp [near_inf hy]) fun w => ?_
  by_cases hw : w ∈ S
  · simp [hx w hw]
  · simp [hy.2.1 w hw]

theorem norm_natCast_adic_le_one (hb : AdeleComponentProperties k) (v : Pl k) (r : ℕ) : ‖(r : v.adicCompletion k)‖ ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ]
    exact (((hb.nrm v _).2.2 _).2).trans (max_le ih (by simp))

theorem diagonalGL_const_one_eq_one {R : Type} [CommRing R] : dg (fun _ : Fin m => (1 : Rˣ)) = 1 := by
  apply Units.ext; simp [dg]

theorem uni_inv (hM : MatApi (Ad k) m) (v : Pl k) (hM' : MatApi (v.adicCompletion k) m) {u : G k m} (hu : Uni u) :
    Uni (gv v u)⁻¹ := by
  rw [(hM'.z0 _).1]
  exact (hM'.qs 0).2.2 _ (((hM.map _ (pv v)).2.2.2 u).2.2.1 0 (((hM.z0 u).1).1 hu))

variable [AdeleTopologyProperties k]
theorem coeff_mul_eq_of_level {c : k} (hc : CoefficientOperatorProperties k m c) {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k m → ℂ} {y : G k m} (p : ℕ) (hφ : Lev S M φ)
    (hy : Near S 0 M y) (z : G k m) : co c p φ (z * y) = co c p φ z := by
  rw [← hc.rt]
  congr 1
  funext x
  exact hφ y x hy
end one

end GeneralLinearForms.Proofs₂.TestFunctionUnits
