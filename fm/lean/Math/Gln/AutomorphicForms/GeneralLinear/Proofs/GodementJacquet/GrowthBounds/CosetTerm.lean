import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CosetSumTermBound
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem cont_up {m n : ℕ} (h : m ≤ n) : Continuous (up h : G k m → G k n) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) n m * (g - 1) * (inc (Ad k) n m)ᵀ : Matrix (Fin n) (Fin n) (Ad k))
  fun_prop)

theorem emb_val {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (g : GL (Fin n) A) (a b : Fin n) :
    (emb ι g).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (g.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl

theorem embedding_preserves_subgroup_condition {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (l : ℕ) (u : GL (Fin n) A) (h : IsUnipotentTrivialColumns₂ l u) : IsUnipotentTrivialColumns₂ l (emb ι u) := by
  refine ⟨fun a b hab => ?_, fun a b hb hab => ?_⟩
  · rw [emb_val, h.1 a b hab]; simp [Matrix.one_apply]
  · rw [emb_val, h.2 a b hb hab]; simp [hab]

theorem jE_up_eq_up_jE (hb : St_base) (x : GL (Fin m) (EE k)) : (jE (up m.le_succ x) : G k (m + 1)) = up m.le_succ (jE x) := by
  have C1 := hb.cmp k (m + 1)
  have C0 := hb.cmp k m
  refine C1.ext _ _ ?_ fun v => ?_
  · rw [(C1.jE _).1]
    have := ((hb.mat (Ad k) (m + 1)).map (EE k) pinf).2.1 m m.le_succ (jE x)
    show _ = GeneralLinearGroup.map pinf _
    rw [this]
    congr 1
    exact (C0.jE x).1.symm
  · rw [(C1.jE _).2 v]
    have := ((hb.mat (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ (jE x)
    show _ = GeneralLinearGroup.map (pv v) _
    rw [this]
    have e : GeneralLinearGroup.map (pv v) (jE x : G k m) = 1 := (C0.jE x).2 v
    rw [e, map_one]

theorem scalarUnit_mul_comm₂ {R : Type} [CommRing R] (z : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n z * g = g * blockScalarDiagonal n z := by
  apply Units.ext
  ext i j
  simp [blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem jE_dia_mul_comm (C1 : AdelicGLComponentProperties k n) (z : (EE k)ˣ) (g : G k n) : jE (blockScalarDiagonal n z) * g = g * jE (blockScalarDiagonal n z) := by
  refine C1.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, (C1.jE _).1, scalarUnit_mul_comm₂]
  · rw [map_mul, map_mul, (C1.jE _).2 v, one_mul, mul_one]

theorem term (hb : St_base) {T : Finset (Pl k)} {W : G k (m + 1) → ℂ} (hW : Fam T 1 W) (c : ℕ)
    (hc : ∀ (z : (EE k)ˣ) g, ‖W (jE (blockScalarDiagonal (m + 1) z) * g)‖ ≤ (‖z.val‖ + ‖z.inv‖) ^ c * ‖W g‖) (γ : GL (Fin m) k) (z : (EE k)ˣ)
    (u o : GL (Fin (m + 1)) (EE k)) (h : GL (Fin m) (EE k)) (hu : IsUnipotentTrivialColumns₂ m u) (x : G k (m + 1)) :
    ‖W (up m.le_succ (rat γ) * (jE (blockScalarDiagonal (m + 1) z * u * up m.le_succ h * o) * x))‖ ≤
      (‖z.val‖ + ‖z.inv‖) ^ c * ‖W (up m.le_succ (rat γ * jE h) * jE o * x)‖ := by
  have C1 := hb.cmp k (m + 1)
  have M1 := hb.mat (Ad k) (m + 1)
  set P : G k (m + 1) := up m.le_succ (rat γ) with hP
  have e : P * (jE (blockScalarDiagonal (m + 1) z * u * up m.le_succ h * o) * x) =
      jE (blockScalarDiagonal (m + 1) z) * ((P * jE u * P⁻¹) * (up m.le_succ (rat γ * jE h) * jE o * x)) := by
    rw [map_mul, map_mul, map_mul, jE_up_eq_up_jE hb, map_mul (up m.le_succ), ← hP]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc P, ← jE_dia_mul_comm C1 z P, mul_assoc]
  have hQ : IsUnipotentFromRow m P := ((M1.up m m.le_succ (rat γ)).2.1 m le_rfl).2 ((hb.mat (Ad k) m).z0 _).2.2.2.2.1
  have hZ : IsUnipotentTrivialColumns₂ m (P * jE u * P⁻¹) := by
    have := (M1.nor m m P⁻¹ (jE u) le_rfl ((M1.qs m).2.2 P hQ) (embedding_preserves_subgroup_condition infiniteInclusion m u hu)).1
    rwa [inv_inv] at this
  have hg : ∀ v ∈ T, gv v (P * jE u * P⁻¹) = 1 := by
    intro v _
    rw [map_mul, map_mul, (C1.jE u).2 v, mul_one, map_inv, mul_inv_cancel]
  rw [e]
  refine (hc z _).trans ?_
  rw [hW.2 _ _ hZ.1 hg, norm_mul, (hb.psi k).2.1, one_mul]

theorem one_le_archimedeanSize (y : GL (Fin (m + 1)) (EE k)) : 1 ≤ nm y := by
  have h1 : (1 : ℝ) ≤ ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ := one_le_norm_one _
  have h2 : ‖(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (EE k))‖ ≤ ‖y.val‖ * ‖y.inv‖ := by
    rw [← y.val_inv]; exact norm_mul_le _ _
  have ha := norm_nonneg y.val
  have hb := norm_nonneg y.inv
  unfold nm
  by_contra hlt
  push Not at hlt
  nlinarith

theorem fin_ineq (C0 C Z H Y : ℝ) (c r : ℕ) (hY : 1 ≤ Y) (hZ0 : 0 ≤ Z) (hH0 : 0 ≤ H) (hZ : Z ≤ C0 * Y) (hH : H ≤ C0 * Y ^ 2) :
    Z ^ c * (C * (1 + H) ^ r) ≤ (|C0| ^ c * |C| * (1 + |C0|) ^ r) * Y ^ (c + 2 * r) := by
  have hY0 : 0 ≤ Y := by linarith
  have h1 : Z ≤ |C0| * Y := hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hY0)
  have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have h2 : 1 + H ≤ (1 + |C0|) * Y ^ 2 := by
    have : H ≤ |C0| * Y ^ 2 := hH.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    nlinarith
  have h3 : Z ^ c ≤ (|C0| * Y) ^ c := pow_le_pow_left₀ hZ0 h1 c
  have h4 : (1 + H) ^ r ≤ ((1 + |C0|) * Y ^ 2) ^ r := pow_le_pow_left₀ (by linarith) h2 r
  calc Z ^ c * (C * (1 + H) ^ r) ≤ Z ^ c * (|C| * (1 + H) ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)
    _ ≤ (|C0| * Y) ^ c * (|C| * ((1 + |C0|) * Y ^ 2) ^ r) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, pow_add]; ring

end GeneralLinearForms.GodementJacquet.CosetSumTermBound
